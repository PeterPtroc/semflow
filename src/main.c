#include "runtime.h"

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int read_input(const char *path, Config *config, struct stat *info)
{
    FILE *input = fopen(path, "r");
    if (input == NULL) {
        perror(path);
        return -1;
    }
    int result = -1;
    if (fstat(fileno(input), info) == -1)
        perror("stat input");
    else
        result = config_read(input, config);
    if (fclose(input) == EOF) {
        perror("close input");
        result = -1;
    }
    return result;
}

static int open_output(const char *path, const struct stat *input_info)
{
    int fd = open(path, O_WRONLY | O_CREAT | O_NONBLOCK | O_CLOEXEC, 0666);
    if (fd == -1) {
        perror(path);
        return -1;
    }
    struct stat info;
    if (fstat(fd, &info) == -1)
        perror("stat output");
    else if (!S_ISREG(info.st_mode))
        fprintf(stderr, "output must be a regular file\n");
    else if (info.st_dev == input_info->st_dev && info.st_ino == input_info->st_ino)
        fprintf(stderr, "input and output refer to the same file\n");
    else if (ftruncate(fd, 0) == -1)
        perror("initialize output");
    else
        return fd;
    if (close(fd) == -1)
        perror("close output");
    return -1;
}

static pid_t reap(pid_t expected, int *status)
{
    pid_t pid;
    do {
        pid = waitpid(expected, status, 0);
    } while (pid == -1 && errno == EINTR);
    return pid;
}

static int exit_status(int status)
{
    return WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
}

static bool abort_children(const Run *run, const Config *config, pid_t *children)
{
    int status[MAX_ACTORS];
    bool all_reaped = true;
    /* These PIDs remain owned by this parent until their waitpid succeeds. */
    for (size_t i = 0; i < config->actor_count; ++i) {
        if (children[i] > 0 && kill(children[i], SIGKILL) == -1 && errno != ESRCH)
            perror("kill child");
    }
    for (size_t i = 0; i < config->actor_count; ++i) {
        if (children[i] > 0 && reap(children[i], &status[i]) == -1) {
            perror("waitpid during cleanup");
            all_reaped = false;
        }
    }
    if (!all_reaped)
        return false;
    /* No other writers remain, even if a failed syscall left the mutex held. */
    for (size_t i = 0; i < config->actor_count; ++i) {
        if (children[i] > 0 && trace_locked(run, REAP, &config->actors[i], children[i], NULL,
                                           exit_status(status[i])) == -1)
            perror("trace REAP during cleanup");
    }
    return true;
}

static int close_type(const Run *run, const Config *config, TaskType type)
{
    if (ipc_lock(run->semid) == -1)
        return -1;
    run->shared->closed[type] = true;
    return ipc_publish(run->semid, type, config->group_count[2 + type]);
}

static int run_children(const Run *run, const Config *config, bool *all_reaped)
{
    pid_t children[MAX_ACTORS] = {0};
    unsigned producers[TYPE_COUNT] = {config->group_count[0], config->group_count[1]};
    for (size_t i = 0; i < config->actor_count; ++i) {
        pid_t pid = fork();
        if (pid == -1) {
            perror("fork");
            goto failed;
        }
        if (pid == 0) {
            if (worker_run(run, config, i) == 0)
                _exit(EXIT_SUCCESS);
            fprintf(stderr, "%s: %s\n", config->actors[i].name, strerror(errno));
            _exit(EXIT_FAILURE);
        }
        children[i] = pid;
    }

    for (size_t remaining = config->actor_count; remaining != 0; --remaining) {
        int status;
        pid_t pid = reap(-1, &status);
        if (pid == -1) {
            perror("waitpid");
            goto failed;
        }
        size_t index = 0;
        while (index < config->actor_count && children[index] != pid)
            ++index;
        if (index == config->actor_count) {
            fprintf(stderr, "waitpid returned an unknown child\n");
            goto failed;
        }
        children[index] = 0;
        const Actor *actor = &config->actors[index];
        int code = exit_status(status);
        if (trace_event(run, REAP, actor, pid, NULL, code) == -1) {
            perror("trace REAP");
            goto failed;
        }
        if (code != 0) {
            fprintf(stderr, "%s exited with status %d\n", actor->name, code);
            goto failed;
        }
        if (actor->produces && --producers[actor->type] == 0 &&
            close_type(run, config, actor->type) == -1) {
            perror("publish closure");
            goto failed;
        }
    }
    *all_reaped = true;
    return 0;

failed:
    *all_reaped = abort_children(run, config, children);
    return -1;
}

int main(int argc, char **argv)
{
    if (argc != 3) {
        fprintf(stderr, "usage: %s input.txt output.csv\n", argv[0]);
        return EXIT_FAILURE;
    }

    Config config = {0};
    Run run = {.shared = MAP_FAILED, .semid = -1};
    int output_fd = -1;
    bool all_reaped = false;
    int result = EXIT_FAILURE;
    struct stat input_info;
    if (read_input(argv[1], &config, &input_info) == -1)
        goto cleanup;
    /* A caller may have inherited SIGCHLD as ignored. This parent needs statuses. */
    struct sigaction action = {.sa_handler = SIG_DFL};
    if (sigemptyset(&action.sa_mask) == -1 || sigaction(SIGCHLD, &action, NULL) == -1) {
        perror("configure SIGCHLD");
        goto cleanup;
    }
    output_fd = open_output(argv[2], &input_info);
    if (output_fd == -1)
        goto cleanup;
    run.shared = mmap(NULL, sizeof *run.shared, PROT_READ | PROT_WRITE,
                      MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (run.shared == MAP_FAILED) {
        perror("mmap");
        goto cleanup;
    }
    buffer_init(&run.shared->buffer, config.capacity);
    run.shared->trace_count = 0; /* Initialization before any fork. */
    run.semid = ipc_create(config.capacity);
    if (run.semid == -1) {
        perror("initialize semaphores");
        goto cleanup;
    }
    if (run_children(&run, &config, &all_reaped) == 0)
        result = EXIT_SUCCESS;

cleanup:
    if (run.semid != -1 && ipc_remove(run.semid) == -1) {
        perror("remove semaphores");
        result = EXIT_FAILURE;
    }
    if (all_reaped && trace_write(run.shared, output_fd) == -1) {
        perror("write output");
        result = EXIT_FAILURE;
    }
    if (run.shared != MAP_FAILED && munmap(run.shared, sizeof *run.shared) == -1) {
        perror("munmap");
        result = EXIT_FAILURE;
    }
    if (output_fd != -1 && close(output_fd) == -1) {
        perror("close output");
        result = EXIT_FAILURE;
    }
    config_destroy(&config);
    return result;
}
