/* Linux regression. Run sh tests/interrupted_buffer.sh from the repository root.
   Instrument only the test executable to stop after the first shared shift. */
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/sem.h>
#include <sys/wait.h>
#include <unistd.h>

#include "ipc.h"
#include "../src/buffer.c"

static unsigned copies_until_stop;

__attribute__((no_instrument_function))
void __cyg_profile_func_enter(void *fn, void *caller)
{
    (void)fn;
    (void)caller;
}

__attribute__((no_instrument_function))
void __cyg_profile_func_exit(void *fn, void *caller)
{
    (void)caller;
    if (copies_until_stop && fn == __extension__ (void *)task_copy && --copies_until_stop == 0)
        raise(SIGSTOP);
}

static pid_t wait_for(pid_t child, int *status, int flags)
{
    pid_t pid;
    do {
        pid = waitpid(child, status, flags);
    } while (pid == -1 && errno == EINTR);
    return pid;
}

/* The child alarm bounds setup and each semop. The parent always disposes
   of a stopped child, including an unexpected stop during a later probe. */
static bool completed(pid_t child, bool interrupt)
{
    int status;
    if (child < 0 || wait_for(child, &status, WUNTRACED) != child)
        return false;
    if (WIFSTOPPED(status)) {
        bool expected = interrupt && WSTOPSIG(status) == SIGSTOP;
        if (kill(child, SIGKILL) == -1 || wait_for(child, &status, 0) != child)
            return false;
        return expected && WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL;
    }
    return !interrupt && WIFEXITED(status) && WEXITSTATUS(status) == 1;
}

static void interrupt_get(Buffer *buffer, int sid, TaskType lane)
{
    alarm(5);
    Task tasks[] = {{"1", lane, 3, 0}, {"2", lane == TYPE_A ? TYPE_B : TYPE_A, 4, 1}, {"3", lane, 5, 0}};
    for (unsigned i = 0; i < 3; ++i) {
        if (ipc_begin_put(sid, tasks[i].type) == -1)
            _exit(80);
        buffer_put(buffer, &tasks[i]);
        if (ipc_publish(sid, tasks[i].type, 1) == -1)
            _exit(81);
    }
    if (ipc_begin_get(sid, lane) == -1)
        _exit(82);
    Task task;
    copies_until_stop = 2;  /* private result, then shared slot 1 to 0 */
    buffer_get(buffer, lane, &task);
    _exit(83);
}

static void enter_again(Buffer *buffer, int sid, bool put, TaskType lane)
{
    alarm(5);
    Task task = {"4", lane, 6, 0};
    if (put) {
        if (ipc_begin_put(sid, lane) == -1)
            _exit(84);
        buffer_put(buffer, &task);
    } else {
        if (ipc_begin_get(sid, lane) == -1)
            _exit(85);
        buffer_get(buffer, lane, &task);
    }
    _exit(86);  /* Both operations must terminate the child before returning. */
}

static bool scenario(TaskType lane)
{
    /* Three initial jobs leave two empty permits. After the interrupted
       get, each lane has one ready permit. All four later calls can enter. */
    const unsigned capacity = 5;
    Buffer *b = mmap(NULL, sizeof *b, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (b == MAP_FAILED)
        return false;
    bool ok = false;
    int sid = ipc_create(capacity);
    if (sid == -1)
        goto cleanup;
    buffer_init(b, capacity);
    pid_t child = fork();
    if (child == 0)
        interrupt_get(b, sid, lane);
    if (!completed(child, true) || semctl(sid, 0, GETVAL) != 1)
        goto cleanup;
    TaskType other = lane == TYPE_A ? TYPE_B : TYPE_A;
    if (b->count[lane] != MAX_CAPACITY || b->count[other] != 1 ||
        b->slots[0].type != other || b->slots[0].id != b->slots[1].id ||
        b->slots[0].value != 4 || b->slots[0].producer != 1 ||
        b->slots[1].type != other || b->slots[2].type != lane || b->slots[2].value != 5)
        goto cleanup;
    unsigned char interrupted[sizeof *b];
    memcpy(interrupted, b, sizeof *b);
    for (unsigned put = 0; put <= 1; ++put) {
        for (TaskType type = TYPE_A; type < TYPE_COUNT; ++type) {
            child = fork();
            if (child == 0)
                enter_again(b, sid, put, type);
            if (!completed(child, false) || semctl(sid, 0, GETVAL) != 1 ||
                memcmp(interrupted, b, sizeof *b) != 0)
                goto cleanup;
            printf("PASS interrupted %c, next %s %c exited 1, mutex restored, buffer unchanged\n",
                   'A' + lane, put ? "put" : "get", 'A' + type);
        }
    }
    ok = true;
cleanup:
    if (sid != -1 && ipc_remove(sid) == -1)
        ok = false;
    if (munmap(b, sizeof *b) == -1)
        ok = false;
    return ok;
}

int main(void)
{
    if (signal(SIGCHLD, SIG_DFL) == SIG_ERR || signal(SIGALRM, SIG_DFL) == SIG_ERR)
        return 1;
    if (!scenario(TYPE_A) || !scenario(TYPE_B)) {
        fprintf(stderr, "FAIL interrupted buffer\n");
        return 1;
    }
    return 0;
}
