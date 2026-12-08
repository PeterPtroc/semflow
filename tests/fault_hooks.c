/* Linked into the test executable only, with GNU ld's --wrap. */
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ipc.h>
#include <sys/sem.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

pid_t __real_fork(void);
ssize_t __real_writev(int fd, const struct iovec *parts, int count);
int __real_semget(key_t key, int nsems, int flags);
int __real_semop(int semid, struct sembuf *changes, size_t count);
pid_t __real_waitpid(pid_t pid, int *status, int options);
int __real_nanosleep(const struct timespec *req, struct timespec *rem);

static pid_t parent_pid;
static unsigned children, reaped;

static bool mode(const char *name)
{
    const char *selected = getenv("DUALFLOW_TEST_FAULT");
    return selected != NULL && strcmp(name, selected) == 0;
}

static bool interrupt_once(bool *seen)
{
    if (*seen || !mode("retry"))
        return false;
    *seen = true;
    errno = EINTR;
    return true;
}

int __wrap_semget(key_t key, int nsems, int flags)
{
    parent_pid = getpid();
    int id = __real_semget(key, nsems, flags);
    if (id >= 0)
        fprintf(stderr, "test semid %d\n", id);
    return id;
}

pid_t __wrap_fork(void)
{
    static unsigned calls;
    if (++calls == 3 && mode("fork")) {
        errno = EAGAIN;
        return -1;
    }
    pid_t pid = __real_fork();
    if (pid > 0)
        ++children;
    return pid;
}

ssize_t __wrap_writev(int fd, const struct iovec *parts, int count)
{
    static bool seen;
    static unsigned calls;
    if (getpid() != parent_pid || children != reaped) {
        errno = EPROTO;
        return -1;
    }
    if (interrupt_once(&seen))
        return -1;
    if (++calls == 2 && mode("write")) {
        errno = ENOSPC;
        return -1;
    }
    if (mode("retry") && (count > 1 || parts[0].iov_len > 5)) {
        struct iovec truncated = parts[0];
        if (truncated.iov_len > 5)
            truncated.iov_len = 5;
        return __real_writev(fd, &truncated, 1);
    }
    return __real_writev(fd, parts, count);
}

int __wrap_semop(int semid, struct sembuf *changes, size_t count)
{
    static bool seen;
    if (interrupt_once(&seen))
        return -1;
    if (count == 2 && changes[0].sem_op == 1 && changes[1].sem_op == 1 &&
        getpid() != parent_pid && mode("locked_child")) {
        /* PUT was recorded, but the worker still owns MUTEX. */
        kill(getpid(), SIGKILL);
        _exit(125);
    }
    if (count == 2 && changes[1].sem_op > 1 && mode("close_publish")) {
        errno = EIO;
        return -1;
    }
    return __real_semop(semid, changes, count);
}

pid_t __wrap_waitpid(pid_t pid, int *status, int options)
{
    static bool seen;
    if (interrupt_once(&seen))
        return -1;
    pid_t child = __real_waitpid(pid, status, options);
    if (child > 0) {
        ++reaped;
        int code = WIFEXITED(*status) ? WEXITSTATUS(*status) : -WTERMSIG(*status);
        fprintf(stderr, "test reap %jd %d\n", (intmax_t)child, code);
    }
    return child;
}

int __wrap_nanosleep(const struct timespec *req, struct timespec *rem)
{
    static bool seen;
    if (interrupt_once(&seen)) {
        *rem = *req;
        return -1;
    }
    return __real_nanosleep(req, rem);
}
