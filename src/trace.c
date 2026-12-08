#include "runtime.h"

#include <errno.h>
#include <inttypes.h>
#include <string.h>
#include <sys/uio.h>
#include <unistd.h>

static int write_all(int fd, struct iovec *parts, int count)
{
    while (count != 0) {
        ssize_t n = writev(fd, parts, count);
        if (n < 0) {
            if (errno == EINTR)
                continue;
            return -1;
        }
        if (n == 0) {
            errno = EIO;
            return -1;
        }
        size_t used = (size_t)n;
        while (count != 0 && used >= parts[0].iov_len) {
            used -= parts[0].iov_len;
            ++parts;
            --count;
        }
        if (count != 0) {
            parts[0].iov_base = (char *)parts[0].iov_base + used;
            parts[0].iov_len -= used;
        }
    }
    return 0;
}

int trace_header(int fd)
{
    static char header[] = "seq,event,actor,pid,id,type,na,nb,value\n";
    struct iovec part = {header, sizeof header - 1};
    return write_all(fd, &part, 1);
}

int trace_locked(const Run *run, Event event, const Actor *actor, pid_t pid,
                 const Task *task, int value)
{
    static const char *const names[] = {"REQ_PUT", "PUT", "REQ_GET", "GET", "DONE", "REAP"};
    char prefix[96], suffix[48];
    const char *id = task == NULL ? "-" : task->id;
    TaskType type = task == NULL ? actor->type : task->type;
    char kind = event == REAP ? '-' : (type == TYPE_A ? 'A' : 'B');
    int n = snprintf(prefix, sizeof prefix, "%u,%s,%s,%jd,", ++run->shared->seq,
                     names[event], actor->name, (intmax_t)pid);
    int m;
    if (event == PUT || event == GET)
        m = snprintf(suffix, sizeof suffix, ",%c,%u,%u,-\n", kind,
                     run->shared->buffer.count[TYPE_A], run->shared->buffer.count[TYPE_B]);
    else if (event == DONE || event == REAP)
        m = snprintf(suffix, sizeof suffix, ",%c,-,-,%d\n", kind, value);
    else
        m = snprintf(suffix, sizeof suffix, ",%c,-,-,-\n", kind);
    if (n < 0 || (size_t)n >= sizeof prefix || m < 0 || (size_t)m >= sizeof suffix) {
        errno = EOVERFLOW;
        return -1;
    }
    /* Pass the whole row to the kernel without copying the variable-length ID. */
    struct iovec parts[] = {{prefix, (size_t)n}, {(void *)id, strlen(id)}, {suffix, (size_t)m}};
    return write_all(run->output_fd, parts, 3);
}

int trace_event(const Run *run, Event event, const Actor *actor, pid_t pid,
                const Task *task, int value)
{
    if (ipc_lock(run->semid) == -1)
        return -1;
    int result = trace_locked(run, event, actor, pid, task, value);
    if (result == -1) {
        int saved = errno;
        if (ipc_unlock(run->semid) == -1)
            perror("unlock after trace failure");
        errno = saved;
        return -1;
    }
    return ipc_unlock(run->semid);
}
