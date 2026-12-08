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

/* The count must remain usable if a process dies inside the critical section. */
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "trace count requires lock-free atomic stores");

int trace_locked(const Run *run, Event event, const Actor *actor, pid_t pid,
                 const Task *task, int value)
{
    Shared *shared = run->shared;
    unsigned index = atomic_load_explicit(&shared->trace_count, memory_order_acquire);
    if (index >= TRACE_CAPACITY) {
        errno = EOVERFLOW;
        return -1;
    }
    TaskType type = task == NULL ? actor->type : task->type;
    shared->trace[index] = (TraceRecord){
        .actor = actor, .id = task == NULL ? "-" : task->id, .pid = pid,
        .event = event, .value = value, .kind = event == REAP ? '-' : (type == TYPE_A ? 'A' : 'B'),
        .na = shared->buffer.count[TYPE_A], .nb = shared->buffer.count[TYPE_B],
    };
    /* Publish only complete records so SEM_UNDO can expose a usable prefix. */
    atomic_store_explicit(&shared->trace_count, index + 1, memory_order_release);
    return 0;
}

/* Format fixed-size fields separately, even for IDs larger than the batch. */
typedef struct {
    char prefix[96];
    char suffix[48];
} RowText;

static int format_row(const TraceRecord *record, unsigned seq, RowText *text,
                      struct iovec parts[3])
{
    static const char *const names[] = {"REQ_PUT", "PUT", "REQ_GET", "GET", "DONE", "REAP"};
    int n = snprintf(text->prefix, sizeof text->prefix, "%u,%s,%s,%jd,", seq,
                     names[record->event], record->actor->name, (intmax_t)record->pid);
    int m;
    if (record->event == PUT || record->event == GET)
        m = snprintf(text->suffix, sizeof text->suffix, ",%c,%u,%u,-\n", record->kind,
                     (unsigned)record->na, (unsigned)record->nb);
    else if (record->event == DONE || record->event == REAP)
        m = snprintf(text->suffix, sizeof text->suffix, ",%c,-,-,%d\n", record->kind, record->value);
    else
        m = snprintf(text->suffix, sizeof text->suffix, ",%c,-,-,-\n", record->kind);
    if (n < 0 || (size_t)n >= sizeof text->prefix || m < 0 || (size_t)m >= sizeof text->suffix) {
        errno = EOVERFLOW;
        return -1;
    }
    parts[0] = (struct iovec){text->prefix, (size_t)n};
    parts[1] = (struct iovec){(void *)record->id, strlen(record->id)};
    parts[2] = (struct iovec){text->suffix, (size_t)m};
    return 0;
}

int trace_write(const Shared *shared, int fd)
{
    enum { BATCH_ROWS = 32 }; /* 96 vectors, below the Linux writev limit. */
    static char header[] = "seq,event,actor,pid,id,type,na,nb,value\n";
    struct iovec head = {header, sizeof header - 1};
    if (write_all(fd, &head, 1) == -1)
        return -1;

    unsigned count = atomic_load_explicit(&shared->trace_count, memory_order_acquire);
    for (unsigned index = 0; index < count;) {
        RowText text[BATCH_ROWS];
        struct iovec parts[3 * BATCH_ROWS];
        int rows = 0;
        while (rows < BATCH_ROWS && index < count) {
            if (format_row(&shared->trace[index], index + 1, &text[rows], &parts[3 * rows]) == -1)
                return -1;
            ++index;
            ++rows;
        }
        if (write_all(fd, parts, 3 * rows) == -1)
            return -1;
    }
    return 0;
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
