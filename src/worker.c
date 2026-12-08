#include "runtime.h"

#include <errno.h>
#include <time.h>
#include <unistd.h>

static int delay_ms(int ms)
{
    if (ms == 0)
        return 0;
    struct timespec remaining = {ms / 1000, (ms % 1000) * 1000000L};
    while (nanosleep(&remaining, &remaining) == -1) {
        if (errno != EINTR)
            return -1;
    }
    return 0;
}

static int produce(const Run *run, const Config *config, size_t index, pid_t pid)
{
    const Actor *actor = &config->actors[index];
    bool previous = false;
    for (size_t i = 0; i < config->task_count; ++i) {
        const Task *task = &config->tasks[i];
        if (task->producer != index)
            continue;
        if ((previous && delay_ms(actor->work_ms) == -1) ||
            trace_event(run, REQ_PUT, actor, pid, task, 0) == -1 ||
            ipc_begin_put(run->semid, actor->type) == -1)
            return -1;
        buffer_put(&run->shared->buffer, *task);
        if (trace_locked(run, PUT, actor, pid, task, 0) == -1 ||
            ipc_publish(run->semid, actor->type, 1) == -1)
            return -1;
        previous = true;
    }
    return 0;
}

static int consume(const Run *run, const Actor *actor, pid_t pid)
{
    TaskType type = actor->type;
    if (trace_event(run, REQ_GET, actor, pid, NULL, 0) == -1)
        return -1;
    for (;;) {
        if (ipc_begin_get(run->semid, type) == -1)
            return -1;
        Task task;
        if (!buffer_get(&run->shared->buffer, type, &task)) {
            if (run->shared->closed[type])
                return ipc_unlock(run->semid);
            errno = EPROTO;
            return -1;
        }
        if (trace_locked(run, GET, actor, pid, &task, 0) == -1 ||
            ipc_finish_get(run->semid, type) == -1 ||
            delay_ms(actor->work_ms) == -1)
            return -1;
        int result = 2 * task.value + 1;
        /* Record the completed task and the next request before waiting. */
        if (ipc_lock(run->semid) == -1 ||
            trace_locked(run, DONE, actor, pid, &task, result) == -1 ||
            trace_locked(run, REQ_GET, actor, pid, NULL, 0) == -1 ||
            ipc_unlock(run->semid) == -1)
            return -1;
    }
}

int worker_run(const Run *run, const Config *config, size_t index)
{
    const Actor *actor = &config->actors[index];
    if (delay_ms(actor->start_ms) == -1)
        return -1;
    pid_t pid = getpid();
    return actor->produces ? produce(run, config, index, pid) : consume(run, actor, pid);
}
