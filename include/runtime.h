#ifndef DUALFLOW_RUNTIME_H
#define DUALFLOW_RUNTIME_H

#include <stdatomic.h>
#include <sys/types.h>

#include "buffer.h"

typedef enum { REQ_PUT, PUT, REQ_GET, GET, DONE, REAP } Event;

/* Five rows per task, a final request per consumer, and one reap per child. */
enum { TRACE_CAPACITY = 5 * MAX_TASKS + 2 * MAX_GROUP_SIZE + MAX_ACTORS };

typedef struct {
    const Actor *actor;
    const char *id;
    pid_t pid;
    Event event;
    int value;
    char kind;
    unsigned char na, nb;
} TraceRecord;

typedef struct {
    Buffer buffer;
    bool closed[TYPE_COUNT];
    atomic_uint trace_count;
    TraceRecord trace[TRACE_CAPACITY];
} Shared;

typedef struct {
    Shared *shared;
    int semid;
} Run;

int ipc_create(unsigned capacity);
int ipc_remove(int semid);
int ipc_lock(int semid);
int ipc_unlock(int semid);
int ipc_begin_put(int semid, TaskType type);
int ipc_publish(int semid, TaskType type, unsigned permits);
int ipc_begin_get(int semid, TaskType type);
int ipc_finish_get(int semid, TaskType type);

int trace_write(const Shared *shared, int fd);
/* Requires MUTEX or sole ownership after all children have been reaped. */
int trace_locked(const Run *run, Event event, const Actor *actor, pid_t pid,
                 const Task *task, int value);
int trace_event(const Run *run, Event event, const Actor *actor, pid_t pid,
                const Task *task, int value);
int worker_run(const Run *run, const Config *config, size_t index);

#endif
