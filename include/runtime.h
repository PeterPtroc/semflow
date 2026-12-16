#ifndef DUALFLOW_RUNTIME_H
#define DUALFLOW_RUNTIME_H

#include <sys/types.h>

#include "buffer.h"
#include "ipc.h"

typedef enum { REQ_PUT, PUT, REQ_GET, GET, DONE, REAP } Event;

/* Five rows per task, a final request per consumer, and one reap per child. */
enum { TRACE_CAPACITY = 5 * MAX_TASKS + 2 * MAX_GROUP_SIZE + MAX_ACTORS };

typedef struct TraceRecord {
    const Actor *actor;
    const char *id;
    pid_t pid;
    Event event;
    int value;
    char kind;
    unsigned char na, nb;
} TraceRecord;

typedef struct Shared {
    Buffer buffer;
    bool closed[TYPE_COUNT];
    unsigned trace_count; /* After fork, access only via the trace atomics. */
    TraceRecord trace[TRACE_CAPACITY];
} Shared;

typedef struct Run {
    Shared *shared;
    int semid;
} Run;

int trace_write(const Shared *shared, int fd);
/* Requires MUTEX or sole ownership after all children have been reaped. */
int trace_locked(const Run *run, Event event, const Actor *actor, pid_t pid,
                 const Task *task, int value);
int trace_event(const Run *run, Event event, const Actor *actor, pid_t pid,
                const Task *task, int value);
int worker_run(const Run *run, const Config *config, size_t index);

#endif
