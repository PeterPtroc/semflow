#ifndef DUALFLOW_RUNTIME_H
#define DUALFLOW_RUNTIME_H

#include <sys/types.h>

#include "buffer.h"

typedef struct {
    Buffer buffer;
    bool closed[TYPE_COUNT];
    unsigned seq;
} Shared;

typedef struct {
    Shared *shared;
    int semid;
    int output_fd;
} Run;

typedef enum { REQ_PUT, PUT, REQ_GET, GET, DONE, REAP } Event;

int ipc_create(unsigned capacity);
int ipc_remove(int semid);
int ipc_lock(int semid);
int ipc_unlock(int semid);
int ipc_begin_put(int semid, TaskType type);
int ipc_publish(int semid, TaskType type, unsigned permits);
int ipc_begin_get(int semid, TaskType type);
int ipc_finish_get(int semid, TaskType type);

int trace_header(int fd);
/* Requires MUTEX or sole ownership after all children have been reaped. */
int trace_locked(const Run *run, Event event, const Actor *actor, pid_t pid,
                 const Task *task, int value);
int trace_event(const Run *run, Event event, const Actor *actor, pid_t pid,
                const Task *task, int value);
int worker_run(const Run *run, const Config *config, size_t index);

#endif
