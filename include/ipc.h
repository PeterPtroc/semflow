#ifndef DUALFLOW_IPC_H
#define DUALFLOW_IPC_H

#include "protocol.h"

int ipc_create(unsigned capacity);
int ipc_remove(int semid);
int ipc_lock(int semid);
int ipc_unlock(int semid);
int ipc_begin_put(int semid, TaskType type);
int ipc_publish(int semid, TaskType type, unsigned permits);
int ipc_begin_get(int semid, TaskType type);
int ipc_finish_get(int semid, TaskType type);

#endif
