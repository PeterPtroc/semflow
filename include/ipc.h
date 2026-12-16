#ifndef DUALFLOW_IPC_H
#define DUALFLOW_IPC_H

#include "protocol.h"

/* 整个进程组共用一组 System V 信号量。创建成功返回 semid，操作失败返回 -1。 */
int ipc_create(unsigned capacity);
int ipc_remove(int semid);
int ipc_lock(int semid);
int ipc_unlock(int semid);

/* begin_put 成功时已取得本类额度、总空位和锁。放入后用 publish 解锁并通知消费者。
   父进程关闭某类时也用 publish，一次发出该类所有消费者的退出许可。 */
int ipc_begin_put(int semid, TaskType type);
int ipc_publish(int semid, TaskType type, unsigned permits);

/* begin_get 成功时已取得一个本类许可和锁。只有实际取到任务才用 finish_get
   归还空间。若领到退出许可，只需 ipc_unlock。 */
int ipc_begin_get(int semid, TaskType type);
int ipc_finish_get(int semid, TaskType type);

#endif
