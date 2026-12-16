#include "ipc.h"

#include <errno.h>
#include <sys/ipc.h>
#include <sys/sem.h>

#if defined(_SEM_SEMUN_UNDEFINED)
/* 某些系统头文件把 semun 留给调用方定义，布局须与 glibc 读取的可变参数一致。 */
union semun {
  int val;
  struct semid_ds* buf;
  unsigned short* array;
  struct seminfo* __buf;
};
#endif

/* MUTEX 保护队列、关闭标志和日志。EMPTY 由两类共享，QUOTA 限制单类占用，
   READY 供同类消费者领取。每对 A、B 下标相邻，便于用基址加 type 选择。 */
enum { MUTEX, EMPTY, QUOTA_A, QUOTA_B, READY_A, READY_B, SEM_COUNT };

/* 一次 semop 原子地执行整组增减。若有一项无法扣减，等待期间其余项也不生效。
   收到信号而返回 EINTR 时，整组重试不会把已申请的资源再扣一次。 */
static int apply(int semid, struct sembuf* changes, size_t count) {
  int result;
  do {
    result = semop(semid, changes, count);
  } while (result == -1 && errno == EINTR);
  return result;
}

int ipc_create(unsigned capacity) {
  /* 每次运行创建独立的集合，父进程在 fork 前把六个初值一次设好。 */
  int semid = semget(IPC_PRIVATE, SEM_COUNT, IPC_CREAT | 0600);
  if (semid == -1) return -1;
  /* 空队列有 K 个空位。每类最多用 K−1 个，给另一类留出放入机会。 */
  unsigned short values[SEM_COUNT] = {1,
                                      (unsigned short)capacity,
                                      (unsigned short)(capacity - 1),
                                      (unsigned short)(capacity - 1),
                                      0,
                                      0};
  union semun arg = {.array = values};
  if (semctl(semid, 0, SETALL, arg) == -1) {
    int saved = errno;
    if (ipc_remove(semid) == -1) perror("semctl IPC_RMID after SETALL failure");
    errno = saved;
    return -1;
  }
  return semid;
}

int ipc_remove(int semid) { return semctl(semid, 0, IPC_RMID); }

/* 加锁和解锁都带 SEM_UNDO，正常配对后撤销量归零。进程持锁退出时内核能
   释放锁，父进程可继续记录故障并清理。队列内容不会被内核回滚，故空位、
   额度和就绪许可也不能随进程退出而单独回滚。 */
int ipc_lock(int semid) {
  struct sembuf change = {MUTEX, -1, SEM_UNDO};
  return apply(semid, &change, 1);
}

int ipc_unlock(int semid) {
  struct sembuf change = {MUTEX, 1, SEM_UNDO};
  return apply(semid, &change, 1);
}

/* 例如 K=3，队列已有两份 A。此时 EMPTY 仍为 1，QUOTA_A 已为 0。
   A 生产者等待时不会拿走这一个空位或占住锁，B 仍可放入。 */
int ipc_begin_put(int semid, TaskType type) {
  struct sembuf changes[] = {
      {QUOTA_A + type, -1, 0}, {EMPTY, -1, 0}, {MUTEX, -1, SEM_UNDO}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}

/* 生产者写完任务后传 1，父进程写完 closed 后传本类消费者数。
   两者都在解锁的同时增加 READY，消费者拿到锁后再看队列决定取任务还是退出。 */
int ipc_publish(int semid, TaskType type, unsigned permits) {
  struct sembuf changes[] = {{MUTEX, 1, SEM_UNDO},
                             {READY_A + type, (short)permits, 0}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}

/* 只等待本类 READY。这里还没有移走任务，不能提前增加 EMPTY。 */
int ipc_begin_get(int semid, TaskType type) {
  struct sembuf changes[] = {{READY_A + type, -1, 0}, {MUTEX, -1, SEM_UNDO}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}

/* 取出并记录 GET 后，同时归还总空位、本类额度和锁。 */
int ipc_finish_get(int semid, TaskType type) {
  struct sembuf changes[] = {
      {MUTEX, 1, SEM_UNDO}, {EMPTY, 1, 0}, {QUOTA_A + type, 1, 0}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}
