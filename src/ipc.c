#include "ipc.h"

#include <errno.h>
#include <sys/ipc.h>
#include <sys/sem.h>

#if defined(_SEM_SEMUN_UNDEFINED)
/* Match the complete union read by glibc's variadic semctl. */
union semun {
  int val;
  struct semid_ds* buf;
  unsigned short* array;
  struct seminfo* __buf;
};
#endif

enum { MUTEX, EMPTY, QUOTA_A, QUOTA_B, READY_A, READY_B, SEM_COUNT };

static int apply(int semid, struct sembuf* changes, size_t count) {
  int result;
  do {
    result = semop(semid, changes, count);
  } while (result == -1 && errno == EINTR);
  return result;
}

int ipc_create(unsigned capacity) {
  int semid = semget(IPC_PRIVATE, SEM_COUNT, IPC_CREAT | 0600);
  if (semid == -1) return -1;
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

/* Undo only the mutex on abnormal exit so the parent can report and abort.
   Never undo slot or task permits independently of the shared data. */
int ipc_lock(int semid) {
  struct sembuf change = {MUTEX, -1, SEM_UNDO};
  return apply(semid, &change, 1);
}

int ipc_unlock(int semid) {
  struct sembuf change = {MUTEX, 1, SEM_UNDO};
  return apply(semid, &change, 1);
}

int ipc_begin_put(int semid, TaskType type) {
  struct sembuf changes[] = {
      {QUOTA_A + type, -1, 0}, {EMPTY, -1, 0}, {MUTEX, -1, SEM_UNDO}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}

/* Also used by the parent to publish all of a type's exit permits. */
int ipc_publish(int semid, TaskType type, unsigned permits) {
  struct sembuf changes[] = {{MUTEX, 1, SEM_UNDO},
                             {READY_A + type, (short)permits, 0}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}

int ipc_begin_get(int semid, TaskType type) {
  struct sembuf changes[] = {{READY_A + type, -1, 0}, {MUTEX, -1, SEM_UNDO}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}

int ipc_finish_get(int semid, TaskType type) {
  struct sembuf changes[] = {
      {MUTEX, 1, SEM_UNDO}, {EMPTY, 1, 0}, {QUOTA_A + type, 1, 0}};
  return apply(semid, changes, sizeof changes / sizeof changes[0]);
}
