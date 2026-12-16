#ifndef DUALFLOW_RUNTIME_H
#define DUALFLOW_RUNTIME_H

#include <sys/types.h>

#include "buffer.h"
#include "ipc.h"

/* REQ_* 记录尝试操作的时刻，PUT/GET 记录实际修改，DONE 记录处理完成，
   REAP 由父进程在回收子进程后记录。 */
typedef enum { REQ_PUT, PUT, REQ_GET, GET, DONE, REAP } Event;

/* 每个任务对应两次请求、一次放入、一次取出和一次完成。每名消费者还会
   为退出多请求一次，每个子进程各有一条 REAP，合计最多 548 条。 */
enum { TRACE_CAPACITY = 5 * MAX_TASKS + 2 * MAX_GROUP_SIZE + MAX_ACTORS };

/* actor 和 id 指向配置中已有的数据，父进程必须先写完 CSV 再销毁配置。 */
typedef struct TraceRecord {
  const Actor* actor;
  const char* id;
  pid_t pid;
  Event event;
  int value; /* DONE 存计算结果，REAP 存退出码或取负的信号编号。 */
  char kind;
  unsigned char na, nb; /* CSV 仅在 PUT、GET 行输出操作后的两类数量。 */
} TraceRecord;

/* 这一整块位于 MAP_SHARED 映射中，所有子进程看到同一份队列和日志。 */
typedef struct Shared {
  Buffer buffer;
  bool closed[TYPE_COUNT]; /* 该类已停止生产，队列中仍可能有待取任务。 */
  unsigned trace_count; /* 已完整写入的记录数，fork 后只通过原子操作访问。 */
  TraceRecord trace[TRACE_CAPACITY];
} Shared;

typedef struct Run {
  Shared* shared;
  int semid;
} Run;

int trace_write(const Shared* shared, int fd);
/* 已持有 MUTEX 或回收全部子进程后用 trace_locked。其余场合由 trace_event
   自行加锁，持锁时再次申请同一把锁会阻塞。 */
int trace_locked(const Run* run, Event event, const Actor* actor, pid_t pid,
                 const Task* task, int value);
int trace_event(const Run* run, Event event, const Actor* actor, pid_t pid,
                const Task* task, int value);
int worker_run(const Run* run, const Config* config, size_t index);

#endif
