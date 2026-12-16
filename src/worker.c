#include <errno.h>
#include <time.h>
#include <unistd.h>

#include "runtime.h"

static int delay_ms(int ms) {
  if (ms == 0) return 0;
  /* nanosleep 被信号打断后会写回剩余时间，下一轮只补睡这段时间。 */
  struct timespec remaining = {ms / 1000, (ms % 1000) * 1000000L};
  while (nanosleep(&remaining, &remaining) == -1) {
    if (errno != EINTR) return -1;
  }
  return 0;
}

/* 各生产者按输入顺序扫描同一份只读任务表，只处理分给自己的任务。
   不同生产者可交错执行，同类 FIFO 的先后以实际 PUT 为准。 */
static int produce(const Run* run, const Config* config, size_t index,
                   pid_t pid) {
  const Actor* actor = &config->actors[index];
  bool previous = false;
  for (size_t i = 0; i < config->task_count; ++i) {
    const Task* task = &config->tasks[i];
    if (task->producer != index) continue;
    /* 首次投放跳过 work_ms。先记请求再等待空位和额度，等待期间不持锁。 */
    if ((previous && delay_ms(actor->work_ms) == -1) ||
        trace_event(run, REQ_PUT, actor, pid, task, 0) == -1 ||
        ipc_begin_put(run->semid, actor->type) == -1)
      return -1;
    /* 对应 Protocol.v 的 PutAcquire → PutCommit → PutPublish。
       此时已拿到锁，入队和记录数量快照必须在同一临界区完成。 */
    buffer_put(&run->shared->buffer, task);
    if (trace_locked(run, PUT, actor, pid, task, 0) == -1 ||
        ipc_publish(run->semid, actor->type, 1) == -1)
      return -1;
    previous = true;
  }
  return 0;
}

static int consume(const Run* run, const Actor* actor, pid_t pid) {
  TaskType type = actor->type;
  /* 首次请求在循环外，后续请求与上一份任务的 DONE 一起写入。 */
  if (trace_event(run, REQ_GET, actor, pid, NULL, 0) == -1) return -1;
  for (;;) {
    if (ipc_begin_get(run->semid, type) == -1) return -1;
    Task task;
    /* READY 混合了任务和退出许可。即使已经关闭，也要先取完本类任务。
       空且关闭才可退出，这次没取走任务，只解锁，不能凭空归还一个槽位。 */
    if (!buffer_get(&run->shared->buffer, type, &task)) {
      if (run->shared->closed[type]) return ipc_unlock(run->semid);
      /* 未关闭却领到许可又找不到任务，说明信号量与队列状态不一致。 */
      errno = EPROTO;
      return -1;
    }
    /* GET 先记录取出后的数量，随后释放槽位和锁。处理期间任务由本进程
       暂存，其他消费者可以继续取任务，因此 DONE 顺序可能与 GET 不同。 */
    if (trace_locked(run, GET, actor, pid, &task, 0) == -1 ||
        ipc_finish_get(run->semid, type) == -1 ||
        delay_ms(actor->work_ms) == -1)
      return -1;
    int result = 2 * task.value + 1;
    /* 记录完两条事件就解锁，下一轮才去等待 READY。 */
    if (ipc_lock(run->semid) == -1 ||
        trace_locked(run, DONE, actor, pid, &task, result) == -1 ||
        trace_locked(run, REQ_GET, actor, pid, NULL, 0) == -1 ||
        ipc_unlock(run->semid) == -1)
      return -1;
  }
}

int worker_run(const Run* run, const Config* config, size_t index) {
  const Actor* actor = &config->actors[index];
  if (delay_ms(actor->start_ms) == -1) return -1;
  pid_t pid = getpid();
  return actor->produces ? produce(run, config, index, pid)
                         : consume(run, actor, pid);
}
