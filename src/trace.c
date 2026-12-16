#include <errno.h>
#include <inttypes.h>
#include <string.h>
#include <sys/uio.h>
#include <unistd.h>

#include "runtime.h"

/* writev 返回的是写入的字节数，一次调用可能停在某一行甚至某个字段中间。
   parts 和 count 始终指向还没写出的部分，重试时不会重复输出已写内容。 */
static int write_all(int fd, struct iovec* parts, int count) {
  while (count != 0) {
    ssize_t n = writev(fd, parts, count);
    if (n < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    if (n == 0) {
      /* 还有数据却没有任何进展，继续重试可能永远无法退出循环。 */
      errno = EIO;
      return -1;
    }
    size_t used = (size_t)n;
    /* 先跳过完整写出的片段，再把第一个未写完的片段向后挪 used 字节。 */
    while (count != 0 && used >= parts[0].iov_len) {
      used -= parts[0].iov_len;
      ++parts;
      --count;
    }
    if (count != 0) {
      parts[0].iov_base = (char*)parts[0].iov_base + used;
      parts[0].iov_len -= used;
    }
  }
  return 0;
}

/* MUTEX 决定谁能写下一条日志，原子计数标出哪些记录已经完整写好。
   显式指定 4 字节操作，便于 Clight 建模为外部调用。目标平台必须支持
   无锁的 32 位原子读写，避免跨进程依赖各自私有的锁。 */
#if !defined(__GCC_ATOMIC_INT_LOCK_FREE) || __GCC_ATOMIC_INT_LOCK_FREE != 2
#error "trace count requires lock-free unsigned atomic operations"
#endif
_Static_assert(sizeof(unsigned) == 4 && _Alignof(unsigned) >= 4,
               "trace count requires an aligned 32-bit word");
extern unsigned __atomic_load_4(const volatile void*, int);
extern void __atomic_store_4(volatile void*, unsigned, int);

int trace_locked(const Run* run, Event event, const Actor* actor, pid_t pid,
                 const Task* task, int value) {
  Shared* shared = run->shared;
  unsigned index = __atomic_load_4(&shared->trace_count, __ATOMIC_ACQUIRE);
  if (index >= TRACE_CAPACITY) {
    errno = EOVERFLOW;
    return -1;
  }
  TaskType type = task == NULL ? actor->type : task->type;
  TraceRecord* record = &shared->trace[index];
  record->actor = actor;
  record->id = task == NULL ? "-" : task->id;
  record->pid = pid;
  record->event = event;
  record->value = value;
  record->kind = event == REAP ? '-' : (type == TYPE_A ? 'A' : 'B');
  record->na = shared->buffer.count[TYPE_A];
  record->nb = shared->buffer.count[TYPE_B];
  /* 最后才用 release 发布新长度，与读取长度的 acquire 配对。若写到一半
     进程退出，SEM_UNDO 释放锁后，下一位写者仍从这个未提交的槽位开始。 */
  __atomic_store_4(&shared->trace_count, index + 1, __ATOMIC_RELEASE);
  return 0;
}

/* 一行拆成固定上限的前缀、原始 ID 串和固定上限的后缀。即使 ID 很长，
   也能直接用三个 iovec 写出，无需为整行预估长度。 */
typedef struct {
  char prefix[96];
  char suffix[48];
} RowText;

static int format_row(const TraceRecord* record, unsigned seq, RowText* text,
                      struct iovec parts[3]) {
  static const char* const names[] = {"REQ_PUT", "PUT",  "REQ_GET",
                                      "GET",     "DONE", "REAP"};
  int n = snprintf(text->prefix, sizeof text->prefix, "%u,%s,%s,%jd,", seq,
                   names[record->event], record->actor->name,
                   (intmax_t)record->pid);
  int m;
  /* 只有 PUT 和 GET 展示队列快照。DONE 与 REAP 用最后一列给出结果或状态。 */
  if (record->event == PUT || record->event == GET)
    m = snprintf(text->suffix, sizeof text->suffix, ",%c,%u,%u,-\n",
                 record->kind, (unsigned)record->na, (unsigned)record->nb);
  else if (record->event == DONE || record->event == REAP)
    m = snprintf(text->suffix, sizeof text->suffix, ",%c,-,-,%d\n",
                 record->kind, record->value);
  else
    m = snprintf(text->suffix, sizeof text->suffix, ",%c,-,-,-\n",
                 record->kind);
  if (n < 0 || (size_t)n >= sizeof text->prefix || m < 0 ||
      (size_t)m >= sizeof text->suffix) {
    errno = EOVERFLOW;
    return -1;
  }
  parts[0] = (struct iovec){text->prefix, (size_t)n};
  parts[1] = (struct iovec){(void*)record->id, strlen(record->id)};
  parts[2] = (struct iovec){text->suffix, (size_t)m};
  return 0;
}

int trace_write(const Shared* shared, int fd) {
  enum { BATCH_ROWS = 32 }; /* 每批最多 96 个片段，低于 Linux 的 writev 上限。 */
  static char header[] = "seq,event,actor,pid,id,type,na,nb,value\n";
  struct iovec head = {header, sizeof header - 1};
  if (write_all(fd, &head, 1) == -1) return -1;

  unsigned count = __atomic_load_4(&shared->trace_count, __ATOMIC_ACQUIRE);
  /* 父进程回收完所有子进程后才写文件。数组下标从 0 开始，CSV 序号从 1 开始。 */
  for (unsigned index = 0; index < count;) {
    RowText text[BATCH_ROWS];
    struct iovec parts[3 * BATCH_ROWS];
    int rows = 0;
    while (rows < BATCH_ROWS && index < count) {
      if (format_row(&shared->trace[index], index + 1, &text[rows],
                     &parts[3 * rows]) == -1)
        return -1;
      ++index;
      ++rows;
    }
    if (write_all(fd, parts, 3 * rows) == -1) return -1;
  }
  return 0;
}

int trace_event(const Run* run, Event event, const Actor* actor, pid_t pid,
                const Task* task, int value) {
  if (ipc_lock(run->semid) == -1) return -1;
  int result = trace_locked(run, event, actor, pid, task, value);
  if (result == -1) {
    /* 即使解锁也失败，仍把最初记录事件时的错误交给调用方。 */
    int saved = errno;
    if (ipc_unlock(run->semid) == -1) perror("unlock after trace failure");
    errno = saved;
    return -1;
  }
  return ipc_unlock(run->semid);
}
