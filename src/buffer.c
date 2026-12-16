#include "buffer.h"

#include <assert.h>
#include <unistd.h>
#if defined(DUALFLOW_BUFFER_CHECKS) && !defined(NDEBUG)
#include <string.h>
#endif

static unsigned size(const Buffer* buffer) {
  return buffer->count[TYPE_A] + buffer->count[TYPE_B];
}

static void check(const Buffer* buffer) {
  /* 单类最多占 K−1 格，故 MAX_CAPACITY 可专门标记“左移尚未完成”。
     若消费者中途退出，SEM_UNDO 会释放锁，但不会修好数组。接手者必须
     在计算长度或读取槽位前退出。即使关闭断言，这两项检查也要保留。 */
  if (buffer->count[TYPE_A] == MAX_CAPACITY) _exit(1);
  if (buffer->count[TYPE_B] == MAX_CAPACITY) _exit(1);
#ifndef NDEBUG
  assert(buffer->capacity >= 2);
  assert(buffer->capacity <= MAX_CAPACITY);
  assert(buffer->count[TYPE_A] < buffer->capacity);
  assert(buffer->count[TYPE_B] < buffer->capacity);
  assert(size(buffer) <= buffer->capacity);

#ifdef DUALFLOW_BUFFER_CHECKS /* 遍历有效区，独立核对两类的实际数量。 */
  unsigned counts[TYPE_COUNT] = {0};
  for (unsigned i = 0; i < size(buffer); ++i) {
    const Task* task = &buffer->slots[i];
    assert(task->type == TYPE_A || task->type == TYPE_B);
    assert(task->id != NULL && task->id[0] >= '1' && task->id[0] <= '9');
    ++counts[task->type];
  }
  assert(counts[TYPE_A] == buffer->count[TYPE_A]);
  assert(counts[TYPE_B] == buffer->count[TYPE_B]);
#endif
#endif
}

void buffer_init(Buffer* buffer, unsigned capacity) {
  /* 两个计数为零即表示空队列，尚未放入任务的槽位不会被读取。 */
  buffer->capacity = capacity;
  buffer->count[TYPE_A] = 0;
  buffer->count[TYPE_B] = 0;
  check(buffer);
}

/* 用 noipa 限制 GCC 的跨函数优化，避免在 -O2 下把搬移前后的计数写入
   合并或移过复制操作。这样中途退出时，其他进程仍能识别未完成的搬移。 */
__attribute((noipa)) static void task_copy(Task* dest, const Task* src) {
  dest->id = src->id;
  dest->type = src->type;
  dest->value = src->value;
  dest->producer = src->producer;
}

void buffer_put(Buffer* buffer, const Task* task) {
  check(buffer);
  assert((unsigned)task->type < TYPE_COUNT);
  assert(task->id != NULL);
#ifndef NDEBUG
  unsigned first = (unsigned)*task->id;
  assert(first >= '1');
  assert(first <= '9');
#endif
  unsigned total = size(buffer);
  assert(total < buffer->capacity);
  assert(buffer->count[task->type] < buffer->capacity - 1);
#if defined(DUALFLOW_BUFFER_CHECKS) && !defined(NDEBUG)
  for (unsigned i = 0; i < total; ++i)
    assert(strcmp(buffer->slots[i].id, task->id) != 0);
#endif
  task_copy(&buffer->slots[total], task); /* 先写队尾，再将新槽位计入有效区。 */
  ++buffer->count[task->type];
  check(buffer);
}

bool buffer_get(Buffer* buffer, TaskType type, Task* task) {
  check(buffer);
  assert((unsigned)type < TYPE_COUNT);
  if (buffer->count[type] == 0) return false;

  /* 从头找第一个同类任务。例如 [A7, B3, A5] 中取 B 会跳过 A7，
     取走 B3 后仍是 [A7, A5]，两类各自的相对次序都保持不变。 */
  unsigned total = size(buffer);
  unsigned index = 0;
  for (; index < total; ++index) {
    if (buffer->slots[index].type == type) break;
  }
  /* 本类计数大于零却找不到任务，不能再按该下标访问数组。 */
  if (index >= total) _exit(1);
  task_copy(task, &buffer->slots[index]);
  /* 先保存取出的任务，再标记搬移中。从前向后左移可避免覆盖未读的源槽位。
     全部复制完成后一次写回实际计数，原尾槽自动落在有效区之外。 */
  unsigned remaining = buffer->count[type] - 1;
  buffer->count[type] = MAX_CAPACITY;
  for (unsigned next = index + 1; next < total; ++next)
    task_copy(&buffer->slots[next - 1], &buffer->slots[next]);
  buffer->count[type] = remaining;
  check(buffer);
  return true;
}
