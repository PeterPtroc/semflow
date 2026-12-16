#ifndef DUALFLOW_BUFFER_H
#define DUALFLOW_BUFFER_H

#include "protocol.h"

/* 两类任务共用一个数组。前 count[TYPE_A] + count[TYPE_B] 项有效，按放入顺序排列。
   只看其中某一类，就得到协议证明中该类的 queue。 */
typedef struct Buffer {
  unsigned capacity;
  unsigned count[TYPE_COUNT];
  Task slots[MAX_CAPACITY];
} Buffer;

/* 在 fork 前初始化。运行时由调用方先申请相应许可并持有 MUTEX，函数内部不加锁。 */
void buffer_init(Buffer* buffer, unsigned capacity);
void buffer_put(Buffer* buffer, const Task* task);
/* 取出最早放入的同类任务。若返回 false，调用方仍持锁，需检查 closed[type]。 */
bool buffer_get(Buffer* buffer, TaskType type, Task* task);

#endif
