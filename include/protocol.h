#ifndef DUALFLOW_PROTOCOL_H
#define DUALFLOW_PROTOCOL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

#define MAX_CAPACITY 32
#define MAX_GROUP_SIZE 8
#define MAX_ACTORS (4 * MAX_GROUP_SIZE)
#define MAX_TASKS 100

/* A、B 的值同时用作数组下标和同组信号量的偏移。TYPE_COUNT 只表示类别数。 */
typedef enum { TYPE_A, TYPE_B, TYPE_COUNT } TaskType;

typedef struct Task {
  /* ID 以去掉正号和前导零的十进制串保存，长度不受机器整数位宽限制。
     父进程在 fork 前分配，子进程只读。复制任务时只需复制指针。 */
  const char* id;
  TaskType type;
  int value;
  size_t producer; /* 在 actors 中的下标，从 0 开始。 */
} Task;

/* 每个 Actor 对应一个子进程。PA1 是 A 类第 1 个生产者，CB2 是 B 类第 2 个消费者。 */
typedef struct Actor {
  char name[4];
  TaskType type;
  bool produces;
  int start_ms; /* 首次请求前的延迟。 */
  int work_ms;  /* 生产者两次投放之间的延迟，或消费者每次取出后的处理时间。 */
} Actor;

typedef struct Config {
  unsigned capacity;
  unsigned group_count[4]; /* 按 PA、PB、CA、CB 排列，与 actors 的分组顺序一致。 */
  size_t actor_count;
  size_t task_count;
  Actor actors[MAX_ACTORS];
  Task tasks[MAX_TASKS];
} Config;

/* 传入已清零的 Config。读取中途失败时也要用 config_destroy 释放已保存的 ID。 */
int config_read(FILE* input, Config* config);
void config_destroy(Config* config);

#endif
