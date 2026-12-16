#ifndef DUALFLOW_PROTOCOL_H
#define DUALFLOW_PROTOCOL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

#define MAX_CAPACITY 32
#define MAX_GROUP_SIZE 8
#define MAX_ACTORS (4 * MAX_GROUP_SIZE)
#define MAX_TASKS 100

typedef enum { TYPE_A, TYPE_B, TYPE_COUNT } TaskType;

typedef struct Task {
    const char *id; /* Canonical decimal text in immutable memory inherited by fork. */
    TaskType type;
    int value;
    size_t producer;
} Task;

typedef struct Actor {
    char name[4];
    TaskType type;
    bool produces;
    int start_ms;
    int work_ms;
} Actor;

typedef struct Config {
    unsigned capacity;
    unsigned group_count[4]; /* PA, PB, CA, CB */
    size_t actor_count;
    size_t task_count;
    Actor actors[MAX_ACTORS];
    Task tasks[MAX_TASKS];
} Config;

int config_read(FILE *input, Config *config);
void config_destroy(Config *config);

#endif
