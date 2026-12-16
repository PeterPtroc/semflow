#ifndef DUALFLOW_BUFFER_H
#define DUALFLOW_BUFFER_H

#include "protocol.h"

typedef struct Buffer {
    unsigned capacity;
    unsigned count[TYPE_COUNT];
    Task slots[MAX_CAPACITY];
} Buffer;

/* The caller holds the shared mutex for all operations after initialization. */
void buffer_init(Buffer *buffer, unsigned capacity);
void buffer_put(Buffer *buffer, const Task *task);
bool buffer_get(Buffer *buffer, TaskType type, Task *task);

#endif
