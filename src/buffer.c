#include "buffer.h"

#include <assert.h>
#include <string.h>

static unsigned size(const Buffer *buffer)
{
    return buffer->count[TYPE_A] + buffer->count[TYPE_B];
}

#ifndef NDEBUG
static void check(const Buffer *buffer)
{
    assert(buffer->capacity >= 2 && buffer->capacity <= MAX_CAPACITY);
    assert(buffer->count[TYPE_A] < buffer->capacity);
    assert(buffer->count[TYPE_B] < buffer->capacity);
    assert(size(buffer) <= buffer->capacity);

#ifdef DUALFLOW_BUFFER_CHECKS
    unsigned counts[TYPE_COUNT] = {0};
    for (unsigned i = 0; i < size(buffer); ++i) {
        const Task *task = &buffer->slots[i];
        assert(task->type == TYPE_A || task->type == TYPE_B);
        assert(task->id != NULL && task->id[0] >= '1' && task->id[0] <= '9');
        ++counts[task->type];
    }
    assert(counts[TYPE_A] == buffer->count[TYPE_A]);
    assert(counts[TYPE_B] == buffer->count[TYPE_B]);
#endif
}
#else
#define check(buffer) ((void)0)
#endif

void buffer_init(Buffer *buffer, unsigned capacity)
{
    *buffer = (Buffer){.capacity = capacity};
    check(buffer);
}

void buffer_put(Buffer *buffer, Task task)
{
    check(buffer);
    assert(task.type == TYPE_A || task.type == TYPE_B);
    assert(task.id != NULL && task.id[0] >= '1' && task.id[0] <= '9');
    assert(size(buffer) < buffer->capacity);
    assert(buffer->count[task.type] < buffer->capacity - 1);
#if defined(DUALFLOW_BUFFER_CHECKS) && !defined(NDEBUG)
    for (unsigned i = 0; i < size(buffer); ++i)
        assert(strcmp(buffer->slots[i].id, task.id) != 0);
#endif
    buffer->slots[size(buffer)] = task;
    ++buffer->count[task.type];
    check(buffer);
}

bool buffer_get(Buffer *buffer, TaskType type, Task *task)
{
    check(buffer);
    assert(type == TYPE_A || type == TYPE_B);
    if (buffer->count[type] == 0)
        return false;

    unsigned total = size(buffer);
    unsigned index = 0;
    while (index < total && buffer->slots[index].type != type)
        ++index;
    assert(index < total);
    *task = buffer->slots[index];
    assert(task->id != NULL);
    memmove(&buffer->slots[index], &buffer->slots[index + 1],
            (total - index - 1) * sizeof buffer->slots[0]);
    --buffer->count[type];
    check(buffer);
    return true;
}
