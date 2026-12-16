#include "buffer.h"

#include <assert.h>
#if defined(DUALFLOW_BUFFER_CHECKS) && !defined(NDEBUG)
#include <string.h>
#endif

static unsigned size(const Buffer *buffer)
{
    return buffer->count[TYPE_A] + buffer->count[TYPE_B];
}

#ifndef NDEBUG
static void check(const Buffer *buffer)
{
    assert(buffer->capacity >= 2);
    assert(buffer->capacity <= MAX_CAPACITY);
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
    /* Slots become active only when initialized by buffer_put. */
    buffer->capacity = capacity;
    buffer->count[TYPE_A] = 0;
    buffer->count[TYPE_B] = 0;
    check(buffer);
}

static inline void task_copy(Task *dest, const Task *src)
{
    dest->id = src->id;
    dest->type = src->type;
    dest->value = src->value;
    dest->producer = src->producer;
}

void buffer_put(Buffer *buffer, const Task *task)
{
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
    task_copy(&buffer->slots[total], task);
    ++buffer->count[task->type];
    check(buffer);
}

bool buffer_get(Buffer *buffer, TaskType type, Task *task)
{
    check(buffer);
    assert((unsigned)type < TYPE_COUNT);
    if (buffer->count[type] == 0)
        return false;

    unsigned total = size(buffer);
    unsigned index = 0;
    for (; index < total; ++index) {
        if (buffer->slots[index].type == type)
            break;
    }
    /* During abort, SEM_UNDO can release the mutex halfway through a
       previous consumer's shift, before it decremented the lane count. */
    if (index >= total)
        return false;
    task_copy(task, &buffer->slots[index]);
    for (unsigned next = index + 1; next < total; ++next)
        task_copy(&buffer->slots[next - 1], &buffer->slots[next]);
    --buffer->count[type];
    check(buffer);
    return true;
}
