#include "protocol.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>

static const char whitespace[] = " \t\r\n\v\f";

static bool number(const char *text, int min, int max, int *out)
{
    char *end;
    errno = 0;
    long value = strtol(text, &end, 10);
    if (errno != 0 || text == end || *end != '\0' || value < min || value > max)
        return false;
    *out = (int)value;
    return true;
}

static bool parse_config(Config *config, char **fields)
{
    static const char roles[] = "PPCC";
    static const char types[] = "ABAB";
    int capacity;
    if (!number(fields[1], 2, MAX_CAPACITY, &capacity))
        return false;
    config->capacity = (unsigned)capacity;
    for (size_t group = 0; group < 4; ++group) {
        int count;
        if (!number(fields[group + 2], 1, MAX_GROUP_SIZE, &count))
            return false;
        config->group_count[group] = (unsigned)count;
        for (int i = 1; i <= count; ++i) {
            Actor *actor = &config->actors[config->actor_count++];
            actor->name[0] = roles[group];
            actor->name[1] = types[group];
            actor->name[2] = (char)('0' + i);
            actor->name[3] = '\0';
            actor->type = group % 2 == 0 ? TYPE_A : TYPE_B;
            actor->produces = group < 2;
        }
    }
    return true;
}

static bool parse_delay(Config *config, char **fields)
{
    int start, work;
    if (!number(fields[2], 0, 3000, &start) || !number(fields[3], 0, 3000, &work))
        return false;
    for (size_t i = 0; i < config->actor_count; ++i) {
        Actor *actor = &config->actors[i];
        if (strcmp(actor->name, fields[1]) == 0) {
            actor->start_ms = start;
            actor->work_ms = work;
            return true;
        }
    }
    return false;
}

static const char *normalize_task_id(const char *id)
{
    if (*id == '+')
        ++id;
    id += strspn(id, "0");
    if (*id == '\0')
        return NULL;
    if (id[strspn(id, "0123456789")] != '\0')
        return NULL;
    return id;
}

static const char *parse_task(Config *config, char **fields)
{
    if (config->task_count == MAX_TASKS)
        return "too many tasks";
    TaskType type;
    if (strcmp(fields[2], "A") == 0)
        type = TYPE_A;
    else if (strcmp(fields[2], "B") == 0)
        type = TYPE_B;
    else
        return "invalid task type";

    int producer, value;
    if (!number(fields[3], 1, (int)config->group_count[type], &producer))
        return "invalid producer or value";
    if (!number(fields[4], -1000, 1000, &value))
        return "invalid producer or value";

    const char *id = normalize_task_id(fields[1]);
    if (id == NULL)
        return "task ID must be a positive decimal integer";
    for (size_t i = 0; i < config->task_count; ++i) {
        if (strcmp(config->tasks[i].id, id) == 0)
            return "duplicate task ID";
    }
    char *copy = strdup(id);
    if (copy == NULL)
        return "cannot allocate task ID";
    size_t first = type == TYPE_A ? 0 : config->group_count[TYPE_A];
    Task *task = &config->tasks[config->task_count];
    task->id = copy;
    task->type = type;
    task->value = value;
    task->producer = first + (size_t)producer - 1;
    ++config->task_count;
    return NULL;
}

static size_t record_size(const char *keyword, bool has_config)
{
    if (!has_config)
        return strcmp(keyword, "CONFIG") == 0 ? 6 : 0;
    if (strcmp(keyword, "DELAY") == 0)
        return 4;
    return strcmp(keyword, "TASK") == 0 ? 5 : 0;
}

static const char *parse_record(Config *config, size_t count, char **fields)
{
    if (count == 6)
        return parse_config(config, fields) ? NULL : "invalid CONFIG";
    if (count == 4)
        return parse_delay(config, fields) ? NULL : "invalid DELAY";
    return parse_task(config, fields);
}

int config_read(FILE *input, Config *config)
{
    char *line = NULL;
    char *fields[6];
    size_t capacity = 0, line_no = 0, start_line = 0, count = 0, expected = 0;
    bool has_config = false;
    const char *error = NULL;
    int result = -1;
    for (;;) {
        ssize_t length = getline(&line, &capacity, input);
        if (length < 0) {
            if (!feof(input) || ferror(input))
                perror("read input");
            else if (!has_config)
                fprintf(stderr, "input: missing CONFIG\n");
            else if (count != 0)
                error = "incomplete record";
            else
                result = 0;
            break;
        }
        ++line_no;
        if (memchr(line, '\0', (size_t)length) != NULL) {
            start_line = line_no;
            error = "embedded NUL";
            break;
        }
        char *context;
        for (char *word = strtok_r(line, whitespace, &context); word != NULL;
             word = strtok_r(NULL, whitespace, &context)) {
            if (count == 0) {
                start_line = line_no;
                expected = record_size(word, has_config);
                if (expected == 0) {
                    error = has_config ? "expected DELAY or TASK" : "expected CONFIG";
                    break;
                }
            }
            fields[count] = strdup(word);
            if (fields[count] == NULL) {
                error = "cannot allocate input field";
                break;
            }
            if (++count == expected) {
                error = parse_record(config, count, fields);
                if (error != NULL)
                    break;
                has_config = true;
                while (count != 0)
                    free(fields[--count]);
            }
        }
        if (error != NULL)
            break;
    }

    if (error != NULL)
        fprintf(stderr, "input line %zu: %s\n", start_line, error);
    while (count != 0)
        free(fields[--count]);
    free(line);
    return result;
}

void config_destroy(Config *config)
{
    for (size_t i = 0; i < config->task_count; ++i)
        free((void *)config->tasks[i].id);
}
