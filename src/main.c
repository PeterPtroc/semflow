#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "runtime.h"

/* 父进程负责读配置、创建共享资源、派生并回收子进程，最后统一写出 CSV。
   先保留输入文件的设备号和 inode，关闭输入后仍能检查输出是否指向同一文件。 */
static int read_input(const char* path, Config* config, struct stat* info) {
  FILE* input = fopen(path, "r");
  if (input == NULL) {
    perror(path);
    return -1;
  }
  int result = -1;
  if (fstat(fileno(input), info) == -1)
    perror("stat input");
  else
    result = config_read(input, config);
  if (fclose(input) == EOF) {
    perror("close input");
    result = -1;
  }
  return result;
}

static int open_output(const char* path, const struct stat* input_info) {
  /* 打开时不带 O_TRUNC。即使路径不同，硬链接或符号链接也可能指向输入文件。
     对打开的描述符检查文件类型和身份，确认安全后才清空原内容。 */
  int fd = open(path, O_WRONLY | O_CREAT | O_NONBLOCK | O_CLOEXEC, 0666);
  if (fd == -1) {
    perror(path);
    return -1;
  }
  struct stat info;
  if (fstat(fd, &info) == -1)
    perror("stat output");
  else if (!S_ISREG(info.st_mode))
    fprintf(stderr, "output must be a regular file\n");
  else if (info.st_dev == input_info->st_dev &&
           info.st_ino == input_info->st_ino)
    fprintf(stderr, "input and output refer to the same file\n");
  else if (ftruncate(fd, 0) == -1)
    perror("initialize output");
  else
    return fd;
  if (close(fd) == -1) perror("close output");
  return -1;
}

static pid_t reap(pid_t expected, int* status) {
  /* 正常运行传 -1 回收任一已退出的子进程，故障清理时按 PID 逐一回收。 */
  pid_t pid;
  do {
    pid = waitpid(expected, status, 0);
  } while (pid == -1 && errno == EINTR);
  return pid;
}

static int exit_status(int status) {
  return WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
}

static bool abort_children(const Run* run, const Config* config,
                           pid_t* children) {
  int status[MAX_ACTORS];
  bool all_reaped = true;
  /* children 只保留已创建且尚未回收的 PID。先通知所有剩余子进程终止，
     再逐个等待，避免有进程一直等着已失败的同伴释放资源。 */
  for (size_t i = 0; i < config->actor_count; ++i) {
    if (children[i] > 0 && kill(children[i], SIGKILL) == -1 && errno != ESRCH)
      perror("kill child");
  }
  for (size_t i = 0; i < config->actor_count; ++i) {
    if (children[i] > 0 && reap(children[i], &status[i]) == -1) {
      perror("waitpid during cleanup");
      all_reaped = false;
    }
  }
  if (!all_reaped) return false;
  /* 此时只剩父进程能写日志，可以直接补记 REAP，即使出错时锁未释放。 */
  for (size_t i = 0; i < config->actor_count; ++i) {
    if (children[i] > 0 &&
        trace_locked(run, REAP, &config->actors[i], children[i], NULL,
                     exit_status(status[i])) == -1)
      perror("trace REAP during cleanup");
  }
  return true;
}

static int close_type(const Run* run, const Config* config, TaskType type) {
  /* 本类生产者已全部回收。先在锁内标记关闭，再给每名同类消费者一份
     退出许可。尚在处理任务的消费者也能在下一次请求时领取。 */
  if (ipc_lock(run->semid) == -1) return -1;
  run->shared->closed[type] = true;
  return ipc_publish(run->semid, type, config->group_count[2 + type]);
}

static int run_children(const Run* run, const Config* config,
                        bool* all_reaped) {
  pid_t children[MAX_ACTORS] = {0};
  unsigned producers[TYPE_COUNT] = {config->group_count[0],
                                    config->group_count[1]};
  for (size_t i = 0; i < config->actor_count; ++i) {
    pid_t pid = fork();
    if (pid == -1) {
      perror("fork");
      goto failed;
    }
    if (pid == 0) {
      /* 子进程只运行下标 i 对应的角色。用 _exit 避免重复刷新继承的流。 */
      if (worker_run(run, config, i) == 0) _exit(EXIT_SUCCESS);
      fprintf(stderr, "%s: %s\n", config->actors[i].name, strerror(errno));
      _exit(EXIT_FAILURE);
    }
    children[i] = pid;
  }

  for (size_t remaining = config->actor_count; remaining != 0; --remaining) {
    int status;
    pid_t pid = reap(-1, &status);
    if (pid == -1) {
      perror("waitpid");
      goto failed;
    }
    size_t index = 0;
    while (index < config->actor_count && children[index] != pid) ++index;
    if (index == config->actor_count) {
      fprintf(stderr, "waitpid returned an unknown child\n");
      goto failed;
    }
    /* waitpid 已回收这个 PID。即使接下来的日志写入失败，清理时也不能再用它。 */
    children[index] = 0;
    const Actor* actor = &config->actors[index];
    int code = exit_status(status);
    if (trace_event(run, REAP, actor, pid, NULL, code) == -1) {
      perror("trace REAP");
      goto failed;
    }
    if (code != 0) {
      fprintf(stderr, "%s exited with status %d\n", actor->name, code);
      goto failed;
    }
    /* A、B 各自计数。最后一个同类生产者正常退出就关闭本类，无需等待
       另一类结束或队列排空。若先等所有消费者退出，它们可能还在等关闭通知。 */
    if (actor->produces && --producers[actor->type] == 0 &&
        close_type(run, config, actor->type) == -1) {
      perror("publish closure");
      goto failed;
    }
  }
  *all_reaped = true;
  return 0;

failed:
  *all_reaped = abort_children(run, config, children);
  return -1;
}

int main(int argc, char** argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: %s input.txt output.csv\n", argv[0]);
    return EXIT_FAILURE;
  }

  /* 未取得的资源保留无效值，便于所有失败分支共用 cleanup。 */
  Config config = {0};
  Run run = {.shared = MAP_FAILED, .semid = -1};
  int output_fd = -1;
  bool all_reaped = false;
  int result = EXIT_FAILURE;
  struct stat input_info;
  if (read_input(argv[1], &config, &input_info) == -1) goto cleanup;
  /* 若调用方忽略了 SIGCHLD，子进程可能被自动回收。恢复默认处理，
     让父进程能从 waitpid 取得每个退出状态。 */
  struct sigaction action = {.sa_handler = SIG_DFL};
  if (sigemptyset(&action.sa_mask) == -1 ||
      sigaction(SIGCHLD, &action, NULL) == -1) {
    perror("configure SIGCHLD");
    goto cleanup;
  }
  output_fd = open_output(argv[2], &input_info);
  if (output_fd == -1) goto cleanup;
  /* 匿名映射初始全零，两个 closed 标志均为假。MAP_SHARED 让 fork 后
     各进程的修改彼此可见，普通内存中的配置则只需继承并只读访问。 */
  run.shared = mmap(NULL, sizeof *run.shared, PROT_READ | PROT_WRITE,
                    MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  if (run.shared == MAP_FAILED) {
    perror("mmap");
    goto cleanup;
  }
  buffer_init(&run.shared->buffer, config.capacity);
  run.shared->trace_count = 0; /* 尚未 fork，只有父进程能写。 */
  run.semid = ipc_create(config.capacity);
  if (run.semid == -1) {
    perror("initialize semaphores");
    goto cleanup;
  }
  if (run_children(&run, &config, &all_reaped) == 0) result = EXIT_SUCCESS;

cleanup:
  if (run.semid != -1 && ipc_remove(run.semid) == -1) {
    perror("remove semaphores");
    result = EXIT_FAILURE;
  }
  /* all_reaped 表示共享日志已无人改写。即使运行失败，只要全部回收成功，
     仍可导出截至出错时已完整记录的事件和清理期间的 REAP。 */
  if (all_reaped && trace_write(run.shared, output_fd) == -1) {
    perror("write output");
    result = EXIT_FAILURE;
  }
  if (run.shared != MAP_FAILED &&
      munmap(run.shared, sizeof *run.shared) == -1) {
    perror("munmap");
    result = EXIT_FAILURE;
  }
  if (output_fd != -1 && close(output_fd) == -1) {
    perror("close output");
    result = EXIT_FAILURE;
  }
  config_destroy(&config);
  return result;
}
