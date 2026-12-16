# SemFlow 正确性与证明覆盖

[同步协议验证](../verification/README.md)使用 `make prove`，覆盖合法输入下同步协议的容量、分类额度、FIFO、任务守恒、无死锁与弱公平调度下的终止。

**整程序仍为部分验证。** [第二阶段源码记录](../verification/docs/STAGE2.md)列出了当时已通过的正常执行、非法输入和缓冲区检查。下文的覆盖矩阵记录各项局部证明的范围。可恢复故障安全仍未证明，原整程序入口改为 `make prove-full`，会返回非零。

## 验收依据

以仓库随附的《操作系统课程设计》任务书-物联网-2026-更新版.docx 为准。核对文件的 SHA-256 为 `550473ad153d30ab5bafc4716140b6ebed0cc8addacb2613840630ead7f9de40`。以下矩阵中的章节编号均指该文件。随附的 `os_feasibility.zip` v2.0 检测基础环境能力，在本次 Ubuntu 26.04 ARM64 环境中返回 `FEASIBLE`。任务书第五节说明教师使用未公布测例和自动检查。随附文件未包含正式验收器。

## 同步协议

手工论证假设 `K >= 2`，每类至少一个生产者和消费者，任务有限且 ID 唯一。系统调用正常返回，临界区和模拟延迟均有限，可运行的进程能得到调度。

## 共享数组与原子操作

父进程校验输入后准备共享映射、System V 信号量和输出文件，再用 `fork` 创建子进程。初值为 `MUTEX=1`、`EMPTY=K`、`QUOTA[t]=K−1`、`READY[t]=0`。`C_t` 是类型 `t` 的消费者数。

| 操作 | 原子申请 | 持锁提交 | 原子释放 |
| --- | --- | --- | --- |
| 生产 | `QUOTA[t]−1, EMPTY−1, MUTEX−1` | 追加任务，记录 `PUT` | `MUTEX+1, READY[t]+1` |
| 消费 | `READY[t]−1, MUTEX−1` | 取出本类队首，记录 `GET` | `MUTEX+1, EMPTY+1, QUOTA[t]+1` |
| 分类关闭 | `MUTEX−1` | 设置 `closed[t]` | `MUTEX+1, READY[t]+C_t` |
| 消费者退出 | `READY[t]−1, MUTEX−1` | 确认该类队列为空且已关闭 | `MUTEX+1` |

按类型 `t` 投影共享数组得到 `Q_t`。追加只改变本类队尾；出队查找首个同类任务，将后续占用槽逐个左移，保留其余任务的相对顺序。因此本类放入历史始终等于取出历史接上 `Q_t`，即 `PUT_t = GET_t ⧺ Q_t`。

## 守恒与关闭

每次释放互斥锁后，设 `n_t=|Q_t|`，`e_t` 为已经发布且尚未消耗的退出许可数，则有

```text
EMPTY + n_A + n_B = K
QUOTA[t] + n_t = K - 1
READY[t] = n_t + e_t
```

初态满足三式。一次生产消耗空位和额度，增加一个任务与一个就绪许可。一次消费归还空位和额度，同时减少一个任务与一个就绪许可。发布关闭和领取退出许可时，`READY[t]` 与 `e_t` 同增同减。锁内也满足容量约束，因为追加前必须成功取得总空位和本类额度。

每个 ID 只沿待生产、已入队、在处理、已完成四个状态前进。`GET` 遵守分类 FIFO，消费者释放槽位后才开始延迟和加工。

父进程回收本类最后一个生产者后发放 `C_t` 个退出许可。消费者优先取任务，所以队列排空后，`e_t` 恰好等于本类尚未领取退出许可的消费者数。空队列、尚未启动和仍在加工的消费者都服从同一规则。

## 死锁与终止

`semop` 原子申请使等待者不会占住部分资源。例如 `K=2` 且 A 已占一格时，另一 A 生产者等待额度，A 消费者仍可取走任务，B 生产者也可申请剩余空位。

持锁者能完成临界区。锁空闲时，非空队列的消费者可取任务或先完成在手任务。队列为空且还有待生产任务时可放入。任务耗尽后则可完成处理、回收进程、发布关闭或领取退出许可。

模型至多前进 `7M + 2P + 4C + 6` 步。每个任务占 7 步，每个生产者退出和回收占 2 步，每个消费者领取许可、退出和回收占 4 步，每类关闭占 3 步。在 `WF_vars(Progress)` 下，持续可推进的系统最终完成全部任务并回收进程。

## 轨迹和故障处理

`trace_locked` 在共享内存中记录逻辑顺序及容量快照。父进程回收子进程后再格式化并分批写 CSV，处理短写和 `EINTR`。最多记录 548 个事件，每个任务五个事件，另加每名消费者最后一次请求和每个子进程一次回收。

只有互斥锁使用 `SEM_UNDO`。子进程异常退出或 `fork` 失败时，父进程终止并回收剩余子进程，再清理 IPC 资源。

[TLA+](../verification/models/DualFlow.tla) 和 [Python BFS](../verification/scripts/model.py) 按表中的申请、提交与释放拆分协议，抽象掉实际延迟、文件写入和系统调用故障。五个配置各自的不同状态数为 1,042、42,537、459、1,056 和 199，合计 45,293。TLC 和 BFS 的计数一致。

## 形式化规格与参数化定理

- [`Input.v`](../verification/rocq/Input.v) 定义字节空白分词、记录语法、数值范围、按数值判重、延迟覆盖和生产者计划。记录可以跨行。十进制 ID 的数学值用任意精度的 `Z` 表示，词法关系允许前导零和正号。任务书未规定重复 `DELAY` 的语义，本工程沿用最后一次设置生效的解释。[`Workload.v`](../verification/rocq/Workload.v) 证明按生产者投影保留所有输入任务，并将合法输入规格连接到抽象完成定理 `valid_input_abstract_completes`。
- [`DecimalPrefix.v`](../verification/rocq/DecimalPrefix.v) 证明任何有限字节词元都有十进制最长前缀判定。当前缀覆盖整个词元时，其值恰为输入语法定义的整数。`lex_token_spacing` 证明规格分词产生的词元没有空白。
- [`IdNormalization.v`](../verification/rocq/IdNormalization.v) 证明去掉可选正号和前导零后，任意有限长度的合法 ID 保留原数值，规范串相等当且仅当数值相等。证明对任意有限长度成立。生产 `normalize_task_id` 已连接到这条规格。
- [`Observation.v`](../verification/rocq/Observation.v) 用带时间的运行里程碑规定创建、请求、更新、释放、计算、退出和回收的顺序。CSV 只投影课程规定的六种事件。快照由更新后的队列决定，`DONE` 与 `GET` 的全局顺序可以不同，序号连续，文件行可按序号重排。有效运行须保留当前输入上的真实 PID、逻辑进程身份和退出状态。`invalid_input_outcome` 与 `recoverable_failure_outcome` 规定两个独立的异常契约。
- [`Protocol.v`](../verification/rocq/Protocol.v) 分别建模申请、提交和释放，使用独立的信号量计数与工作进程阶段。`owners` 统计锁的持有者，`used_slots` 包含已申请未插入和已取出未释放的槽位，`ready` 扣除已插入未发布和已领取未提交的许可，另计算已经发出及消耗的关闭许可。
- [`Safety.v`](../verification/rocq/Safety.v) 在任意有限计划上证明任务在**剩余任务、队列、消费者暂持、完成历史**间按项守恒。每个生产者已提交前缀与剩余后缀拼接后仍等于原计划。任务 ID 全局唯一时，同类 PUT、GET、DONE 历史均无重复 ID，终态的完成历史是输入任务的一个排列。
- [`Progress.v`](../verification/rocq/Progress.v) 证明空闲的锁、持锁阶段、非空队列、空队列待生产、关停待发布等情形构成穷尽的抽象推进论证。[`Liveness.v`](../verification/rocq/Liveness.v) 和 [`Fair.v`](../verification/rocq/Fair.v) 证明每个推进动作恰好减少一单位秩，初态秩为 `7M + 2P + 4C + 6`。抽象弱公平的前提是可推进的状态不能一直停留在原处。证明把这个前提与无死锁和有限秩结合，推出到达终态及任务完成。秩界计量模型动作，验收耗时还受输入、实际延迟、调度及 I/O 影响。
- [`ProtocolTrace.v`](../verification/rocq/ProtocolTrace.v) 将抽象 `PUT`、`GET`、`DONE` 步精化到观测规格的重放关系。快照等于提交后的两类队列长度，终态的 `DONE` 任务是输入任务的一个排列。这条投影不涵盖请求、回收、PID 真实性或时间。
- [`SysV.v`](../verification/rocq/SysV.v) 证明原子批次的数值更新与协议的资源增量一致，失败不提交批次前缀，只有互斥项调整 `SEM_UNDO`。课程容量和消费者数量下，所有抽象的信号量值均不超过 Linux 上界。

Rocq 的 `LocalStep` 依次对应 TLA+ 的 PutAcquire/Commit/Publish、GetAcquire/Commit/Release、Done、ExitCommit/ConsumerExit、Reap 和 CloseAcquire/Commit/Publish。Rocq 通过列表位置标记进程，以已提交前缀和剩余后缀表达 TLA+ 的 `nextJob`，以阶段计数表达 `owner` 和许可扣减。TLA+ 设有最后一个生产者被回收后立即进入待关闭的父进程阶段。Rocq 允许在关闭拿锁前记录多个回收，安全与活性定理覆盖这一附加交错。两种模型间的模拟关系仍待机器证明。Rocq 的抽象推进也暂未精化到 `normal_timeline` 的完整带时间观测。

## 验收与证明覆盖矩阵

| 任务书要求 | 规格或定理 | 源码范围 | 前提 | 状态 | 剩余义务 |
| --- | --- | --- | --- | --- | --- | --- |
| 四.2 CONFIG、DELAY、TASK、ID、顺序及边界 | `valid_input`、`valid_input_bounds`、`producer_plans_cover_input`、`body_record_size`、`body_number`、`number_contract_exact`、`body_normalize_task_id`、`answer_nonnull_iff_positive_decimal` | `config.c:record_size/number/normalize_task_id` | C locale，词元在有效 C 字符串对象中。`strcmp`、`strtol`、`strspn` 和 `errno` 符合外部契约 | 数值范围、关键字分派及 ID 规范化的局部接受与拒绝条件通过 | 建立实际读取循环的记录前缀不变量 |
| 四.2 链接后的数值解析 | `linked_number_call`、`linked_number_executes`、`number_contract_exact` | 链接后的 `config.c:number`，从入口到返回 | C locale 下的 `strtol` 回复语义，无空白 C 字符串，调用者拥有可写出参和私有 `errno`，共享映射尚未建立 | 对每个建模回复执行实际守卫。成功写入范围内的完整十进制整数，拒绝保留出参原值。两支都释放 `end` 栈块并保留调用者帧和堆表 | 已在 DELAY 的两个调用处使用。CONFIG 和 TASK 的调用处仍需组合 |
| 六单元链接后的进程调度 | `ordinary_view_path_schedules`、`ordinary_view_schedule_forced`、`stable_peers_preserve_view`、`committed_semop_preserves_mapping` | `ClightLocal` 与 `ProcessCore` 的链接后普通步及成功的 `semop` | 单进程普通步从当前共享快照执行，各步可导入并导出映射。其他进程的步须保持该快照 | 普通片段可由实际调度执行。启用的普通步决定所选进程的下一步。成功的 `semop` 保留共享字节 | 从 fork、mmap 和持锁控制流证明跨进程的权限分配和共享快照稳定性。把其他外部规则及实际事件串接到协议 |
| 四.2 CONFIG 字段与角色初始化 | `body_parse_config`、`parse_config_reply_refines`、`initialized_actors_match` | `config.c:parse_config` | 六个有效词元，具有零延迟的空配置，`strtol` 和 `errno` 符合外部契约 | 已证各字段的接受和拒绝。成功按 PA、PB、CA、CB 顺序建立恰好所声明的角色并保留零延迟 | 从 `main` 的实际初始化建立空配置权限，由整文件解析建立词元前提 |
| 四.2 记录分派、跨行空白与嵌入 NUL | `complete_record_parser_composition`、`lex_normal_lines`、`config_read_scans_and_checks_nul`、`strtok_call_realizes_contract`、`config_read_line_words`、`config_read_reads_and_tokenizes` | `config.c:parse_record/record_size` 及 `config_read` 的扫描、NUL 出错分支、首次分词和内层循环 | 记录分派取得完整词元。扫描获得行缓冲区实际长度和字节。分词获得有效的行后缀与 `context` 单元权限 | 读行、长度检查、扫描和分词已在同一函数环境下组合。无 NUL 的行交给实际内层循环。该循环正常完成时恰好消费本行词元并交还缓冲区。停在词元错误时保留出错位置、活字段和行缓冲区各段所有权 | 接上外层的错误检查、循环不变量和公共退出，并将外部调用模型接入调度语义 |
| 四.2 链接后的记录调用与返回 | `linked_reader_short_record_next`、`linked_reader_full_record_calls_parser`、`linked_reader_dispatches_full_record`、`record_dispatch_returns_reply`、`linked_reader_releases_committed_fields` | `config.c:config_read/parse_record`，包括三个处理函数的调用边界 | 词元游标、六槽字段和准确的堆表。回复路径要求处理函数已经产生相应回复，并能解析诊断指针 | 字段不足时到下一词元调用并严格减少待扫描字节。字段齐备时在同一链接程序调用对应处理函数。收到成功回复后逐项释放暂存字段 | 证明三种处理函数的实际执行，接上成功后的分词和错误后的公共清理 |
| 四.2 有限输入、跨行记录和 EOF | `normal_file_reads_lex`、`normal_getline_reply_enabled`、`config_read_scheduled_checked_getline`、`successful_read_end` | 链接后的 `config_read` 外层循环读行、长度守卫和流标志 | 进入读行前持有流、行缓冲区、堆表及 `errno` 权限。正常读行的载荷可用 `ssize_t` 表示 | 证明建模回复的内存和所有权转换。正返回到达扫描前，负返回执行 `feof` 及必要的 `ferror`，带着可清理的缓冲区到达 EOF 处理分支 | 证明 glibc 原地扩容到 CompCert 块模型的投影。组合逐行扫描、词元循环与 EOF 的拒绝和故障分支，证明整文件有限推进 |
| 四.2 字段入槽、记录提交及临时缓冲区释放 | `config_read_consumes_word`、`reader_free_realizes_contract`、`config_read_cleanup_preserves_receipt`、`reader_cleanup_returns`、`linked_read_input_parser_cleanup` | `config.c:config_read` 的记录处理、清理和栈释放，链接后的 `main.c:read_input` 调用者续延 | 六槽数组、解析退出证据、堆表一致性及活分配权限 | 实际 `free` 调度释放外层保留的字段与行，`Mem.free_list` 释放四个局部块。调用者在 `fclose` 调用点保留配置、活 ID 及 `config_destroy` 的回收权限 | 从整文件步骤导出退出证据，约束每个调度释放所用的堆表，解除 `input_parser_spec` 导入 |
| 四.2 输入校验的跨单元入口与干净 EOF | `linked_read_input_starts_reader`、`linked_read_input_clean_eof_to_close`、`ordinary_input_step_forced` | `main.c:read_input` 的成功 `fstat` 分支和 `config.c:config_read` 的初始化、外层循环及零返回分支 | 成功的文件状态读取，四个解析局部块的完整所有权。EOF 段从完整的读行历史、已接受的文法前缀及清理资源出发 | 链接后的调用进入实际解析循环。读行历史完备时，零返回到达 `fclose` 调用点并给出 `valid_input`。已启用的普通步决定所选进程的下一步 | `fopen/fileno/fstat/fclose` 回复、输入不变量、错误分支与整程序精化 |
| 四.2 带行号的输入诊断 | `line_report_enters_external`、`line_report_realizes_call`、`config_read_scheduled_report` | `config.c:config_read` 的 `if (error)` 和 `fprintf` 调用 | 错误指针与静态格式字符串有效，`stderr` 及符号已初始化 | 可变参数规则求值 `%zu` 和 `%s` 参数。建模的短写、失败和正常回复更新诊断流与 `errno` 后进入公共清理 | 从连续的实际读入器步骤建立报告前置条件，并接上 EOF 处的 `perror` 和缺少 CONFIG 的诊断 |
| 四.2 DELAY 数值守卫及资源归还 | `record_number_at_field`、`linked_delay_parses_number_fields`、`linked_delay_rejects_bad_numbers` | 链接后的 `config.c:parse_delay` 从入口到角色查询，或因数值无效返回 | 字段数组的索引 2、3 指向无空白词元，栈和 `errno` 的私有内存由 CompCert 与 libc 模型解释 | 启动延迟无效时跳过第二次调用。任一字段无效时在角色查询前拒绝并释放两个栈块。两个有效数值进入角色查询，数值仍保存在对应栈块中 | 连接角色比较、成功更新与记录调用者 |
| 四.2 DELAY 对象、数值范围与重复设置 | `body_parse_delay`、`parse_delay_reply_refines`、`record_parser_composition` | `config.c:parse_delay` 及其内部调用 `number` | 已建立的角色表和有效词元，`strcmp`、`strtol` 和 `errno` 符合外部契约 | 数值或角色名不合法时拒绝并保留角色表。成功仅修改目标的延迟，符合最后一次设置生效的解释 | 证明整文件解析建立并维护角色表和词元前提 |
| 四.2 TASK 字段、数字 ID 判重和存储顺序 | `body_parse_task`、`task_parser_composition`、`canonical_bytes_detects_duplicate`、`parse_task_reply_refines` | `config.c:parse_task` 及其内部调用 `number`、`normalize_task_id` | 有效词元和组人数，任务表表示已接受的前缀，`strdup` 及数值、字符串接口遵守契约 | 函数体区分非法记录和分配失败。成功将符合输入语法的任务追加到表尾。已核对字节判重与数值判重等价 | 由整文件解析建立词元、前缀和堆表不变量，并把分配调用接入进程调度 |
| 四.2 字符串分配、错误返回和配置内存释放 | `strdup_call_realizes_contract`、`body_config_destroy`、`free_call_realizes_contract`、`free_head_effect` | `config.c:parse_task/config_destroy` 的契约及 `strdup`、`free` 外部调用模型 | 词元、活分配权限和 VST 外部堆表一致 | 成功分配导出新字符串的完整权限，失败保留堆表。释放按所属块更新堆表。其余权限保持 | 在 `config_read` 和 `main` 中建立堆表不变量，接入进程调度并证明继承 ID 的寿命 |
| 二.1、四.2 每组真实子进程与独立 PID，无任务也启动 | `actor_exists`、`scheduled_fork_copies_snapshot`、`scheduled_fork_inherits_task_ids`、`scheduled_map_separates_task_ids`、`body_reap` | `main.c:reap`，进程片段中的 `fork`、`mmap`、`waitpid` | 父进程拥有活 ID 块，`waitpid` 使用选项 0 | 已证 fork 调度步的私有快照与子进程初始 ID 可读性，以及新映射与活 ID 块不别名。等待重试和回收状态契约通过 | 把下方创建阶段的 PID 对应关系接入任意进程交错、完整回收循环及持续的 ID 寿命不变量 |
| 二.2(1)、(3) 互斥、共享容量及分类额度 | `initial_accounts`、`resource_invariant`、`mutual_exclusion`、`capacity_safety`、`production_sync_simulates`、`trace_mutex_acquire`、`trace_mutex_release` | 全部正式 `buffer.c`，`ipc.c` 的七个批次及重试函数，进程片段中的仅日志互斥 | 缓冲区访问权限，抽象局部阶段及已提交批次与协议匹配 | 抽象、局部契约、批次步模拟和仅日志互斥模拟通过 | 调用者建立每个批次的所有权及阶段前提，证明信号量初始化失败和跨进程故障路径 |
| 二.2(1)、(3) 进程的互斥权限与缓冲区契约组合 | `mutex_acquire_simulates`、`mutex_release_simulates`、`mutex_failed_semop_stutters`、`begin_get_resources_use_verified_buffer` | 已链接 Clight 的 `semop` 提交步，实际生成的 `buffer_get` 函数体契约 | 当前锁计数与 `SEM_UNDO` 账本一致，释放者持锁，GET 资源池与同步内存和调用者帧兼容 | 互斥状态交接、GET 成功后资源重合、缓冲区契约帧规则通过 | 把已初始化的资源池传给各工作进程，证明调用点和跨步不变量，闭合 `semop` 返回到出队的调度执行与异常释放 |
| 二.2(1) fork 私有视图与共享映射可见性 | `fork_projects_private_copies`、`release_projects_to_common_backing`、`committed_semop_projects`、`failed_semop_projects_errno`、`exit_projects` | 已链接 Clight 的 `fork`、release store、`semop` 和进程退出片段 | 调用前的投影，满足闭合条件的私有块分类，`errno` 与其他进程分离 | 子进程私有块获得不同地址，运行进程的共享块投影到同一份后备内存。所列 IPC 和退出步保持投影 | 从生产执行推出块分类和权限，覆盖所有普通步与外部调用，连接到经过审计的并发机器与 Linux 执行 |
| 二.2(1) 所选进程的普通 Clight 步投影 | `ordinary_step_projects`、`ordinary_path_projects`、`ordinary_view_step_projects`、`linked_buffer_check_projects` | 普通 `ClightLocal` 步及生产 `buffer_check` 与 `size` | 已同步所选进程的共享视图。地址注入的块内偏移为零，同一进程内的块映射到不同目标块，全局符号和函数块保持原地址。控制环境与内存已满足注入关系 | 公用内存中的同一 Clight 规则保持控制状态和内存注入关系。生产缓冲区检查复用整个路径的投影定理 | 证明普通步对其他进程投影的保持，处理外部调用和扩展步，接入并发权限机器 |
| 二.2(1)、四.2 共享区初始化 | `main_mmap_call_enters_kernel`、`main_mmap_event_returns_from_buffer_initializer`、`main_mmap_failure_event_reaches_error` | 已链接的 `main.c` 匿名共享映射调用、回复和 `buffer.c:buffer_init` 入口至返回 | 模型按 AArch64 Linux ABI 返回页对齐地址或 `MAP_FAILED`。调用者持有 `Run` 及合法配置容量字段，父进程未睡眠 | 核对调用参数和返回位置。成功回复进入初始化函数并返回，容量和两个计数经共享字节导入与导出保持同步。失败回复到达 `perror("mmap")` 所在分支 | 从 `main` 入口建立调用前置条件。成功回复的后续组合见下行。证明映射失败的清理 |
| 二.2(1) 初始化共享区与信号量 | `main_initializes_zero_shared`、`main_mmap_event_initializes_trace`、`semget_event_configures_pool`、`main_mapping_to_children` | 从生产 `main.c` 的成功 `mmap` 回复到实际 `run_children` 调用点，含 `buffer.c:buffer_init` 和 `ipc.c:ipc_create` | 所选父进程未睡眠，拥有 `Run`、合法容量字段和调用者资源，起初无信号量集合。模型提供成功的映射回复，正常路径选取可用的非负信号量 ID 和成功的 `SETALL` 回复 | 共享区初始化后 `trace_count` 为零。`semget` 创建的 ID 用于 `SETALL` 并写入 `run.semid`。信号量计数与抽象初值相等，互斥锁空闲。`ipc_create` 释放两个栈块并交还调用者帧 | 将输入与文件准备接入该路径，证明初始化失败时的删除及 `errno` 恢复 |
| 二.1、四.2 生产 `run_children` 创建循环 | `run_children_initializes_spawn_loop`、`run_children_spawns_list`、`main_mapping_to_spawned_children` | 成功 `mmap` 回复经共享区和 IPC 初始化、实际 `fork` 循环及各子进程的 `worker_run` 调用点 | 调用者拥有配置人数、容量及其余资源。所选成功 PID 互异、可表示、尚未占用且数量等于 `actor_count`。调度按创建循环推进父进程，并让每个子进程停在 worker 调用点 | 整条成功路径进入同一定时文件调度器。父进程获得按角色索引排列的 PID 表，剩余槽位为零。子进程收到对应的 `Run`、`Config` 和索引。信号量初值与调用者帧仍成立 | 任意允许调度下的创建、可恢复 `fork` 失败及清理，以及从整个初始化路径导出后续运行不变量 |
| 二.1、四.2 子进程启动时的私有资源 | `selected_worker_owns_entry_fields`、`spawned_worker_enters_body_with_private_inputs` | 链接后的 `worker_run` 入口与进入函数体的调度片段 | 已建立该子进程的入口快照。私有俘获字段与共享映射分离，其他进程步骤保存映射范围，启动延迟在规定范围内 | 经过有限个其他进程步骤后，从调度内存刷新共享字节，并保留角色、启动延迟和任务 ID 资源 | 从配置有效性和映射新鲜性导出入口前提，接入生产与消费循环 |
| 二.1、四.2 父进程回收与 PID 表 | `run_children_spawns_to_first_waitpid`、`linked_reap_attempt`、`parent_reaps_and_clears_pid`、`parent_reaps_to_trace_with_kernel_history` | 链接后的创建循环、`reap`、PID 查找清零、状态字解码和 `trace_event(REAP, …)` 调用点 | 成功创建路径给出互异且可表示的 PID。回收片段要求正常退出状态字及父进程拥有状态单元、PID 表和调用者帧 | `EINTR` 按原参数等待。同一次成功回复决定被清零槽位、角色地址、日志 PID 和退出码。调度器保留其余已登记子进程。回收更新等待历史并保留 IPC 历史 | 证明任意交错下前提保持。完成 `REAP` 记录提交、生产者计数递减、分类关闭及余下回收轮次 |
| 二.2(1)、(3) 实际 `semop` 批次与重试 | `read_owned_semop_batch`、`linux_file_semop_realizes_contract`、`linked_apply_attempt_preserves_wait_history` | 已链接的 `ipc.c:apply` 及定时文件调度器中同一次 `semop` 回复 | 批次数组可读且操作数可表示。调用者持有私有 `errno` 和同步后的调用帧。所选进程的定时文件步提供回复 | 从 CompCert 内存读出契约描述的同一批次。按原子更新结果解释 C 返回值和 `errno`。仅 `EINTR` 到达同一 ID、地址和长度的再次请求。其他结果返回并保留等待历史 | 从具体 IPC 包装函数建立批次与资源交接。证明重试、阻塞和同伴进程交错下的不变量与进展 |
| 四.4–5 日志锁与 `trace_locked` 入口 | `scheduled_trace_event_reaches_lock_request`、`scheduled_mutex_attempt`、`scheduled_trace_lock_commits`、`linked_trace_lock_routes` | 链接后的 `trace.c:trace_event`、`ipc.c:ipc_lock/ipc_unlock/apply` 及带时文件调度 | 调用者拥有 `Run.semid`、私有 `errno` 和调用者帧。成功获取的片段从空闲日志锁与无撤销余额的调用进程开始 | 实际 `sembuf` 传给 `semop`。`EINTR` 保留批次及私有栈块。终结回复释放该块。成功加锁接到 `trace_locked` 并建立持锁关系。拒绝回复的 C 分支直接返回 | 从整个调度不变量推出调用前提。将日志事务和解锁结果接到工作进程及父进程。完成错误分支的调度连接 |
| 四.4–5 日志计数读取与发布 | `scheduled_trace_locked_success`、`scheduled_trace_publication_reaches_unlock`、`scheduled_trace_unlock_commits` | 链接后的 `trace.c:trace_locked`、正常 `trace_event` 解锁及其 Linux 调度路径 | 调用者提供同步映射、日志计数和当前槽位的权限、输入字段与容量界。解锁提交定理接受一个实际的 `semop` 回复 | 守卫使用实际 acquire 回复。从空槽位建立完整记录，release 后读者可见相同字节与递增的计数。实际解锁提交恢复空闲互斥量并更新统一历史 | 证明任意交错下前提保持、记录对应抽象事件，接入后续工作与回收轮次 |
| 二.2(2)、四.2 同类 FIFO、生产者输入顺序和每个任务恰好完成 | `histories`、`producer_submits_in_order`、`lane_type_isolation`、`task_conservation`、`histories_have_no_duplicate_ids`、`terminal_completed`、`get_lane_projection` | 抽象任务、`buffer.c`、`worker.c` | 入队容量及槽位不变量；输入计划类型正确且 ID 唯一 | 抽象及数组 FIFO 投影通过 | 调用处建立 VST 前提，把实际槽位指针关联到输入任务并证明其寿命 |
| 二.2(5) 分类关闭及退出许可 | `body_close_type`、`close_success_publishes`、`production_sync_simulates` | `main.c:close_type`、`ipc.c:ipc_lock/ipc_publish` 及 Clight 批次步骤 | 可读的配置人数，可写的共享关闭标志，IPC 调用契约 | 加锁失败保持两个标志。成功获取锁后先写本类标志，再按本类消费者人数发布。发布失败保留已写的标志 | 回收循环只能在本类生产者全部退出后调用。需证明调用处的锁、共享权限、具体提交步及异常清理与抽象状态一致 |
| 二.2(4)、二.3、四.2 GET 后释放，再处理。启动一次，按规定插入工作延迟 | `producer_history`、`consumer_history`、`body_delay_ms`、`body_worker_run`、`getpid_contract_matches_core`、`sleep_budget_matches_delay_contract`、`expired_waiter_can_return` | `worker.c:delay_ms/worker_run`、进程片段中的 `nanosleep/getpid` | 正常调用使用归一化的 `timespec`；时钟单调；EINTR 余量遵守持续时间契约 | 局部转换、重试、启动耗时下界和按角色分派通过。等待时不执行普通程序步，期限到了可返回 | 证明两个工作循环的延迟调用位置、生产执行的睡眠投影，以及时钟推进与调度公平性排除无限等待和重试 |
| 四.2 加工 `2*value+1` | `configured_task_results`、`consume_calculation` | `worker.c:consume` 的字段读取与计算语句 | 本地 `Task.value` 对应抽象任务且在 `[-1000,1000]` 内 | 数学范围、C 读取和计算通过 | 将生产缓冲区出队、复制及实际 DONE 调用连接到该局部结论 |
| 二.2(4)–(5) 无死锁、关闭、零任务与正常结束 | `closure_invariant`、`reachable_progress`、`step_bound`、`terminal_reachable`、`valid_input_abstract_completes` | 抽象模型、`main.c`、`worker.c`、`ipc.c` | 正常系统调用，抽象弱公平，每类至少一个消费者 | 参数化抽象通过 | 实际 IPC 阻塞和唤醒、`waitpid`、调度到公平条件的推导，排除无限内部步 |
| 四.4–5 CSV 九列、序号、身份、结果、实操后快照与 REAP | `correct_csv`、`csv_nine_fields`、`course_trace_capacity`、`protocol_commit_trace_refines`、`terminal_commit_trace_correct`、`body_trace_locked`、`body_trace_event`、`body_exit_status` | 抽象 PUT/GET/DONE，`trace.c:trace_locked/trace_event`，`main.c:exit_status` | 运行里程碑、Linux 终止状态字，调用者提供日志槽位和计数的独占权限 | 抽象事件投影、记录逐字段写入与计数发布、溢出拒绝、REAP 解码通过 | 证明所有调用满足权限和容量前提，连接请求与回收以及定时观测 |
| 四.4–5 CSV 字节输出 | `body_write_all`、`decode_at_writev_call`、`writev_call_realizes_contract`、`production_writev_reads_pending_vectors`、`write_positive_strictly_advances` | `trace.c:write_all` 和带时钟的 Clight 调度片段 | 可写的向量数组、可读的非空载荷、已打开的独占常规文件描述符位于文件末尾，Linux `writev` 部分传输语义 | 函数体的整段与半段推进、`EINTR`、零字节和错误分支，以及实际调用的参数解码、`errno`、文件字节与 VST 文件令牌更新已证 | `format_row/trace_write` 的契约、调用权限、完整调度器的外部规格实例、描述符生命周期及写入活性 |
| 二.2(5)、四.1 非零错误码、父进程资源清理 | `invalid_input_outcome`、`recoverable_failure_outcome` | 全部 C 翻译单元 | 区分非法输入与资源不足。可恢复清理结论以清理操作成功为前提 | 规格及故障注入 | 全部错误分支的安全性，外部接口契约，失败精化 |
| 三、四.1、五、八至九 构建、调用、Linux 环境与提交 | 根目录 `make`、`./shared_buffer input.txt output.csv`，`Gxx_code.zip` 内层根即 Makefile，报告 `Gxx_report.docx` | Makefile 和正式生产源码 | 课程环境为 WSL2/原生 Ubuntu 26.04 | Ubuntu 26.04 ARM64 OrbStack 实测，课程正式环境待验收 | WSL2/教师测试及最终提交内容核对。教师未提供统一运行时限。基础能力探针的 20 秒时限只适用于探针 |

## 源码证明与可信边界

- **缓冲区：** `size`、`check`、`buffer_init`、`task_copy`、`buffer_put`、`buffer_get` 的 VST 契约覆盖正式构建的全部函数。入队精确追加；出队在本类为空时不修改输出参数，否则取首个同类项并保留所有剩余任务的字段和顺序。`buffer_translation_unit` 对生成 AST 中的全部内部函数建立同一个 `semax_func` 函数环境。结论在缓冲区所有权及表示不变量成立时给出局部安全和部分正确性。Clight 正常终止、外部断言接口与跨进程调用仍待组合。`DUALFLOW_BUFFER_CHECKS` 只经回归测试。[缓冲区翻译单元](../verification/vst/BufferUnit.v)
- **解析。** `record_size` 对三种合法关键字返回规定的记录宽度，其他情况返回零。已核对字面量与 Clight 全局初始化。`body_number` 对无空白 C 字符串证明数值解析的充要条件。成功时，完整十进制词元的值在指定范围内，且该值写入输出参数。拒绝时保留该参数原值。契约约束 `strtol` 的十进制前缀、结束指针及长整型溢出，并允许无数字时 `errno` 不变或取 `EINVAL`。已证明这个返回值关系对所有有限词元都有解。`linked_number_call` 从生产函数入口进入实际 `strtol` 调用，并对每种建模回复证明从守卫执行到返回的路径。复用 Floyd 的标量权限和读取器的栈回收定理，保持任意调用者帧和精确的堆表。DELAY 已复用实际字段读取和调用桥接。CONFIG、TASK 的字段加载和整文件解析仍待组合。[数值函数体](../verification/vst/ConfigNumber.v) · [调度组合](../verification/vst/ConfigNumberCall.v) · [Linux `strtol(3)`](https://man7.org/linux/man-pages/man3/strtol.3.html)
- **CONFIG 和分派。** `body_parse_config` 覆盖容量与组人数检查以及初始化角色表的两层循环。`parse_config_reply_refines` 将返回值连接到 CONFIG 语法，并在成功时建立延迟设置所需的角色表不变量。`body_parse_record` 核对三个记录处理调用、返回指针和诊断字面量。`complete_record_parser_composition` 把三个分支、`record_size` 和内部数字及 ID 解析放入一个函数环境。`fields_prefix_and_tail` 从六槽数组分出供对应分支使用的前缀。整文件解析仍需建立这些调用前提。[CONFIG 精化](../verification/vst/ConfigInitRefinement.v) · [分派和函数组合](../verification/vst/ConfigDispatch.v)
- **分词和行扫描。** `delimiters_match_clight` 核对生产空白字节。`lex_normal_lines` 在正常的换行和 EOF 读取约定下证明逐行分词等于整文件分词。两个实际 `strtok_r` 调用的 VST 证明分别核对首次传入行首和后续传入 NULL。`strtok_call_realizes_contract` 将外部转换的字节写入和 `context` 指针更新连接到 VST 字符串权限，`token_call_lex` 则把返回词元连接到规格。`memchr_call_exact` 从实际字节确定扫描结果，`config_read_nul_exit` 检查存在 NUL 时赋值错误行号及诊断指针并跳出读取循环。行缓冲区既可拆出精确的扫描区间，也可在排除 NUL 后提供分词所需的 C 字符串权限。`config_read_line_words` 从读行窗口接入首次分词和实际循环。循环保持已消费词元与剩余词元的拼接关系，并在行末归还整块行缓冲区。提前退出保留待清理的所有权。该 VST 局部证明给出安全性和部分正确性。[分词精化](../verification/vst/ConfigLex.v) · [分词内存模型](../verification/vst/ConfigTokenMemory.v) · [内层循环](../verification/vst/ConfigReadTokenLoop.v) · [NUL 扫描与分支](../verification/vst/ConfigScan.v) · [glibc `strtok_r`](https://codebrowser.dev/glibc/glibc/string/strtok_r.c.html) · [Linux `getline(3)`](https://man7.org/linux/man-pages/man3/getline.3.html)
- **读行和退出。** `normal_file_reads_lex` 将正常读行关联到独立输入语法。`getline_call_realizes_contract` 在同一个 CompCert 返回状态上交回行指针、容量、流状态、`errno` 和调用者堆帧。负返回也可能留下已分配或已经写过的缓冲区，相关权限仍足以清理。`normal_getline_reply_enabled` 从有效流状态和内存权限构造可表示的正常回复。`linked_checked_getline` 核对链接后循环入口的实际语句，`config_read_scheduled_checked_getline` 执行读行、赋值、长度守卫和短路流检查，到达扫描前或 EOF 处理分支。后续需要证明 Linux/glibc 到该片段的投影并建立整文件执行的连接。[回复与堆权限](../verification/vst/ConfigGetlineCall.v) · [正常回复启用性](../verification/vst/ConfigGetlineProgress.v) · [调度组合](../verification/vst/ConfigReadCheckedStep.v)
- **记录字段与清理。** `config_read_opens_record` 核对关键字分派、记录起始行和未知关键字跳出分支。`config_read_saves_word_and_advances` 证明 `strdup` 成功时写入当前槽并推进计数，失败时保留原计数和已拥有的字段。`config_read_commit_refines` 将记录调用的成功结果连接到扩展后的输入前缀。语法拒绝排除所有合法续接，TASK 的 ID 分配失败可以发生在合法记录上。`config_read_releases_accepted_record` 证明成功后清理暂存字段及计数，拒绝或故障时把活字段保留给公共清理。`reader_free_realizes_contract` 将临时字段及行缓冲区的释放连接到 CompCert 内存转换和 VST 堆状态。内层循环在 Floyd 中保持同一个前缀、待处理字段与堆表不变量。外层循环的调度组合仍待完成。[记录前缀](../verification/vst/ConfigReadPrefix.v) · [字段不变量](../verification/vst/ConfigReadInvariant.v) · [记录起点](../verification/vst/ConfigReadOpen.v) · [字段保存](../verification/vst/ConfigReadSave.v) · [记录清理](../verification/vst/ConfigReadClose.v) · [释放契约](../verification/vst/ConfigReadFree.v)
- **DELAY 记录。** `body_parse_delay` 检查两个延迟字段及角色名查找的所有分支。`parse_delay_reply_refines` 将返回值连接到 `Input.DelayRecord`，证明一次成功设置覆盖该角色的旧值并保留其他角色的延迟。`record_parser_composition` 在同一个 VST 函数环境中组合 `number`、`parse_delay`、`normalize_task_id`、`parse_task` 和 `record_size`。链接后的数值部分复用 `ScalarArray.load_owned_array_cell` 和 `linked_number_executes`。数值无效时实际返回 `false` 并释放 `_start` 与 `_work`。角色查找、成功更新和整文件调用者仍待组合。[DELAY 函数体](../verification/vst/ConfigDelay.v) · [数值分支](../verification/vst/ConfigDelayNumbers.v) · [记录精化及函数组合](../verification/vst/ConfigDelayRefinement.v)
- **TASK 记录。** `body_parse_task` 检查生产源码中的任务上限、类型、生产者编号、任务值、ID、逐项查重及所有返回路径。成功时先拥有新 ID 的完整字符串，再初始化一个未使用的任务槽并递增计数。拒绝或分配失败保留已有任务和输入词元。`parse_task_reply_refines` 将记录处理结果连接到 `Input.data_records` 及文件级的任务数和 ID 唯一性约束。`task_parser_composition` 在同一个 VST 函数环境中组合 `parse_task` 及其两个内部解析函数。`task_texts_can_be_freed` 将任务字符串权限转换成清理函数所需的块权限。[TASK 函数体](../verification/vst/ConfigTask.v) · [记录精化及函数组合](../verification/vst/ConfigTaskRefinement.v) · [Linux `strdup(3)`](https://man7.org/linux/man-pages/man3/strdup.3.html)
- **字符串分配。** `owned_cstring_load` 从 VST 字符串权限导出 CompCert 对实际字节和终止符的读取，`dry_cstring_unique` 证明读取结果唯一。`strdup_success_preserves_frame` 从 `Mem.alloc` 和写入的字节构造新块的完整 `cstring` 权限，保留原字符串和调用者的其余权限。`strdup_call_realizes_contract` 将成功路径的分配追加到 VST 外部堆表，在 `ENOMEM` 路径只更新 `errno`，并保持表内块号互不相同。还需把这些外部转换接入实际进程步。[字节权限](../verification/vst/ConfigAllocation.v) · [堆表契约](../verification/vst/ConfigHeapCalls.v)
- **解析器调用边界。** `linked_read_input_starts_reader` 证明成功的 `fstat` 守卫进入跨单元调用，Clight 分配四个局部栈块，初始化语句写入空行指针和零容量。`linked_read_input_clean_eof_to_close` 复用 EOF 守卫、文法前缀和公共清理，连接到实际 `fclose` 调用点。调用者的配置所有权及堆表贯穿这些片段。`ordinary_input_step_forced` 约束所选进程的普通步，后续还须约束非普通回复和进程间调度。[调用](../verification/vst/MainReadParser.v) · [入口](../verification/vst/ConfigReadEntryStep.v) · [外层循环与 EOF](../verification/vst/ConfigReadFlow.v) · [普通步](../verification/vst/ClightStepDeterminism.v)

- **IPC：** `apply` 和 `ipc_lock/unlock/begin_put/publish/begin_get/finish_get` 的 VST 契约约束批次参数和返回。调用历史恰为若干次以同一批次遇到 `EINTR`，随后是最终调用；没有证明重试必定结束。`body_ipc_remove` 检查 `IPC_RMID` 的生产调用参数及返回。进程语义片段在调用成功时移除对应的集合和撤销账目，在该片段的失败返回时保持集合不变。`ipc_create` 的正常路径已从父进程调用接到 `semget`、六个数组赋值、union 字段写入和 `SETALL`，随后释放局部栈并返回原 ID。成功安装抽象初态的 `permits`。失败后的集合删除和 `errno` 恢复，以及删除时的阻塞唤醒仍待组合。[SETALL](../verification/vst/IpcCreateInit.v) · [`IpcRemove.v`](../verification/vst/IpcRemove.v) · [Linux `semctl(2)`](https://man7.org/linux/man-pages/man2/semctl.2.html)
- **延迟：** `delay_ms` 的 VST 契约证明毫秒到秒与纳秒的转换、仅在 `EINTR` 后按返回余量重试、其他错误返回非零。若外部调用满足单调时钟与余量契约，成功返回的累计时间至少为要求的毫秒数。这不是对 Linux 的计时实现或生产消费循环中延迟位置的证明。[Linux `nanosleep(2)`](https://man7.org/linux/man-pages/man2/nanosleep.2.html)

- **计算。** `consume_calculation` 在生成的消费者 Clight 中定位读取 `Task.value` 与计算 `2*value+1` 的连续语句。它证明当本地字段表示规定范围内的抽象值时，读取和计算安全，结果等于 `Input.process_task`。[计算语句](../verification/vst/WorkerResult.v)
- **回收。** `body_reap` 证明 `EINTR` 后按原 PID 和选项重试。最终调用返回匹配的子进程状态，或以 `ECHILD` 失败并保留状态输出参数。`body_exit_status` 证明 `exit_status` 对正常退出取状态低字节，对信号终止返回负的信号编号。`fragment_reaped_status_is_real` 在现有 Clight 进程片段中证明回收移除的是对应僵尸，输出状态可解码为该进程的正常退出码。`linked_reap_attempt` 将同一次调度的 `waitpid` 事件接到链接后的 `reap` 续点。`parent_reaps_and_clears_pid` 在成功回复后推进实际查找循环，清零该子进程的表项，保留状态单元、调用者帧和同步后的共享视图。`parent_reaps_to_trace_with_kernel_history` 进一步到达实际 `REAP` 调用，验证角色地址、PID、空任务参数及已解码退出状态。`KernelOracle.switch_history` 复用 `replace_oracle_preserves_frame`。局部调用只处理相应历史，返回时恢复另一类历史和调用者帧。信号递送、剩余回收循环和 CSV 观察仍待证明。[回收到日志调用](../verification/vst/KernelReapComposition.v) · [回收函数体](../verification/vst/MainWait.v) · [进程片段状态](../verification/vst/WaitStatus.v) · [等待续点](../verification/vst/MainReapReturn.v) · [PID 表与回收组合](../verification/vst/MainReapIteration.v) · [Linux `waitpid(2)`](https://man7.org/linux/man-pages/man2/waitpid.2.html)

- `linked_apply_attempt` 复用 `read_owned_semop_batch`、`errno_store_frame_and_ghost` 和 `readonly_c_path_schedules`，把同一次建模回复接到链接后 `apply` 的续点。拒绝错误码须为 C `int` 可表示的正整数。`wrapped_eintr_cannot_be_a_rejection` 检查 `4 + Int.modulus` 无法转换成一次伪 `EINTR` 重试。[IPC 内存适配](../verification/vst/SemopOracle.v) · [链接与重试](../verification/vst/IpcApply.v) · [等待和 IPC 历史](../verification/vst/KernelCallComposition.v)
- `scheduled_mutex_reaches_semop` 复用 VST 的栈分配和字段写入，构造实际 `ipc_lock` 或 `ipc_unlock` 的单项批次。`scheduled_mutex_attempt` 使用同一次 `semop` 回复，重试时保留同一批次和栈块，返回时复用 `free_owned_stack` 交还调用者帧。`scheduled_trace_lock_commits` 用这条路径到达 `trace_locked` 的实际入口，持锁关系来自同一次内核提交。[IPC 包装函数](../verification/vst/IpcMutexComposition.v) · [日志获取锁](../verification/vst/TraceLockComposition.v)
- `scheduled_trace_locked_success` 组合实际 acquire、容量检查、八项字段写入和 release。`scheduled_trace_publication_reaches_unlock` 随后到达实际解锁 `semop` 请求，保持持锁关系与记录可见性。`scheduled_trace_unlock_commits` 消费提交回复，归零调用者的互斥量撤销调整并更新统一历史。[完整记录写入](../verification/vst/TraceRecordWrite.v) · [发布至解锁请求](../verification/vst/TraceLockedSuccess.v) · [解锁回复](../verification/vst/TraceUnlock.v)

- **记录。** `body_trace_locked` 证明有空间时只写计数所指的槽位。记录保留实参给出的进程身份、PID、事件、值和任务 ID 指针，并复制缓冲区的分类计数。最后一次 release store 将计数增加一。容量不足时不访问数组，返回 `-1` 并设置 `EOVERFLOW`。该局部契约使用原子读写及 `errno` 的接口契约。在提供相同内存权限时，`body_trace_event` 根据已验证的 IPC 函数契约证明先加锁再记录。记录后调用解锁并返回其结果。容量不足时仍尝试解锁，并在返回前恢复 `EOVERFLOW`。ID 指针的继承与寿命以及各调用之间的独占权仍需从进程不变量导出。[记录函数体](../verification/vst/TraceRecordProof.v) · [加锁记录函数体](../verification/vst/TraceEvent.v)

[`ProgramLink.v`](../verification/vst/ProgramLink.v) 为生成的 Clight 私有符号分配翻译单元命名空间，用 CompCert 的符号和复合类型链接器检查六个单元，另核对直接调用的签名及应用函数仍是内部定义。尚未证明这一步的重命名与 GCC 分离编译在操作语义上等价。记录数采用固定宽度 GCC 原子原语；Clight 保留其调用及内存顺序参数，AArch64 实测 GCC 生成 `ldar`/`stlr`，没有运行时 `libatomic` 调用。原子操作的硬件与进程间可见性不由这条汇编检查证明。[GCC 原子操作文档](https://gcc.gnu.org/onlinedocs/gcc-15.2.0/gcc/_005f_005fatomic-Builtins.html)

[`ProcessCore.v`](../verification/vst/ProcessCore.v) 在**链接后实际 Clight** 上调度进程。它区分私有内存与共享字节，在片段内定义 `fork`、正常退出、回收、原子读写及 IPC 操作，并证明匹配批次的一步能模拟协议的资源更新。`production_sync_simulates` 仍要求调用者证明抽象局部阶段及批次标签的对应。调度中的 fork 复制私有内存快照，子进程从该快照读到同一份任务 ID。后续 mmap 的新块避开已存活的 ID 块。持续的任务 ID 寿命、文件描述符生命周期、移除时的挂起调用、`kill`、异步退出、全量清理和真实 Linux 执行向模型的投影均待证明。[私有快照与映射证明](../verification/vst/ProcessFork.v) · [Linux `fork(2)`](https://man7.org/linux/man-pages/man2/fork.2.html) · [Linux `semop(2)`](https://man7.org/linux/man-pages/man2/semop.2.html)

[`ProcessSequential.v`](../verification/vst/ProcessSequential.v) 把普通步闭包接到 `ProcessCore.schedule`，并已用于链接后的 `number` 调用。VST 2.15 整程序顺序可靠性接口需要闭合的函数及外部契约，还含有当前公理清单之外的依赖。覆盖矩阵中的 VST 函数体证明和已接入调度的范围分别按各自的定理报告。完整依赖和接口前提见[可靠性定理审查](../verification/docs/reuse.md#可靠性定理与具体进程调度)。

[`TraceMutex.v`](../verification/vst/TraceMutex.v) 证明仅日志的锁持有期间可以保持同一抽象许可状态，协议的拿锁批次无法通过，日志对应的抽象步骤在局部阶段匹配时可执行。模型中持锁进程退出只撤销其互斥调整。区分仅日志批次和关闭批次的依据仍需来自实际调用控制流。[`ProcessPublication.v`](../verification/vst/ProcessPublication.v) 在进程片段中证明，执行针对共享区域的 release store 后，下一次导入该区域的进程读取同一位置可见写入的字。还需把这一结论用于所有日志调用，并证明记录的完整前缀不变量。

成功 `begin_get` 的组合证明使用 `ProcessCore.schedule` 的真实成功回复，保留调用者帧，并使用现有 `body_buffer_get` 的 VST 契约。该结果的共享资源池与调用者资源分解是显式前提。从 Linux 多进程执行到 VST 并发机器的通用模拟仍待建立。固定工具链的并发可靠性源码和依赖检查见[并发复用调查](../verification/docs/reuse.md#并发证明复用与-process-to-thread-兼容性)。

`linux_local_schedule_forced` 复用普通步确定性，证明新增的 `MAP_FAILED` 比较规则与原有表达式求值互斥。启用的局部步及其共享区写回唯一确定所选进程的下一次调度结果。`linux_file_c_steps` 在同一个定时和文件调度关系中容纳该规则及原有 C 步。`main_mmap_event_enters_buffer_initializer_synced` 将同一份共享字节和调用者权限传到 `buffer_init` 的函数体。`main_mmap_event_returns_from_buffer_initializer` 沿同一调度关系走完三个标量写入及随后的 `check` 和 `size` 调用，到达 `main` 的调用续延。返回时共享块和映射长度保持，缓冲区计数均为零，文件状态、时钟和等待队列保持。[调度组合](../verification/vst/ProcessLinuxFile.v) · [共享字节同步](../verification/vst/SharedStoreView.v) · [初始化返回](../verification/vst/MainBufferReturn.v)

`main_mapping_to_children` 在同一个定时和文件调度关系中接上 `trace_count` 清零、`semget` 和成功 `SETALL`。证明复用 VST 的栈分配、数组与字段写入引理，再用 `free_owned_stack` 释放实际 `ipc_create` 的两个栈块。调用 `run_children` 时保持同一共享快照及初始化权限，且 `run.semid` 保存 `semget` 返回的 ID。该定理构造给定资源条件下的成功路径。[初始化组合](../verification/vst/MainInitialization.v) · [栈释放](../verification/vst/IpcCreateReturn.v)

`main_mapping_to_spawned_children` 在此路径上继续执行实际创建循环，给出与成功 `fork` 回复列表一致的调度事件、父进程 PID 表和子进程的角色索引。初始化表和按索引存入 PID 都复用同一个数组存储证明。父进程到达回收循环的续点，子进程到达已链接的 `worker_run` 调用点。`fork` 返回 `-1` 后到达错误分支的控制证明独立于成功路径。`spawned_worker_enters_body_with_private_inputs` 在有限个其他进程步骤后保留子进程的启动字段和任务 ID，并刷新共享内存视图。角色循环之间的任意交错、异常退出与清理仍待闭合。[调度组合](../verification/vst/MainSpawnInitialization.v) · [循环归纳](../verification/vst/MainSpawnLoop.v) · [返回值分支](../verification/vst/MainForkReturn.v) · [子进程资源交接](../verification/vst/WorkerSpawnResources.v)

[`ProcessSleep.v`](../verification/vst/ProcessSleep.v) 在该调度器上增加单调时钟和等待队列。它从实际 `nanosleep` 的 Clight 调用读取同一地址上的请求与剩余时间结构，区分超时、信号中断和错误返回。已证睡眠步骤满足 `delay_ms` 的时间预算契约，等待条目在其他进程运行时保持有效。达到期限且共享视图可导入时，返回步骤可执行。正常执行下的期限可达性、系统调用调度公平性和时间观测精化仍待证明。

`body_worker_run` 核对配置表中的角色地址、单次启动延迟、延迟失败的立即返回、`getpid` 及分派调用。继续执行的分支只有在满足起始延迟下界后才能调用相应的工作循环，且将所选循环的返回值传回调用者。`startup_delay_in_worker_environment` 将已证 `delay_ms` 放入同一 VST 函数环境。生产与消费循环的资源契约仍需各自的函数体及调度证明。[`WorkerEntry.v`](../verification/vst/WorkerEntry.v)

[`TraceWriteAll.v`](../verification/vst/TraceWriteAll.v) 验证生产 `write_all` 的两个循环。外循环维护已写前缀与剩余载荷，内循环跳过整段并在下一段中调整指针和长度。成功时文件字节等于原前缀加上全部载荷。`EINTR` 后保留原向量视图，零返回转换为 `EIO`，其他错误保留已写前缀并返回 `-1`。该契约以 `writev` 每次返回的实际传输量描述文件效果，适用于不同的载荷长度。

[`ProcessWritev.v`](../verification/vst/ProcessWritev.v) 核对生成及链接后程序的 `iovec` 布局，从 Clight 内存解码表和载荷，在 `ProcessSleep` 的定时调度器上追加实际传输的字节。该片段针对已打开的常规文件，文件偏移位于文件末尾且无外部写者。[`WriteVectors.v`](../verification/rocq/WriteVectors.v) 证明文件片段一步保持字节前缀，正传输严格减少剩余字节数。该片段的 Clight 内存解码与 VST 当前向量视图逐字节一致。`writev_call_realizes_contract` 证明同一次调用的文件字节更新同步到 VST `has_ext`，并保留调用者帧。完整调度器的外部规格实例、CSV 格式化、描述符生命周期和有限中断重试仍待证明。[`WritevOracle.v`](../verification/vst/WritevOracle.v) · [Linux `writev(2)`](https://man7.org/linux/man-pages/man2/writev.2.html) · [Linux `write(2)`](https://man7.org/linux/man-pages/man2/write.2.html)

`body_config_destroy` 检查 `config.c` 中的原始循环。循环不变量保留配置数组，并把仍拥有的 ID 限定为从循环下标开始的后缀。每次 `free` 取到的是该项中实际存储的指针，拥有的字节数来自分配记录。`free_call_preserves_frame` 从 VST 完整权限推导 Clight 内存可释放该分配，并保持分离逻辑帧。`free_call_realizes_contract` 在堆表与 VST 外部状态一致时更新堆表。`free_head_effect` 证明块号互异时每个匹配的 `free` 步释放同一分配。各进程中的 ID 分配与引用寿命仍待证明。[配置清理](../verification/vst/ConfigOwned.v) · [内存释放](../verification/vst/ConfigHeap.v) · [堆表更新](../verification/vst/HeapOracle.v) · [Linux `free(3)`](https://man7.org/linux/man-pages/man3/malloc.3.html)

抽象检查的 Coq 公理集为空。源码检查以 `coqchk -o` 重新检查对象，并逐项用 `Print Assumptions` 对照[逻辑依赖允许清单](../verification/vst/axioms.txt)。VST 函数体定理依赖所列库逻辑及外部接口契约；应用层函数没有引入为公理。批次步定理对普通 C 步参数化，不依赖 CompCert 的通用外部调用或汇编语义参数；实际 Clight 实例禁止在普通步中调用外部函数或执行 builtin。正式二进制的对应性还依赖 GCC/Clight 对 AArch64 Linux ABI、结构体布局、使用到的 libc 声明及原语语义的一致性。预处理对比仅就应用源码检查，规范化了断言诊断中 `__PRETTY_FUNCTION__` 与 `__func__` 的差别；未用的 128 位信号帧定义在生成 `main.c` 的 Clight 时被排除。

**整程序剩余义务。** [故障归约](../verification/vst/ProductionSpawnOutcome.v)仍需处理部分创建子进程和全部创建后的两条故障路径，才能证明允许的故障执行全程安全、返回时报告失败，并在可清理时最终回收资源。见[阶段记录](../verification/docs/STAGE2.md#开放义务)。

[证明复用调查](../verification/docs/reuse.md)列出了剩余义务、现有定理和库接口。已证缓冲区的 VSU 封装和作用域化链接中的导入匹配见 [`BufferVSU.v`](../verification/vst/BufferVSU.v)。

## 实测结果

C 回归在 Ubuntu 26.04.1 ARM64（OrbStack）上使用 GCC 15.2.0、glibc 2.43。通过 `make test` 的 9 个边界和 15 个拒绝用例，`make stress` 的 1,000 轮（种子 `20261208`），`make fault-test` 的 5 个注入场景，`make sanitize` 的边界和 30 轮压力测试。`make model` 与 `make verify`（宿主上的 TLC 1.8.0）完成五组模型检查。BFS 找到了配额、非 FIFO、提前关闭和非原子分批申请变异的预期反例。

基准以证明相关源码修改前的 `c8ea342` 为基线。每组每个二进制实测 60 次，另有 3 次预热。六组中位耗时变化为 −9.1% 至 +9.7%，两组 32 子进程分别增加 5.3% 和 7.8%。另外以记录分派重构前的二进制为基线，本轮六组的中位耗时变化为 −8.6% 至 +2.6%。下表列出与 `c8ea342` 的比较，单位为毫秒。

| K | 子进程 | 基线中位 | 当前中位 | 基线 P95 | 当前 P95 |
| --- | --- | --- | --- | --- | --- |
| 2 | 4 | 4.920 | 4.732 | 8.790 | 10.146 |
| 8 | 4 | 4.483 | 4.919 | 6.631 | 7.257 |
| 32 | 4 | 5.088 | 4.625 | 9.232 | 7.200 |
| 8 | 16 | 5.208 | 5.351 | 9.264 | 8.883 |
| 2 | 32 | 6.388 | 6.724 | 10.007 | 10.647 |
| 32 | 32 | 6.488 | 6.991 | 10.799 | 11.199 |

[工具链和复现实验命令](../verification/docs/toolchain.md)
