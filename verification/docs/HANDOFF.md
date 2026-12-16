# SemFlow 证明交接

## 2026-12-16 第二阶段验收检查点

**本节记录当时的源码快照。** 整程序入口现名为 `make prove-full`，[同步协议验证](../README.md) 使用 `make prove`。当时的 Linux 正常全正确性、非法输入安全性、Buffer 合约与中断片段通过联合复核，702 个本地模块经过递归内核检查，68 条目标通过逐条公理检查。 `make prove-full` 仍保持失败关闭，完整故障安全未通过。详见[验收报告](STAGE2.md)、[源码校验表](stage2-source.sha256)和[定理清单](../../build/audit/stage2-20261216/theorem-status.tsv)。

- 以 `aa4d7f2a4c8743ab72758ead931c3a3e0c4aec8e` 加未暂存的 `src/buffer.c` 为准。源码 SHA-256 为 `c2c313d43192c67562c56f26e80530d9671286f0b0714b29c018b245d4598f56`，BufferClight 为 `1eb037db6f421a6dfc8aa0ccfc78bf27b060a5b8b5e1d0edb0040a9199f3b3f2`。工作树未提交。勿用仅含 HEAD 的检出替代。
- 两条 `_exit(1)` 标记分支在原 `check_spec` 下不可达。中断后 `buffer_ok` 可能失效。SEM_UNDO 只撤销相应信号量调整，不能恢复槽位。中断层使用真实 Linux 退出语义，结论限于已证明的执行片段。
- 在原容器 `/repo` 运行 `make prove-stage2 COMPCERT_ROOT=/opt/semflow/CompCert-3.15 VST_ROOT=/opt/semflow/VST-2.15`。独立目标、回归命令及限制见报告。原七项白名单保持不变。
- `spawn_failure_obligation ProductionMonitor.points false` 与 `true` 尚未开始。保留 `semflow_recoverable_failure_safety ProductionMonitor.linux` 的全部前提和结论。后续需要分别处理非空部分创建和完整创建两条运行，不得使用 `fault_free` 代替故障执行。

---

## 历史交接记录

**2026-12-16 · Worker 启动延迟资源保持 · `make prove-full` 尚未通过**

在现有工作树接续。单 Agent，自顶向下组合已有契约。先读 [最终规格](../vst/ProductionComposition.v)、[故障归约](../vst/ProductionSpawnOutcome.v) 和 [复用说明](reuse.md)。保留生产语义、工具链、公理白名单、可信计算基与全部验收要求。

## 2026-12-16 启动延迟证明

- 继续时已登记 [ProductionInterruptible](../vst/ProductionInterruptible.v) 的四条证明和 [ProductionWorkerReason.interruptible_worker_reason](../vst/ProductionWorkerReason.v#L64)。后者到达 `strerror` 请求，后续的 `stderr` 写入由 `ProductionWorkerPrint`、`ProductionWorkerReport` 和 `ProductionWorkerFailure` 处理。
- [ProductionStartupPreservation.startup_delay_resources](../vst/ProductionStartupPreservation.v#L113) 复用 `interruptible_snapshot_delay`。在闭区间 `[n,t]` 内，`report_span` 固定同一组 stderr 指针单元、流、格式串与原始内存，逐点保留 `running_at` 和三个 `saved_block`。即使在睡眠中观察或停在 SIGKILL 投送前，仍可用 `report_span_at`。实际返回时，`worker_snapshot_sync` 把 VST 快照对应到进程存档导入当前共享字节得到的内存，并保持本次刷新前后的 errno 读取结果。
- [ProductionStartupDispatch.launch_startup_resources](../vst/ProductionStartupDispatch.v#L77) 在 `failure_seen run` 下，从两个创建分支共用的 `fork_report`、`launch_history`、`launch_projection` 和 PID 下标取得出生点，对此后任意观察点给出 `reporting_cut`。到达角色调用或返回 -1 时，同一个刷新后的快照提供 `worker_fields` 和 `report_context`，失败时还给出 errno 值。提前截断只交付区间证据和截断处的运行与进展证据。此结论未跨越终止投送或成功 semop 提交。
- 新增两个模块、九条证明，登记顺序为 `822 []`。检查前后使用同一份 [公理白名单](../vst/axioms.txt)。启动链原有 21 个模块 63 条证明与扩展后 23 个模块 72 条证明均通过逐条审计，见 [定理依赖表](../../build/audit/worker-startup-resources-dependencies.tsv) 和 [Print Assumptions 输出](../../build/audit/worker-startup-resources-theorem-assumptions.log)。[六个翻译单元](../../build/audit/worker-startup-resources-source.log) 已按固定工具链复查应用层预处理内容，重新生成的 Clight 文件与复核目录的副本逐字节一致。

- 已在 `build/proof-dev/kernel-worker-preservation` 中独立运行两轮递归 `coqchk -silent -o`。[原启动链](../../build/audit/worker-startup-baseline-kernel.log) 和 [扩展后的启动链](../../build/audit/worker-startup-resources-kernel.log) 均通过 `prove.check_context`。后者的本地依赖闭包为 655 个模块，复核前后源码和 `.vo` 摘要一致，见 [检查记录](../../build/audit/worker-startup-resources-check.log)。本次未执行全量 `make prove-full`，两个 `spawn_failure_obligation` 仍待闭合。

## 工作树与保存位置（2026-12-15 恢复前快照）

- 工作目录 `/Users/ptroc/Documents/c_code/os_exp/semflow`。分支 `main`，HEAD 和本地 `origin/main` 均为 `597178590284c911041e52e9fd4dca86f59a2a0a`。
- `git status --porcelain=v1 -uall` 有 169 个未暂存修改和 270 个未跟踪文件，暂存区为空。修改包括本文件、`verification/scripts/prove.py` 和 167 个 VST 文件。未跟踪项含 252 个 `verification/vst/` 文件及 18 个其他文件（G12 副本、压缩包等）。未提交、未推送。仅检出 HEAD 会丢失当前证明进度。
- `src/`、`include/`、`verification/vst/axioms.txt` 与 HEAD 一致。未执行清理、重置或历史改写。
- 交接前本地快照 `build/semflow-handoff-20261215.tar.gz` 保存了工作树文件、旧版 HANDOFF、`build/proof-dev/`、`build/audit/` 及 `/tmp/semflow-*` 的脚本和草稿。已核对 439 个变化文件的归档条目。当前交接以本文件为准。快照受 Git 忽略，勿执行 `git clean` 或清空 `build/`。
- 快照 SHA-256 为 `f85f4b8a6f2f8a8fa6ee085e5577cab074d72c63e721fc9dafdae5d6673f9c59`。
- Orb/Docker 容器 `semflow-proof-lab` 挂载工作树到 `/repo`。Ubuntu 26.04.1 ARM64，GCC 15.2.0，glibc 2.43，Coq/coqchk 8.20.1，Flocq 4.2.1，CompCert 3.15，VST 2.15。沿用 [工具链说明](toolchain.md)。保留 `build/proof-dev/kernel-history/` 下的 `.vo`、Clight 和 `Probe*.v`。

## 2026-12-15 关键发现和检查

- 在原生产源码上复现了一个影响 `state_safe` 的交错。工作目录 `build/proof-dev/abort-probe`，容器内执行 `bash run.sh`。输入为容量 2、PA1 和 PB1 各一项、两个 CA、一个 CB。调度钩子依次放行两名生产者，父进程已发布 A 的关闭许可。给 CB1 的启动睡眠注入 errno 22，父进程回收后进入中止。CA1 已把 B 从下标 1 复制到 0，尚未递减 A 计数，收到父进程的 SIGKILL。SEM_UNDO 释放互斥量，CA2 在下一次 kill 之前运行。两个槽位都是 B，A 计数仍为 1。`src/buffer.c:90` 断言失败，见 `schedule.log` 和 `trace.csv`。使用真实 fork、semop、kill 和 waitpid，测试钩子控制调度和睡眠失败。生成的 `BufferClight.v` 也含此断言。此为原生复现，尚未证明完整 Clight 反例。不能假设异步终止保持 `Buffer.buffer_ok`。
- 后台递归内核复核 `ProductionBoot ProductionNormalSafety ProductionRejection ProductionSpawnOutcome` 成功，见 `build/audit/production-boot-kernel.log`。该快照的增量构建覆盖 796 个模块，早于 `ProductionForkReport` 与 `StartupWrites`。
- 已从加载器传递信道和全局块分离条件，保留流指针的 Nonempty 权限。`StartupWrites` 已覆盖初始化、SETALL、释放 IPC 栈、写入 semid、子表与计数。`ProductionReportImage` 的 `forward_report` 将诊断条件传至 `ProductionSpawn.first_spawn_checkpoint` 的 `fork_report`。上述 27 个模块 146 条定理的逐条白名单检查通过，见 `build/audit/production-startup-writes-assumptions.log`。新模块登记顺序为 `820 []`。[ProductionFailureCreate.actual_mapped_operands](../vst/ProductionFailureCreate.v) 已从真实映射入口给出报告证据。[ProductionLaunchBoot.launch_worker_boot](../vst/ProductionLaunchBoot.v) 复用 `history_worker_boot` 和 `launch_report`，对任意已创建 PID 和观察点给出启动截断结果，不再要求调用方提供出生时的内存假设。连同正常执行、非法输入、创建分支的 800 模块增量编译已过，`production-launch-boot-assumptions.log` 另通过 33 条，递归内核复核进行中。

## 三个生产顶层

| 规格 | 实际状态 |
| --- | --- |
| `semflow_total_correctness ProductionMonitor.linux` | [ProductionNormalSafety.linux_total_correctness](../vst/ProductionNormalSafety.v#L60) 已 `Qed`。有效输入、允许调度、无故障下，全程安全，最终 `main` 返回 0，`output_refines` 且资源清空。实际 worker 循环、调用提升、共享内存注入、回收、FIFO 回放、时间线、CSV 与释放已组合。 |
| `semflow_invalid_input_safety (ProductionDiagnostics.linux_integration points)` | [ProductionRejection.linux_integration_invalid_input_safety](../vst/ProductionRejection.v#L225) 已 `Qed`，对任意 `points` 成立。非法输入下全程安全，输出不变，无 IPC 获取，实际返回 1 并清理。 |
| `semflow_recoverable_failure_safety ProductionMonitor.linux` | **未闭合**。用 `ProductionMonitor.points` 实例化 `ProductionSpawnOutcome.failures_after_spawn_loop`，仍须分别证明 `spawn_failure_obligation points false` 和 `spawn_failure_obligation points true`。 |

`ProductionComposition.v` 第 36–45 行要求任意输入和同一允许执行发生 `failure_seen` 时全程 `safe_run`，每次返回均非零且输入不变。若 `cleanup_available run`，还须最终返回并清空资源。清理不可用时仍须全程安全。具体定义见 [ProductionExecution](../vst/ProductionExecution.v) 的 `fault_event`、`allowed_schedule`、`cleanup_available`、`kernel_waiting` 和 `state_safe`。

## fork 与 abort_children

- [ProductionEmptyClosed.failures_after_first_spawn](../vst/ProductionEmptyClosed.v) 已处理首次 fork 拒绝及此前的故障，包括读取、输出打开和检查、别名、截断、映射、semget、SETALL。首次拒绝的空表 `abort_children`、清理、表头写入和错误返回已接到 `failure_result`。复用 `empty_trace_safe`、`fair_cleanup_unmap`、`childless_destroy_safe`。
- [first_spawn_outcome](../vst/ProductionSpawnOutcome.v) 在首次创建成功后取得非空且不重复的 PID 表、`launch_history (worker_birth ...)`、`launch_projection` 和真实资源。中途拒绝给出 `partial_abort`，完整创建给出 `spawn_checkpoint`。
- `ProductionPartialDenied.partial_denied_reply` 处理共享刷新、errno 写入、PID 表和私有资源。`ProductionConcurrentReport.fair_concurrent_perror` 保留等待区间可执行性及账本。[ProductionPartialAbort.partial_denied_aborts](../vst/ProductionPartialAbort.v) 已把中途拒绝接到非空表 `abort_children` **入口**，保留 `partial_cells`、控制路径和账本。非空表内部循环及其终局仍待证明。

## Worker 可中断执行与准确断点

- [ProductionInterruptible.v](../vst/ProductionInterruptible.v#L74) 已完整编译到第 85 行 `interruptible_path` 的 `Qed`，无未解决的编译错误。`cut_bind`、`prefix_enabled`、`interruptible_step`、`interruptible_path` 已登记。`private_cut` 记录实际执行从 `n` 到某个 `t ≤ stop` 的私有步和逐点可执行性，结尾可达目标、观察截点或 SIGKILL 投送。无需无故障或未来终止假设。
- `ProductionWorkerCut.history_worker_startup` 从任意实际创建历史和 PID 下标给出出生时刻与 `startup_cut`。`ProductionWorkerInterval.worker_cut` 扩展至 `pid_enabled` 或 `kernel_waiting`，`worker_bind`、`worker_private`、`worker_selection` 用于组合。`worker_interval` 仍要求 `no_commit`，不可直接跨成功 semop 提交。
- **启动延迟契约已提取并复用。** [ProductionDelayStack](../vst/ProductionDelayStack.v) 的 `delay_entry_effect`、`delay_exit_effect` 负责栈分配与释放，`delay_return_effect` 复用成功实例。[ProductionDelayInit.timer_store_effect](../vst/ProductionDelayInit.v) 负责两次 timespec 写入。正常 deadline 路径和 `ProductionDelayCut.interruptible_delay_start`、`ProductionDelayLoopCut` 已使用这些契约。无需再提取。
- `ProductionSleepCut.interruptible_nanosleep` 和 `ProductionDelayLoopCut.interruptible_delay_ms` 覆盖零延迟、到期、任意余量的 EINTR 重试、errno 14/22、任意观察截点和 SIGKILL。`ProductionStartupCut.worker_startup_choice` 保留寄存器及 `worker_snapshot`，分出生产者调用、消费者调用或返回 -1。
- 最新增强 `ProductionDelayErrno.private_return_errno` 由释放后的读取权限回推原值。`interruptible_delay_failure` 和 `dispatch_result` 已保留失败时的 `Mem.loadv Mint32 ... ep = Some (Vint err)`。
- [ProductionWorkerReason.interruptible_worker_reason](../vst/ProductionWorkerReason.v) 已登记。从 `worker_cont` 的 -1 返回经 `___errno_location` 和实际读取进入 `strerror` 请求。
- [ProductionExitCut](../vst/ProductionExitCut.v) 的 `interruptible_exit` 对任意退出码组合共享刷新、实际调度和僵尸状态。`worker_cut_outcome` 可在观察之前消费 SIGKILL，保留无提交区间、睡眠取消、`exit_semantics` 及撤销项删除。还需把这些事实连接到回收和池不变量。
- [ProductionErrorText](../vst/ProductionErrorText.v) 的 `text_keeps_import` 和 `text_reply_frame` 保证任意实际只读文本回复维持共享导入，保留原有效块，交付新块和 C 字符串。

- [ProductionDiagnosticCut](../vst/ProductionDiagnosticCut.v) 排除其他外部调用，允许等待期间共享刷新和日志变化。已接通 [ProductionWorkerReport](../vst/ProductionWorkerReport.v) 与 [ProductionWorkerPrint](../vst/ProductionWorkerPrint.v) 的实际变参和全部写入回复。[ProductionWorkerFailure.failed_worker_exit](../vst/ProductionWorkerFailure.v) 从 -1、errno 及 `report_context` 到 `exited_at ... Int.one`，`successful_worker_exit` 对应返回 0。启动失败时可从 `dispatch_resources` 直接取出 `report_context`。

- [ProductionWorkerInterval](../vst/ProductionWorkerInterval.v) 已增强为 `no_commit /\ worker_actions /\ ...`，保留普通 C 步和睡眠帧证据。[ProductionWorkerStatic.worker_static_interval](../vst/ProductionWorkerStatic.v) 跟踪栈外私有块和有效性，处理诊断、睡眠、EINTR、对端调度和 SIGKILL。[ProductionSavedReport.saved_worker_context](../vst/ProductionSavedReport.v) 用这些证据、解析结果及 `actor_name_read` 交付失败报告参数。[ProductionBoot.history_worker_boot](../vst/ProductionBoot.v) 已接通实际出生到角色调用或失败退出，[ProductionForkReport.launch_report](../vst/ProductionForkReport.v) 从 [initial_report](../vst/ProductionLaunchBoot.v) 的首次 fork 证据和实际 `launch_projection` 导出任意出生点的 `saved_report`。

- [StartupWrites](../vst/StartupWrites.v) 追踪旧有效块的值和权限。已将映射、缓冲区初始化和 IPC 栈分配的写集传至 `MainInitialization.main_mapped_reaches_semget`，该模块增量编译通过。后续用 `sh /tmp/semflow-startup-dag.sh 模块名`，缓存为 `build/proof-dev/kernel-startup`，与正在复核的旧快照分开。

## 早期快照的检查证据与范围

- 最近一次增量重编 `ProductionNormalSafety ProductionSpawnOutcome ProductionRejection ProductionStartupCut` 成功，依赖闭包 785 个模块。随后单编 `ProductionDelayErrno`、`ProductionDelayLoopCut`、`ProductionStartupCut`、`ProductionWorkerReason` 成功。上述源码与缓存副本一致，`build/audit/increment-<模块>.log` 末行为 `Qed`。登记顺序最近一次为 `806 []`，未含 `ProductionWorkerReason`。
- 最近递归 `coqchk -silent -o` 通过的是正常与非法输入顶层的早期快照，见 [production-total-kernel.log](../../build/audit/production-total-kernel.log)。另有 [非法输入独立检查](../../build/audit/invalid-input-safety-kernel.log)。后续契约改动和新增故障模块尚未整体重做内核检查。
- `build/audit/` 下白名单通过记录包括 `production-total-assumptions.log`（9 条，含 `linux_total_correctness`）、`invalid-input-safety-theorem-assumptions.log`（104 条所在批次）、`production-empty-closed-assumptions.log`（12 条）、`production-spawn-choice-assumptions.log`（69 条）、`production-partial-abort-assumptions.log`（25 条）和 `production-worker-cut-assumptions.log`（6 条，含 `interruptible_path` 和 `history_worker_startup`）。
- [production-interruptible-delay-assumptions.log](../../build/audit/production-interruptible-delay-assumptions.log) 通过 66 条，含当时的 `interruptible_delay_ms`、`worker_startup_choice`。后续 errno 增强和 `ProductionWorkerReason` 已纳入 2026-12-16 的启动链复核。

## 本轮复核与增量命令

- 已恢复原容器并复现 370 个模块的启动依赖闭包。`production-worker-reason-assumptions.log` 已审计含 errno 增强的 17 条定理，`production-exit-cut-assumptions.log` 另通过 4 条。`production-worker-failure-assumptions.log` 通过 12 条。增强后 `production-boot-assumptions.log` 通过 44 条，登记顺序为 `816 []`。`production-fork-report-assumptions.log` 另通过 5 条，登记顺序为 `817 []`。尚无新一轮全量检查。
- 仓库根目录执行 `sh /tmp/semflow-dag.sh ProductionStartupCut ProductionWorkerReason ProductionExitCut ProductionErrorText`。单个新文件用 `sh /tmp/semflow-single.sh 模块名`。共用 `build/proof-dev/kernel-history`，顺序运行。增量审计使用 `docker exec -w /repo/build/proof-dev/kernel-history semflow-proof-lab python3 -B check-local-theorems.py 模块名`，再另存 `theorem-assumptions.log`。新增模块登记后用 `sh /tmp/semflow-order.sh` 查重和检查依赖。

## 未闭合义务与依赖顺序

1. **两个分支共用的子进程安全。** 复用 `launch_report` 和 `history_worker_boot`。首次 fork 的 stderr、格式串与栈分离证据已经接通。再把生产者和消费者循环的失败、等待、提交边界与 SIGKILL 组合成逐点 `worker_progress`。正常证明有 `fault_free` 前提，故障运行需单独处理。
2. **部分创建 `false`。** 从 `partial_abort` 接非空 PID 表扫描、kill、waitpid、EINTR、回收、REAP 记录及两层栈释放。复用 `MainAbortStack`、`MainAbortScan`、`ProductionKill.kill_reply` 和账本。`KillDenied` 时仍需逐点安全。已回收的非空历史要接回 `ProductionAbortTrace`、`ProductionTraceWarning` 和 `ProductionCleanup*`。
3. **完整创建 `true`。** 从 `spawn_checkpoint` 组合实际 worker 退出、父进程回收、错误传播和必要的中止。证明正常片段没有产生故障事件，并覆盖 IPC_RMID、CSV 各行写入及后续清理失败。复用 `ProductionWriteAll.write_all_choice`、`ProductionHeaderFailure` 和 `ProductionNormalOutput`。
4. **全局精化与验收。** 两个分支均须在给定执行上得到 `ProductionFailureInput.failure_result`。再应用 `failures_after_spawn_loop`，登记具体 Linux 故障顶层。`verification/scripts/prove.py` 的 `scope == 'full'` 仍无条件抛出 `ProofError`。仅在生产实例齐备后以真实验收检查替换占位失败，保持六单元源码一致性、内核复核、逐定理白名单及回归要求，最终运行 `make prove-full`。
