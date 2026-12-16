# SemFlow 证明复用调查

基线为 Coq 8.20.1、CompCert 3.15 和 VST 2.15。首先检查该版本 VST 源码、当前已构建的 `.vo` 和 SemFlow 现有定理。`floyd/VSU.vo`、`floyd/Component.vo`、`veric/SequentialClight2.vo`、`veric/juicy_mem.vo`、`veric/juicy_extspec.vo` 和 `zlist` 已可用。VST 树含 `progs64/VSUpile`、`progs64/io_mem_dry.v`、`progs64/dry_mem_lemmas.v`、`floyd/VSU_DrySafe.v` 和 `lib/proof/spec_malloc.v` 等源码示例。本地工具链中的 InteractionTrees、Paco 和 ExtLib 子模块目录为空。当前加载路径没有 ITree、CoqHammer 或单独构建的 VSTlib 分配器模块。

## 剩余义务与复用点

| 义务 | 可以复用的定理、框架或示例 | SemFlow 仍需证明的连接 |
| --- | --- | --- |
| `config_read` 的外层读行、错误分支及 `read_input` | Floyd 的 `semax_seq`、`semax_frame`、`semax_pre_post`、`forward_loop`。`ConfigReadInvariant.pending_field_push` 联系字段计数和文法。`ConfigReadCommit.config_read_commits_and_handles_result` 已组合实际分派调用和字段清理。沿用 `ConfigReadPrefix` 的文法前缀以及 `ConfigReadEOF` 的有限输入判定片段。 | Floyd 已组合读行、扫描、内外层循环以及到诊断的前置条件和报告后的公共清理。已证明链接后的读行、长度守卫和流标志检查的调度路径。链接后的调用边界、外层循环控制和干净 EOF 至 `fclose` 调用点已接通。满字段分支已到达实际 CONFIG、DELAY、TASK 处理函数入口。仍须证明三个处理函数在同一调度语义下执行至返回，并将逐行扫描和退出纳入同一个输入执行不变量。 |
| libc 分配、字符串、输入流和诊断 | VST 的 `data_at`、`memory_block`、`malloc_token` 设计和 CompCert `Mem.alloc`、`Mem.free` 帧性质。VSTlib `lib/proof/spec_malloc.v` 与 `progs/memmgr/ASI_malloc.v` 示例提供接口设计，`floyd/field_at.v` 提供数组和字段权限。`progs64/verif_strlib.v` 给出 `strchr`、`strcat`、`strcmp`、`strcpy`、`strlen` 的已证接口。SemFlow 已有 `ConfigHeap`、`ConfigAllocation`、`ConfigLibc`、`HeapOracle`，覆盖字符串块的权限与 `has_ext` 堆表更新。 | `getline`、`feof/ferror`、`free`、`strtol` 及输入诊断已有各自的调度片段。仍须组合诊断与堆表不变量，接上 `fopen/fileno/fstat/fclose` 的实际回复，并证明分配器的地址投影。VST 示例的验证分配器使用自己的资源协议，生产程序使用 glibc。 |
| 调用者资源所有权 | `sepcon_derives`、`fold_right_sepcon_app`、`field_at_data_at` 和已审计的 `ConfigOwned`、`HeapOracle`。用字段存储、持久配置 ID、调用者的其余堆表和诊断字符串组成拆分帧，分派后按成功或拒绝分支重组。 | `ConfigReadEntryStep`、`ConfigReadStack` 复用 VST 的栈分配、CompCert `free_list` 和帧规则。`MainReadParser` 把 `ConfigReadCaller` 的回收权限保留到 `fclose` 调用点。仍须从整文件读取不变量推出入口和退出权限。`ProcessFork` 已证各子进程的初始 ID 可读性与新 mmap 区域不别名，后续需保持各地址空间内的寿命。 |
| 父进程回收和 PID 表 | `MainWait` 与 `WaitStatus` 给出等待回复和状态字。`ScalarStore`、`HeapOracle` 保留等待调用的私有帧。`ScalarArray.load_owned_array_cell` 和 `ClightPrivateArray.private_store_indexed_long` 用于实际表项查找和清零。`MainChildLedger` 连接回收事件与进程归属。 | `parent_reaps_and_clears_pid` 已将成功的 `waitpid` 步经 `reap` 续点接到同一 PID 的查找和清零。`run_children_spawns_to_first_waitpid` 从成功创建路径建立首次等待前提。`parent_reaps_to_trace_with_kernel_history` 接到 `exit_status` 及真实 `REAP` 调用。日志提交、生产者计数和分类关闭仍需串接。[创建到等待](../vst/MainSpawnReap.v) · [回收到日志](../vst/KernelReapComposition.v) |
| C 翻译单元组合 | 本地 `Component`、`mkVSU`、`VSULink`、`WholeComponent_semax_prog`。将现有 `semax_body` 交给 `solve_SF_internal`，同一翻译单元内可继续使用 `semax_func_cons`。[Verified Software Units](https://pmc.ncbi.nlm.nih.gov/articles/PMC7984526/) | 核对 VSU 的 QP 链接与 `ProgramLink.linked` 的作用域、符号及完整 AST。闭合 `Externs`、`Imports`、`Exports`，证明实际调用者满足契约。非顺序调度仍需独立证明。 |
| VST 与操作系统外部调用 | `ConfigAllocation`、`HeapOracle`、`WritevMemory` 已有 CompCert 内存读写与 VST 帧之间的证明。`SequentialClight2.juicy_dry_ext_spec` 与 `progs64/io_mem_dry.v` 给出逐调用擦除与重建接口。[Connecting Higher-Order Separation Logic to a First-Order Outside World，§4–5](https://www.cs.princeton.edu/~appel/papers/connecting-esop.pdf) | `SemopMemory` 复用 Floyd 的字段和数组拆分规则，`SemopOracle` 复用私有 `errno` 写入和 oracle 更换。`KernelCallComposition` 令 `waitpid`、`semop` 使用同一个外部状态类型并保留另一类历史。文件、堆和进程间权限移交仍待纳入总的不变量。[外部调用组合](../vst/KernelCallComposition.v) |
| 轨迹及精化 | 可借鉴外部调用规格、具体系统轨迹和观察精化的组合。`Vis`、`bind`、`eutt` 可表示 I/O 行为。现有 `WriteVectors`、`Observation`、`ProtocolTrace` 提供字节前缀和事件投影。[From C to Interaction Trees](https://www.cis.upenn.edu/~bcpierce/papers/deepweb-cpp-2019.pdf) · [Interaction Trees](https://github.com/DeepSpec/InteractionTrees) | 从调度 Clight 的调用、返回与内存操作推出抽象协议动作和 CSV 字节。该论文的 CertiKOS socket 关系需按本项目 Linux 语义重新实例化。终止还需要排除无限内部步、中断重试和无限等待。 |
| 多进程共享内存、信号量与锁 | 用 VST share/`sepcon` 表示私有权限和共享不变量。复用 `SysV`、`ProcessCore`、`ProcessPublication`、`BufferUnit` 的原子批次、关闭发布及缓冲区契约。[A Verified Messaging System](https://doi.org/10.1145/3133911) | 先证明 `fork` 私有视图与 `MAP_SHARED` 导入/导出一致，再证明已成功的 `semop` 移交资源。信号量阻塞、`EINTR`、`SEM_UNDO` 和清理需要各自的进程语义。论文的单写者非阻塞原子交换包含不同的调度和通信原语。 |
| 日志锁与记录发布 | `juicy_mem_alloc_block`、`ScalarFieldStore` 与 `free_owned_stack` 用于锁包装函数的私有 `sembuf`。`KernelCallComposition` 解释回复及历史，`TraceMutex` 解释同一次获取的许可变化。`ScalarStore`、`SharedStoreView` 和 `ProcessPublication` 连接日志计数契约与共享可见性。 | `scheduled_trace_lock_commits` 接到 `trace_locked`，`scheduled_trace_locked_count_reaches_guard` 接到容量守卫。`scheduled_trace_count_publish` 将已填满的槽位作为前提。仍须证明实际记录写入、发布调用以及解锁之间的调度连接。[日志锁组合](../vst/TraceLockComposition.v) · [原子计数](../vst/TraceAtomic.v) |
| 局部归约与自动化 | 现成的 Floyd `entailer!`、`cancel`、`rep_lia`、`forward_call`，`zlist` 的 `Zlength_app`、`Zlength_map` 和 `sublist` 重写，以及 Coq 标准库的列表定理、`lia`、`congruence`。 重复的纯逻辑子目标可评估与当前 Coq 兼容的 [CoqHammer 1.3.2+8.20](https://rocq-prover.org/p/coq-hammer/1.3.2%2B8.20)。 | 当前字段计数、列表长度和空间帧使用现有 tactic 即可完成。 |

## 固定工具链上的结果

- **VSU。** `mkVSU` 和 `solve_SF_internal` 将生产 `buffer.c` 的六个现有函数体证明组成一个单元，公开 `buffer_init`、`buffer_put`、`buffer_get`。作用域化后的生产 `buffer.c` 与 `worker.c` 通过 QP 链接。三个公开符号的完整定义与 `ProgramLink.linked` 的相应定义相等。`compute_FDM_e` 核对 `worker.c` 对 `buffer_put` 和 `buffer_get` 的导入。`buffer_verified_software_unit` 的输入仍是未改名的单元，后续需要运输到 `ProgramLink.scoped_units` 以及验证完整 `worker.c`。此处复用本地组件机制，三个定理已接入常规检查。[BufferVSU.v](../vst/BufferVSU.v)
- **外部调用。** 已有 `writev_call_post` 将调用的返回值、CompCert 内存和字节前缀联系起来。`writev_call_realizes_contract` 复用 `errno_store_frame_and_ghost` 和 `replace_oracle_preserves_frame`，把同一次写入接到 VST `file_bytes fd out`，保持向量、载荷和任意调用者帧。短写更新前缀，`EINTR` 和传输零字节的错误保持文件内容。定理以前置条件约束活描述符、常规文件和末尾写入，并对现有 `regular_file_writev` 关系成立。下一步须把这条局部对应接入 `juicy_dry_ext_spec` 的外部调用实例和多进程运行不变量。[WritevOracle.v](../vst/WritevOracle.v)
- `linked_apply_attempt` 复用 `waitpid` 证明中的 `errno` 符号、内部表达式求值及只读路径提升。`linked_apply_symbol` 使用 `ipc_create` 的作用域重命名函数定位静态 `apply`。`scheduled_mutex_attempt` 用同一份私有栈批次连接两个日志锁包装函数的 `EINTR` 和终结回复。`linked_trace_lock_routes` 将终结回复接到 `trace_event` 的实际分支。[IPC 重试](../vst/IpcApply.v) · [包装函数组合](../vst/IpcMutexComposition.v) · [日志调用](../vst/TraceCall.v)

- **Interaction Trees。** VST 2.15 锁定的 ExtLib 提交在 Coq 8.20.1 下遇到过时的类字段声明和 `Coq.Arith.Lt` 导入。隔离试验使用同一 VST 所锁定的 ITree 与 Paco 提交，加上 Ubuntu 的 ExtLib `0.13.0-1build7` 包。`writev_tree_request` 展开实际 `writev` 样例的请求，`writev_tree_continues` 从基于 CompCert 内存的调用步取得响应和返回字节，`Print Assumptions` 的结果在现有允许清单内。当前文件前缀精化直接使用 `ProcessWritev` 和 `WriteVectors`，`eutt` 证明用于兼容性试验。后续需要定义和证明允许响应、描述符生命周期、Linux 多进程调度和活性所需的关系。[ITreeWritev.v](../vst/probes/ITreeWritev.v)
- **配置读取器。** `record_partition_from_phase`、`record_partition_after_success` 和 `record_partition_after_rejection` 将解析器的局部所有权与调用者堆表对接。`config_read_dispatches_filled_fields` 从实际比较分支复用 `count_commit_test` 和 `config_read_commits_and_handles_result`，证明待解析前缀继续、完整记录提交和拒绝三种结果。 `config_read_consumes_word` 把关键字判断、保存字段和分派组合成一个词元步骤。`config_read_line_words` 复用两个现有 `strtok_r` 调用证明和 VST `semax_loop`，得到生产内层循环的部分正确性。`line_cursor_closed` 复用 VST `memory_block_split`，将行末的各段权限合成原分配。[ConfigReadState.v](../vst/ConfigReadState.v) · [ConfigReadWordStep.v](../vst/ConfigReadWordStep.v) · [ConfigReadTokenLoop.v](../vst/ConfigReadTokenLoop.v)

- **调度中的记录。** `linked_reader_short_record_next` 用 `pending_field_push` 与 `line_cursor_push` 排定下一个词元调用并证明剩余字节严格减少。满字段时，`linked_reader_full_record_calls_parser` 还原同一字段数组对应的文法请求。`linked_reader_dispatches_full_record` 复用 `defmap_callable` 到达相应处理函数，`record_dispatch_returns_reply` 核对已有回复经 `parse_record` 的实际返回值。成功回复的后续路径用 `reader_fields_release_scheduled` 逐项释放暂存字段。处理函数的入口到返回仍需连接。[短记录](../vst/ConfigReadAdvanceStep.v) · [提交与释放](../vst/ConfigReadCommitStep.v) · [处理函数分派与返回](../vst/ConfigRecordDispatchStep.v)
- **十进制调用。** `ConfigNumberMemory` 复用 `strtol_result`、`strtol_total` 和 `owned_cstring_load` 从输入词元得到返回长整数和终止位置，用 `store_saved_pointer` 和 `scalar_store` 完成两处写入。`input_strtol_reply_realizes_contract` 对同一调度返回态交还任意调用者帧，借助 `Mem.nextblock_store` 保持堆表。`linked_number_enters_strtol` 复用 `alloc_juicy_variables_e`、`juicy_mem_alloc_block` 和 `ReduceErrno`，从生产 `number` 的入口执行到实际调用。`linked_number_call` 复用 `strtol_complete` 和 `strtol_valid` 解释实际的短路守卫，并使用 `scalar_store` 与 `free_owned_stack` 证明两条返回路径的写入和资源归还。每个建模回复均受此定理约束。适用域是 C locale 下不含空白的词元和调用者清零后的 `errno`。[实际调用入口](../vst/ConfigNumberEntry.v) · [CompCert 内存转换](../vst/ConfigNumberMemory.v) · [调度组合](../vst/ConfigNumberCall.v) · [Linux strtol(3)](https://man7.org/linux/man-pages/man3/strtol.3.html)
- **DELAY 数值分支。** `record_number_at_field` 复用 `load_owned_array_cell` 和 `linked_number_executes`，把实际字段读取、调用返回以及任意调用者帧接到同一条 Clight 路径。`linked_delay_parses_number_fields` 在启动延迟无效时跳过第二个数值调用。`linked_delay_rejects_bad_numbers` 复用 `free_owned_stack` 证明两条数值失败路径均释放实际栈块。角色查找和更新待接入调度。[字段读取](../vst/ConfigRecordNumberStep.v) · [DELAY 数值分支](../vst/ConfigDelayNumbers.v)

- **VST 核心语义试验。** `ordinary_step_vst_core` 核对普通步与 VST `Clight_core.step` 在内部状态上的双向对应。`Print Assumptions` 报告 `Events.external_functions_sem` 和 `Events.inline_assembly_sem`。试验留在 `verification/vst/probes/`，正式调度继续使用 `ClightLocal` 与逐调用外部语义。[核心语义探针](../vst/probes/ClightCoreBridge.v)

- **已调度的读行。** 复用 `VALspec_range_free` 对完整份额的权限推导，`memory_block_split` 对行缓冲区的分解，`scalar_store` 对指针、容量和 `errno` 的写入，以及 `bupd_jm_bupd` 对 `FILE` 令牌的更新。用 VST `ext_ref` 保持零号槽的堆表权威项，并用标准库的反身传递闭包组合进程内步骤。正常回复在 `ssize_t` 可表示条件和足够内存权限下可构造。调用模型允许扩容后换用 CompCert 新块，glibc 原地增长的地址投影仍需证明。[行缓冲区](../vst/ConfigGetlineBuffer.v) · [堆表令牌](../vst/StdioHeapToken.v) · [读行调用](../vst/ConfigGetlineCall.v) · [链接与步骤组合](../vst/ConfigReadCheckedStep.v)

- **调用者与调度。** `linked_read_input_starts_reader` 用 `Genv.find_def_symbol` 解析跨翻译单元调用，并用 `alloc_juicy_variables_e` 和 `juicy_mem_alloc_block` 交付四个局部栈块的完整权限。`reader_cleanup_returns` 从同一布局释放栈块，`linked_read_input_parser_cleanup` 复用读取器收据建立调用者的回收权限。`linked_read_input_clean_eof_to_close` 用已读行历史与文法前缀证明零返回值对应合法输入。`ordinary_input_step_forced` 复用 VST 的表达式求值、赋值和分配功能性定理。已启用的普通步决定所选进程的下一步，并与变长参数和外部调用回复规则互斥。外部调用仍有各自的回复和活性义务。[入口](../vst/ConfigReadEntryStep.v) · [返回](../vst/MainReadParser.v) · [EOF](../vst/ConfigReadFlow.v) · [步唯一性](../vst/ClightStepDeterminism.v)
- **IPC 初始化。** `semget_event_configures_pool` 复用 `juicy_mem_alloc_block` 和 CompCert 新鲜块引理取得私有栈权限，使用 `ScalarArrayStore` 和 Floyd 的 `nested_field_ramif_store` 写六个数组元素及 union 字段。`readonly_c_path_schedules` 把内存不变的变参求值和普通 C 步纳入同一调度器。`ipc_create_setall_scheduled` 读取实际传入的数组并安装 `permits (initial …)`。返回时复用 `free_owned_stack` 回收本地栈，再用同一字段写入规则保存 ID。`main_mapping_to_children` 串起成功映射回复至 `run_children` 调用点，保留初始化池和调用者资源。其后由创建循环证明接上成功 `fork` 回复。初始化失败清理仍待证明。[调度](../vst/ProcessReadOnly.v) · [分配与释放](../vst/ProcessStackView.v) · [初始化组合](../vst/MainInitialization.v)

- **创建循环。** Floyd 的 `split3_data_at_Tarray` 和 `ScalarArrayStore.store_owned_array_cell` 同时支持表的零初始化、生产者计数复制和按 `size_t` 索引保存 PID。`run_children_spawns_list` 用同一个迭代定理归纳所有给定的成功 PID，复用 `ProcessCore` 的 `after_fork` 和 `fork_child_inherits_snapshot`。`spawn_path_runs_in_timed_file` 复用已有普通步和系统调用的提升定理，保留实际 `Forked` 标签。下一条连接需要覆盖子进程可在创建尚未结束时推进的调度。[数组存储](../vst/ClightPrivateArray.v) · [循环归纳](../vst/MainSpawnLoop.v) · [定时调度](../vst/MainSpawnInitialization.v)

## 可靠性定理与具体进程调度

| VST 2.15 或 CompCert 3.15 接口 | 已核实的用途 | SemFlow 的连接义务 |
| --- | --- | --- |
| `semax_body`、`semax_func`、`semax_prog` | 函数体契约由调用环境解释。`semax_func` 组合实际符号及函数体。`semax_prog` 再要求闭合的函数表、全局环境和主函数契约。 | `linked_number_vst_body` 核对六单元链接中的私有 `number` 符号解析到已证的原始函数体。当前调用者及 libc 契约位于 SemFlow 的逐调用语义中，尚未建立整套 VST 外部环境的对应。 |
| `semax_prog_entry_point`、`MainTheorem.CSHL_Sound.semax_prog_rule` | 库的任意入口引理仍需要闭合的 `semax_prog`、签名返回 `tint`、入口参数类型、`fungassert` 和初始 oracle 权威项。主程序规则从 `Genv.init_mem` 构造 `jsafeN`。 | 两条证明的依赖都包括清单之外的 `Events.external_functions_sem` 与 `Events.inline_assembly_sem`。公开的 Floyd 逻辑通过封装的 `MainTheorem.CSHL_Def` 暴露，另行实例化底层 `DeepEmbeddedSoundness` 的 `semax_body_sound` 无法直接接受现有 `proofauto` 证明。 |
| VSU、`WholeProgSafeType`、`proveWholeProgSafe` | `buffer_verified_software_unit` 与 `buffer_translation_unit` 通过现有清单审计。`WholeProgSafeType` 封装转换后的整程序 `semax_prog`。`proveWholeProgSafe` 应用 `WholeComponent_semax_prog` 并处理主函数、外部声明、初始化对齐和复合类型检查。 | 整程序转换还需闭合 `Imports`、对齐 QP 链接与六单元生产链接。`WholeComponent_semax_prog` 的依赖另有 `lib.Axioms.proof_irr`。 |
| `whole_program_sequential_safety_ext`、`SequentialClight2.whole_program_sequential_safety`、`juicy_dry_ext_spec` | 在闭合程序、初始化内存、退出契约、外部规格的帧性质与内存演化，以及 Juicy–Dry 对应下，得到任意有限步数的顺序 `dry_safeN`。Juicy–Dry 对应说明如何擦除前置条件，并按照 VST 的重建关系从 dry 回复恢复后置条件。 | 两条安全性证明还使用 `Clight_core.inline_external_call_mem_events` 和 `lib.Axioms.proof_irr`，以及上述两个 `Events` 参数。现有 `strtol_call_realizes_contract` 和 `writev_call_realizes_contract` 证明各自建模回复的内存与资源交接。仍须证明 VST 定义要求的通用重建条件及 Linux 环境投影。 |
| Concurrent Permission Machine | VST 树含 `ThreadPool`、`ClightMachine` 和 `concurrency/juicy` 的安全性与擦除源码。机器把线程控制、线程资源和锁资源组织在一套共享内存中。本地安装的机器目录没有完整编译对象。 | Linux 模型使用 fork 后的独立私有内存、映射字节的导入和发布、System V 批操作和进程退出账本。复用线程级定理需要先证明这些操作、权限和可见性的对应。 |
| `Smallstep.star_E0_ind`、`simulation_star`、`compose_forward_simulations` | 通用多步闭包和模拟组合适用于已给出的一步关系。`ProcessSequential` 已使用 `star_E0_ind`。 | 对各类 libc 和内核回复建立一步对应，对有限延迟和重试证明不能无限停留在抽象空步，最后连接实际轨迹与抽象协议。 |

**通用调度定理。** `ordinary_view_path_schedules` 把有限的顺序普通步接到实际 `ProcessCore.schedule`。它在每一步同步当前映射并发布目标状态的共享字节。`ordinary_view_schedule_forced` 证明一旦这个普通步启用，实际选中该进程时只能得到同一结果。`stable_peers_preserve_view` 允许在两段之间调度保留共享快照的其他进程。`committed_semop_preserves_mapping` 证明一次成功的 `semop` 满足字节稳定条件，允许该步同时更新信号量与 `SEM_UNDO` 账本。证明还需从工作进程控制流与锁不变量推出临界区中全部其他步骤所需的稳定条件。[顺序与调度](../vst/ProcessSequential.v) · [步唯一性](../vst/ClightStepDeterminism.v) · [共享快照](../vst/ProcessCore.v)

**定时和文件调度。** `stock_output_is_linux_output` 将原有输出调度嵌入支持映射守卫的同一关系。`linux_local_schedule_forced` 复用 `ordinary_step_deterministic` 和变长调用的互斥性，只增加映射守卫的局部确定性。`unchanged_c_steps_view` 把不改动内存的调用准备段提升为每步都有共享区导入和导出的路径。初始化证明用它检查读取 `Run.shared`、`Config.capacity` 及进入跨单元的 `buffer_init`。仍需建立输入结束、输出打开和文件关闭之间的具体转移。[ProcessLinuxFile.v](../vst/ProcessLinuxFile.v) · [MainBufferEntry.v](../vst/MainBufferEntry.v)

`linked_number_call` 和 `linked_number_executes` 通过 `ProcessInput.ordinary_diagnostic_steps_schedule` 复用通用调度定理。原有 `strtol` 适配器负责回复与调用者资源交接。该实例覆盖链接后的 `number` 从入口到返回，生产执行路径来自既有逐调用证明。仅从 `body_number` 导出该路径的通用可靠性连接仍待解决。[输入步骤](../vst/ProcessInput.v) · [数值调用](../vst/ConfigNumberCall.v)

### 定向依赖审计与 worker 实例

| 清单外依赖 | 在固定工具链中的处理 |
| --- | --- |
| `Events.external_functions_sem` | `Events.external_call` 已绑定这个全局参数。显式提供 `OracleKind` 或 `juicy_dry_ext_spec` 配置的是外部请求契约，VST 的核心步和整程序可靠性证明仍引用 CompCert 的参数。生产调用使用现有 `ProductionExecution.external_call` 适配，普通步使用局部关系。 |
| `Events.inline_assembly_sem` | 六个生产单元的链接 AST 通过 `linked_bodies_have_no_inline_calls`，函数体无 `Sbuiltin`，直接调用在全局定义表中的目标均为内部函数或非内联外部函数。该检查为局部关系提供了适用依据。库存 `Clight_core.step` 和整程序定理的依赖仍含此参数。 |
| `Clight_core.inline_external_call_mem_events` | `whole_program_sequential_safety` 的 `Jsub` 前提直接引用该公理产生的事件见证。特化到当前程序仍保留定理的依赖。局部 `ClightLocal.ordinary_step` 的构造器只使用 CompCert 的表达式、内存和函数入口语义，可用于调用提升。 |
| `lib.Axioms.proof_irr` | `Classical_Prop.proof_irrelevance` 仅依赖清单允许的 `classic`。`cenv_sub_from_layouts` 用它比较 composite 记录的证明字段，以可计算布局建立 `cenv_sub`。库存 `WholeComponent_semax_prog` 和顺序擦除定理的证明仍引用原公理。 |

`juicy_dry_ext_spec` 和 `juicy_dry_ext_spec_make` 的报告均落在现有清单内，可以复用作外部回复对应接口。将其接到整程序还需要统一的回复重建和局部可靠性。`ExposedSoundness.semax_body_sound` 的独立函数子实例依赖 VST 的底层核心，且其输入属于另一个 `DeepEmbedded` 实例。`Fail Check` 核对了现有 `proofauto` 函数体证明无法直接使用该接口。缓冲区的 VSU 继续提供已审计的组件契约与生产链接一致性。[依赖探针](../vst/probes/VSTSoundnessAudit.v) · [静态调用核对](../vst/probes/ClightCoreBridge.v) · [并发接口审计](../vst/probes/ConcurrentVSTAudit.v) · [缓冲区 VSU](../vst/BufferVSU.v)

`checked_direct_call` 复用 VST 的 `eval_exprlist_relate`，把同一调用前置条件的类型检查和参数值接到实际链接的 Clight `Callstate`。`consumer_get_enabled_and_forced` 给出 `consume` 的 `buffer_get` 调用点可执行及该进程实际无故障步的唯一结果。`fair_consumer_calls_buffer_get` 复用 `fair_selected_ordinary_view_step`，沿任意给定的无故障公平运行跟到该调用。两层共用操作数求值和调度分类。工作进程不变量仍须建立调用点的同步内存与 VST 所有权，保证等待选中时其他进程保留这些条件，并连接 `buffer_get` 的实际函数返回与协议更新。[调用规则](../vst/ClightCallSoundness.v) · [生产调度](../vst/ProductionOrdinary.v) · [worker 实例](../vst/ProductionWorkerGet.v)

仅当外部契约与生产链接均已闭合且依赖符合清单时，才可把 VST 整程序可靠性定理接入验收。VSTlib 可复用其分配器 VSU 的规格设计，生产 glibc 的分配和释放仍需满足 SemFlow 的堆表与地址投影。[VSTlib 2.15](https://rocq-prover.org/p/coq-vst-lib/2.15) · [Verified Software Units](https://pmc.ncbi.nlm.nih.gov/articles/PMC7984526/) · [Juicy–Dry 外部规格](https://pmc.ncbi.nlm.nih.gov/articles/PMC7702256/)

运行[依赖探针](../vst/probes/VSTSoundnessAudit.v)前，用一次 `make prove-source` 或 `make prove-full` 生成已编译的 `build/proof/…/source/`。在该目录下用任一 `*.compile.log` 首行的加载参数执行 `coqc -time`，将文件参数改为该探针的副本。`Print Assumptions` 逐条列出依赖。探针位于 `verification/vst/probes/`，验收审计以 `prove.py` 登记的定理和 `vst/axioms.txt` 为准。

## 并发证明复用与 Process-to-Thread 兼容性

| 剩余义务 | 核查的证明或实现 | 可复用范围 |
| --- | --- | --- |
| 获取与归还临界区资源 | `pardotprod` 提交 `8022286c3c27beee3548913deed06ad9028af451` 的 `spec_parsplit.v` 定义 `task_inv`、`task_locks`。`verif_parsplit.v:body_thread_worker` 从输入锁取出任务谓词，调用函数规格，再把结果放入完成锁。 | 采用相同的资源交接方式，并以 SemFlow 的 `SEM_UNDO` 账本连接持锁者。样例调用 VSTlib 的线程和锁契约，`forward_spawn` 的线程入口及 SC 原子语义需要另行对接生产进程。[规格源码](https://github.com/VeriNum/pardotprod/blob/8022286c3c27beee3548913deed06ad9028af451/spec_parsplit.v) · [工作线程证明](https://github.com/VeriNum/pardotprod/blob/8022286c3c27beee3548913deed06ad9028af451/verif_parsplit.v) |
| 将缓冲区数据结构证明与锁组合 | CPP 2024 的模板用节点规格连接 `findNext`、`traverse` 和 `insertOp`，同步控制使用逻辑原子规格。 | SemFlow 的缓冲区操作已有顺序 VST 契约，可复用其 PRE/POST 并帧住调用者资源。该模板的遍历与节点锁针对搜索结构，SemFlow 按一次 System V 批次获取整个缓冲区的独占权限。[论文](https://mansky.lab.uic.edu/wp-content/uploads/sites/862/2023/12/templates-cpp24.pdf) · [证明工件](https://doi.org/10.5281/zenodo.8337004) |
| 用并发机器可靠性推出具体程序安全 | CCC 附录 A.1 固定 VST `concurrency` 分支的 `ff36d5e8d7457e304b8d14e5cfad72a68fa39ee7` 和 `COMPCERT=compcert_new`。VST 2.15 源码中，`semax_to_juicy_machine.safety_initial_state` 和 `erasure_safety.Clight_initial_safe` 从闭合 CSL 程序进入 Juicy/Dry 机器。 | 当前环境可加载 `conclib`、`lock_specs`、`verif_lock`。同样的加载路径无法导入 `VST.concurrency.juicy.erasure_safety`。2.15 的机器证明源码在 `semax_initial.v`、`semax_progress.v`、`semax_preservation_acquire.v`、`semax_safety_release.v` 和 `semax_safety_spawn.v` 有未闭合证明。逻辑探针也显示本地 `verif_lock.body_acquire` 和 `body_release` 各有清单外的原子资源或分配器依赖。发布版机器可靠性当前不能作为验收依赖。[CCC](https://www.cs.princeton.edu/~appel/papers/ccc.pdf) · [VST 2.15 并发机器源码](https://github.com/PrincetonUniversity/VST/tree/v2.15/concurrency/juicy) · [本地探针](../vst/probes/ConcurrentVSTAudit.v) |
| 把外部返回接回 VST 权限状态 | ESOP 2020 的接口位于 `SequentialClight2.juicy_dry_ext_spec`。VST 2.15 的 `progs64/io_mem_dry.v` 在外部回复后重建 Juicy 内存并更新 oracle，`progs64/dry_mem_lemmas.v` 用 `resource_at_join2` 重合资源。 | 用 `storebytes_juicy_mem`、`resource_at_join2` 重建 `MAP_SHARED` 导入并保存私有帧。现有 `strtol` 和 `writev` 适配器分别处理调用参数、实际内存及回复。整程序仍需外部世界及帧性质的统一实例，并需要符合现有允许清单的可靠性定理。[Juicy–Dry 论文](https://pmc.ncbi.nlm.nih.gov/articles/PMC7702256/) · [VST 示例](https://github.com/PrincetonUniversity/VST/blob/v2.15/progs64/io_mem_dry.v) |
| 初始化共享区的类型化权限 | `ConfigAllocation.join_fresh_stored_bytes` 从分配中拆出新字节。VST 的 `address_mapsto_zeros_eq`、`mapsto_zero_data_at_zero` 和 `natural_aligned_sound` 提供零填充与结构体权限之间的转换。 | `mapped_shared_owns_zeroes` 将建模回复转为类型化权限。`main_mmap_event_enters_buffer_initializer` 复用 `ScalarStore.load_owned_scalar`、链接符号解析和通用调度，把共享区及调用者帧传到实际 `buffer_init` 函数体入口。`main_mmap_event_returns_from_buffer_initializer` 已接通该入口至返回，并证明共享字节同步。成功路径已带着初始化权限执行 `SETALL` 并到达 `run_children` 调用点，创建循环已经接上这些初始化权限。`spawned_worker_enters_body_with_private_inputs` 在有限的其他进程步骤之后刷新子进程的共享视图并保留私有启动参数。角色循环仍需接入跨进程不变量。[SharedInit.v](../vst/SharedInit.v) · [MainBufferReturn.v](../vst/MainBufferReturn.v) |
| 组合生产者和消费者的历史 | FCSL 工件 `fcsl-histories/stack_client.v` 中的 `producer_tp`、`consumer_tp` 按本地历史记录数组前缀。`prodcons_parcomp_tp` 组合历史，`producer_consumer_tp` 对输入与输出数组证明置换关系。 | 借鉴按进程分解历史。例子的 Treiber 栈、嵌入式 `STsep` 和置换结论与 SemFlow 的分类 FIFO、CSV 和 Linux 源码调度不同，保留已有 `ProtocolTrace` 精化接口。[FCSL 历史论文与源码归档](https://ilyasergey.net/projects/histories/) |
| `fork` 地址空间和共享可见性 | Cloud9 在 `ExecutionState::forkProcess` 复制进程控制与地址空间并更新写时复制域。`AddressSpace::getWriteable` 区分私有对象和传播到哪些进程的共享对象。 | 采用进程本地块和单一共享后备区的区分。Cloud9 的 C++ 模型用于 LLVM 符号执行，连接 CompCert 块、内存注入、信号量与 Linux 仍需机器证明。[论文 §4.2](https://dslab.epfl.ch/pubs/cloud9.pdf) · [进程源码](https://github.com/dslab-epfl/cloud9/blob/master/lib/Core/ExecutionState.cpp) · [内存源码](https://github.com/dslab-epfl/cloud9/blob/master/lib/Core/AddressSpace.cpp) |

`mutex_acquire_simulates` 与 `mutex_release_simulates` 从已链接 Clight 调度的成功 `semop` 推出互斥所有权交接。减法批次成功时锁必须空闲，提交后只有调用者的互斥 `SEM_UNDO` 调整为 1。释放的前提是调用者已持有互斥锁，发布批次对可用数和分类额度的其余更新仍保留在具体状态中。`mutex_failed_semop_stutters` 只保存锁与信号量账本，失败返回仍可能写 `errno`。[ProcessMutex.v](../vst/ProcessMutex.v)

`import_shared_preserves_frame` 把调度器的 `Mem.storebytes` 导入与 VST `join` 对接，保留分离的私有资源及其 ghost 状态。`scheduled_fork_private_resources` 证明父子进程各自的初始私有快照。`fork_writes_need_distinct_locations` 用 CompCert `Mem.load_inject` 证明同一私有快照上的两个不同整数写入必须映射到线程内存的不同位置。线程池投影因此需要按进程构造私有块注入，同时把共享块投影到同一份后备内存。必须建立跨进程的共享指针一致性，并证明每个进程只能更新其拥有的区域。[SharedImportJuicy.v](../vst/SharedImportJuicy.v)

共用内存的局部投影已覆盖建模的首个 `mmap`、`fork`、共享 release store、成功 `semop`、失败 `semop` 的私有 `errno` 写入与进程退出。`fork_projects_private_copies` 复用 CompCert 注入并为选定私有块分配新的目标地址。前提要求保留块中的可读指针不指向选定私有块，且父进程的注入覆盖所有已分配块。`release_projects_to_common_backing` 将各运行进程的同步视图投影到同一次标量写入。`memory_fields_extensional` 用 Coq 标准库的 `Classical_Prop.proof_irrelevance` 消去 CompCert 内存记录的证明字段，该定理从清单中已有的 `classic` 推出。剩余连接包括从生产控制流建立块分类、证明其他进程的投影保持，以及接入经过审计的并发权限机器。[SharedProjection.v](../vst/SharedProjection.v) · [ProcessForkProjection.v](../vst/ProcessForkProjection.v) · [ProcessProjectionLifecycle.v](../vst/ProcessProjectionLifecycle.v) · [ProcessPrivateStore.v](../vst/ProcessPrivateStore.v)

`ordinary_step_projects` 复用 CompCert 的 `Mem.loadv_inject`、`Mem.storev_mapped_inject`、`Mem.alloc_parallel_inject`、`Mem.free_parallel_inject` 及 `Cop` 的求值注入引理，在同一全局环境中传递所选进程的普通步。`ordinary_view_step_projects` 从同步后的私有内存开始，`linked_buffer_check_projects` 直接复用有限路径的投影定理。投影要求块内位移为零、同一进程内的块映射到不同目标块、全局符号与函数块保持原地址。VST 2.15 的 `concurrency/compiler/Clight_self_simulation.v` 中同类通用定理尚未闭合。调度器的变长参数步、`MAP_FAILED` 扩展和外部事件仍需要各自的连接。[ClightProjection.v](../vst/ClightProjection.v) · [BufferCheckExecution.v](../vst/BufferCheckExecution.v)

`begin_get_resources_use_verified_buffer` 是成功 GET 申请的最小组合实例。前提给出与当前共享字节相容的资源池、调用者私有资源和 `buffer_get` PRE 的分解。定理证明所选进程从实际 `semop` 返回 0 时取得相应资源，并将既有 `body_buffer_get` 的 PRE/POST 帧住原调用者资源。锁资源的初始化及在所有进程步中保持、调用点和私有符号重命名的验证、从逻辑契约推出调度执行、`SEM_UNDO` 异常释放时的数据完整性，仍是跨进程组合义务。[BufferLock.v](../vst/BufferLock.v)

复现逻辑接口探针时，把 `probes/ConcurrentVSTAudit.v` 复制到 `make prove-full` 生成的源码审计目录。沿用该目录 `BufferLock.compile.log` 首行的加载参数，并增加 `-Q "$VST_ROOT/concurrency" VST.concurrency` 和 `-Q "$VST_ROOT/atomics" VST.atomics`。机器接口的单独导入探针为 `From VST.concurrency.juicy Require Import erasure_safety.`。接受的组合定理通过常规 `make prove-full` 重建并审计。

## 复现可选 ITree 试验

在 [固定工具链](toolchain.md) 的 Linux 环境中，从仓库根目录运行以下命令。`proof_source` 指向 `make prove-source` 生成的 `build/proof/source-…/source/` 目录。

```sh
probe_root="$PWD/build/itree-probe"
mkdir -p "$probe_root"
(
  cd "$probe_root"
  curl -fLo InteractionTrees.tar.gz https://codeload.github.com/DeepSpec/InteractionTrees/tar.gz/e7fed212b1061b358428b57e11ee489184e241a2
  curl -fLo paco.tar.gz https://codeload.github.com/snu-sf/paco/tar.gz/5c5693f46c8957f36a2349a0d906e911366136de
  apt-get download libcoq-ext-lib=0.13.0-1build7
  sha256sum -c <<'HASHES'
a7777c3cc79554161b970cc6dfc4ad40b25288d68250ba030a8e3a57aac6e33f  InteractionTrees.tar.gz
1847f77a51061bbf704f23912e8ff262227cb5c268f11e861ae1e43a6785b47c  paco.tar.gz
ee51e6fcdbb63d1f6d87f9cdf050de9e32a4926e497d2cf60c90ea7f8e3d204a  libcoq-ext-lib_0.13.0-1build7_arm64.deb
HASHES
  mkdir -p InteractionTrees paco extlib
  tar -xzf InteractionTrees.tar.gz --strip-components=1 -C InteractionTrees
  tar -xzf paco.tar.gz --strip-components=1 -C paco
  dpkg-deb -x libcoq-ext-lib_0.13.0-1build7_arm64.deb extlib
  make -C paco/src -j2
  extlib_dir=$(find "$probe_root/extlib" -type d -name ExtLib)
  cd InteractionTrees
  printf '%s\n' "-Q $probe_root/paco/src Paco" "-Q $extlib_dir ExtLib" > _CoqPath
  make Makefile.coq
  make -f Makefile.coq -j2 theories/ITree.vo theories/ITreeFacts.vo
)
```

`extlib_dir=$(find "$probe_root/extlib" -type d -name ExtLib)` 给出解包后的加载路径。从本轮 `ProcessWritev.compile.log` 首行取得原 `coqc` 加载选项。在 `proof_source` 下编译 `verification/vst/probes/ITreeWritev.v` 的副本，追加 `-Q "$probe_root/InteractionTrees/theories" ITree`、`-Q "$probe_root/paco/src" Paco` 和 `-Q "$extlib_dir" ExtLib`。用同一组路径运行 `coqchk -silent -o SemFlow.ITreeWritev`，并检查 `Print Assumptions ITreeWritev.writev_tree_request` 和 `Print Assumptions ITreeWritev.writev_tree_continues`。可选试验的三个库均位于探测目录。

同一个 `proof_source` 与加载参数可用于单独编译 `verification/vst/probes/ClightCoreBridge.v` 的副本。该试验末尾的 `Print Assumptions` 展示了使用 VST 完整步进关系引入的额外依赖。
