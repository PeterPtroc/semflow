# SemFlow 第二阶段验收记录

验收基线为 2026 年 12 月 16 日的本地工作树。**全量验收仍未通过。** 两项创建进程失败的证明义务继续开放。原整程序入口现名为 `make prove-full`，完整故障安全定理缺失时仍会失败。

> 这是历史记录。校验表保留当时的文件名与摘要，后续格式化和目录整理已改变部分文件。[校验表](stage2-source.sha256)仅供核对原快照。当前仓库的 `make prove` 单独检查[同步协议](../README.md)。

## 唯一源码版本

以 `aa4d7f2a4c8743ab72758ead931c3a3e0c4aec8e` 为基线，保留进入本阶段时未暂存的 `src/buffer.c`，Git blob 为 `2104061bdef7390272f09649fc9ae660644ba31a`。本阶段未改动生产 C 文件。单独检出 HEAD 会丢失中断标记。三份源文件和逐行补丁保存在 [源码证据](../../build/audit/stage2-20261216/source/)。

| `src/buffer.c` 版本 | SHA-256 | 行为 |
|---|---|---|
| 父提交 `5971785`，旧证明缓存 | `89428daf8ee637b3918556eeea08805001bcb0099429fa9ff2b324acc33fcf34` | 搜索失败触发断言 |
| HEAD | `67b6cc6c0da5278f0866fb7a88a384d2845a7602156c155329d93345f5f089ed` | 搜索失败返回 false |
| **验收工作树** | `c2c313d43192c67562c56f26e80530d9671286f0b0714b29c018b245d4598f56` | 移位前写 32，完成后提交计数，标记或搜索失败触发 `_exit(1)` |

工作树还加入 `unistd.h`、常驻的计数标记检查和 GCC `noipa` 属性，保留调试断言。固定环境为 Linux AArch64、GCC 15.2.0、glibc 2.43、Coq/coqchk 8.20.1、CompCert 3.15 和 VST 2.15。项目生成器核对 GCC 与 Clight 应用层预处理内容，重新生成六个翻译单元。[生成日志](../../build/audit/stage2-20261216/generated.log) 中的 `BufferClight.v` SHA-256 为 `1eb037db6f421a6dfc8aa0ccfc78bf27b060a5b8b5e1d0edb0040a9199f3b3f2`。各层核对 `ProgramLink` 对六个 AST 的直接依赖。Clightgen 忽略 GCC 的 `noipa`。固定 GCC 的汇编可观察到标记写入、槽位复制、计数提交的顺序。形式化结论限于源码、Clight 与项目的 Linux 语义，不涵盖 GCC 二进制等价性、硬件内存排序或额外调试宏的 AST。

## 证明和前提

| 当前源码对应的目标 | 结论与适用范围 |
|---|---|
| `ProductionNormalSafety.linux_total_correctness` | `ProductionMonitor.linux`，有效输入、链接成功、模型执行、公平调度、时钟进展、有限中断且 `fault_free`。全程安全，最终返回 0，输出满足 `output_refines`，存活资源为空。 |
| `ProductionRejection.linux_integration_invalid_input_safety` | 对任意 `points`，非法输入、链接成功且为允许的模型执行。全程安全，不获取 IPC，输出不变，最终非零返回、输入不变且清理资源。其辅助定理 `linux_invalid_input_rejection` 给出返回 1。 |
| Buffer 的 VST、VSU 与链接证明 | `body_size`、`body_check`、`body_init`、`body_task_copy`、`body_buffer_put`、`body_buffer_get`、翻译单元组合、接口匹配及六单元链接。 |
| Buffer 的 Clight 执行与中断证明 | 正常路径的扫描、两次计数写入、槽位搬移及投影。异常路径在下述前提下拒绝带标记的队列，保留共享映射。 |

**以上目标均已重新编译、通过递归内核复核和逐条公理审计。** 从空目录按依赖编译，核对 807 个本地模块的源码和对象。[联合入口](../../build/audit/stage2-20261216/layer-restart.log) 对其中 702 个模块使用已冻结的本次构建对象重新检查。六份新生成的 AST、证明源、对象摘要和目标命题一致。[递归 coqchk 与上下文检查](../../build/proof/stage2-ssej9nfc/source/dependencies.log) 通过，[68 条目标的传递公理](../../build/audit/stage2-20261216/theorem-status.tsv) 均在白名单内。另有 [5 条 BufferGap 引理](../../build/audit/stage2-20261216/current-execution/assumptions.tsv) 通过逐条审计。详见[逐项登记表](../../build/audit/stage2-20261216/registry-status.tsv)，空白栏表示没有该项证据。

首次联合检查期间本地容器环境中断，未完成的运行不计入通过结果。[已编译模块清单](../../build/audit/stage2-20261216/compiled.tsv) 中的 `ProductionSpawnOutcome` 与 `ProductionStartupDispatch` 仅计本次编译，未计入本阶段的联合审计。前者只给出了带两个前提的归约。


- **Buffer 合约。** `check_spec` 要求可读份额和 `legal_counts`。两路计数均小于容量，容量至多 32，故两次标记测试的真分支均矛盾。VST 证明保留原始 `data_at`，无需为 `__exit` 编造可返回的外部规格。写操作另需原有的所有权、槽位长度和 `buffer_ok`。入队需剩余容量和该路配额、可读的合法首字符。出队在空路返回 false，在非空路按路取首项并保持其他项次序。正常移位先保存私有 `remaining`，写标记，移动槽位，最后提交计数。
- **中断片段。** `interrupted_shift_marker` 的前提是原计数字、一次选中路的 32 写入及随后仅在偏移至少 16 处的槽位写入前缀。即使中断发生在一次任务复制内部，计数标记仍在。后继进程从共享映射导入带标记的图像并进入链接的 check、get 或 put 时，存在该进程连续执行至 `_exit(1)` 的调度，产生 `Exited Int.one`、等待状态 256 和 `exit_semantics` 的 SEM_UNDO 效果。`BufferInterruptedView.imported_interrupted_shift_exits` 进一步要求中断点导出的共享字节仍为当前映射，映射长度至少 12 且调用方相应区域可写。它从这些条件推出刷新后的标记读取。该存在性结论不保证任意对端交错的进展或全局清理。
- **审计边界。** 每层递归复核依赖闭包，按该层登记的目标逐条执行 `Print Assumptions`。七项[白名单](../vst/axioms.txt) SHA-256 为 `81bcbc9ac07ee0481a9afe57d24d02ad9dba762183b2bfd60e98ecf775724a8c`。层内目标通过不表示整个仓库所有定理都已逐条审计。旧 HEAD 的六条 Buffer 定理与历史 `ProductionAssertion` 两条引理已另外审计，只作历史记录。

## 中断复现与回归

原调度在容量 2、两路各一项时使 CA1 在复制 B2 后被 SIGKILL。此时槽位为 `[B2, B2]`。父提交和 HEAD 的计数仍为 `1/1`，验收版为 `32/1`。三者均不满足正常 `buffer_ok`。SEM_UNDO 使互斥量从 0 回到 1，未回滚共享写入。EMPTY 保持 0，两路配额 0/0，READY 2/2，随后 CA2 消耗一个 A 许可。原钩子写死了计数文本，表中使用[实际读数和等待结果](../../build/audit/stage2-20261216/native/README.md)。

| 版本 | CA2 默认配置 | CA2 开启额外断言 |
|---|---|---|
| 父提交 | SIGABRT | SIGABRT |
| HEAD | 误作关闭空路，返回 0 | SIGABRT |
| 验收工作树 | 退出 1 | 退出 1 |

只在 `index >= total` 时返回 false 不充分，可能误报空路，也无法保护搜索前的调试检查和生产者。验收版在读槽位前拒绝继续，父进程在复现中回收五名子进程，删除 IPC、解除映射、关闭文件并返回 1。该路径执行失败关闭，没有修复或继续使用受损队列。

[最终回归](../../build/audit/stage2-20261216/canonical-final.log) 通过 9 个边界、15 个拒绝、1,000 轮随机（种子 20261208）、5 个故障、ASan/UBSan 的 9 个边界、15 个拒绝和 30 轮随机。三项队列的[独立中断测试](../../tests/interrupted_buffer.sh) 在两次移位间中断，16 种后续 get/put、A/B 和构建组合均以 1 退出，互斥量恢复，缓冲区字节不变。[生产二进制和两份测试二进制摘要](../../build/audit/stage2-20261216/canonical-final/binaries.sha256) 已保存。以上为特定调度的原生观察。

## 复现

在已挂载仓库的 `semflow-proof-lab` 容器内从 `/repo` 运行。联合入口 `make prove-stage2` 覆盖表中四组目标。每个分层入口均可单独调用，默认从快照重新编译。日志、源码和对象摘要在命令打印的 `build/proof/<运行目录>/source/` 内。

```sh
cd /repo
export COMPCERT_ROOT=/opt/semflow/CompCert-3.15
export VST_ROOT=/opt/semflow/VST-2.15
make prove-stage2

# 按需单独复查其中一层
make prove-buffer-linked
make prove-buffer-interruption
make prove-buffer-execution
make prove-rejection
make prove-normal
make prove-linux
sh tests/interrupted_buffer.sh
make test stress fault-test sanitize
```

`prove-linux` 合并正常和非法输入目标。指定 `PROOF_RECHECK` 指向同层已有的 `source/` 可以复用对象，仍会重新生成 AST，比较源文件、依赖图和对象摘要，重新核对命题、内核和传递公理。本次联合复查命令为 `make prove-stage2 PROOF_RECHECK=build/proof-dev/stage2/frozen-stage2`，依赖本机冻结目录。仅有源码时使用上面的无缓存命令。完整验收入口现为 `make prove-full`。

## 开放义务

[故障归约](../vst/ProductionSpawnOutcome.v) 仍要求 `spawn_failure_obligation ProductionMonitor.points false`（部分创建后进入非空表中止）和 `spawn_failure_obligation ProductionMonitor.points true`（完成创建后的检查点）。本阶段未开始证明这两项。[完整故障规格](../vst/ProductionComposition.v) 仍要求同一允许故障执行全程安全、返回时非零且输入不变，清理可用时还须最终返回并释放资源。未证明 `semflow_recoverable_failure_safety ProductionMonitor.linux`。
