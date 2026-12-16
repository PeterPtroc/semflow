# 复现形式化验证

`make` 只构建 C 命令行程序。证明工具依赖仅用于以下目标。

| 目标 | 验证内容 |
| --- | --- |
| `make prove` | [同步协议验证](../README.md)。检查容量、分类额度、FIFO、任务守恒、无死锁与弱公平调度下的终止。 |
| `make prove-abstract` | 重建参数化协议、输入规格、轨迹投影、信号量批次和短写字节前缀定理；`coqchk` 的允许公理集为空。 |
| `make prove-buffer` | 重建正式 `buffer.c` 的 Clight，检查六个 VST 函数体契约、分类投影及翻译单元内部函数组合。 |
| `make prove-source` | 重建六个生产翻译单元的 Clight，检查链接和调用签名、缓冲区 VSU、已实现的 VST 契约、记录解析与堆表更新、读行及词元处理片段、`read_input` 到解析循环的栈分配与初始化、干净 EOF 经公共清理回到 `fclose` 调用点、普通步唯一性与 IPC `SETALL` 初值。还检查 `mmap` 的申请和错误分支，以及成功回复经 `buffer_init`、日志计数清零、`semget`、`SETALL`、`ipc_create` 栈释放和 `run.semid` 写入到达实际 `run_children` 调用点的路径。对给定的成功 `fork` 回复列表，还检查创建阶段、父进程 PID 表和对应子进程的 `worker_run` 调用。也检查首次 `waitpid`、成功回收后到 `REAP` 调用，以及 `trace_event` 读取 `Run.semid` 并调用 `ipc_lock`。同一个 `semop` 调度回复确定实际批次、返回值、`errno` 和 `apply` 的重试或返回。等待和 IPC 适配器使用同一个外部状态类型并保留彼此的历史。 `ipc_lock` 与 `ipc_unlock` 的调度片段覆盖单项批次、重试和私有栈释放。成功锁获取与 `trace_locked` 的实际入口相连。日志计数的 acquire 回复、容量守卫及给定完整槽位时的 release 发布均已接入证明。其余片段覆盖 fork 后的私有 ID 快照、定时与常规文件写入片段，以及 `writev` 字节、`errno` 和文件令牌的对应。 |
| `make prove-stage2` | 联合检查正常执行、非法输入、缓冲区链接、执行与中断片段，见[阶段记录](STAGE2.md)。 |
| `make prove-full` | 保留原整程序入口。可恢复故障安全证明尚未完成，即使已实现的检查全部通过，仍返回非零。 |

运行日志和本轮源文件 SHA-256 保存在 `build/proof/` 的独立目录。源码检查比较 GCC 与 Clight 的应用层预处理内容，记录生成命令，并在核验完成后重查源码摘要。测试构建使用的 `DUALFLOW_BUFFER_CHECKS` 分支不在 VST 覆盖内。

## 工具版本

- 抽象证明使用 Coq **8.20.1** 的 `coqc` 和 `coqchk`。
- 源码部分在 Ubuntu **26.04 ARM64** 上使用 GCC **15.2.0**、glibc **2.43**、Coq **8.20.1**、Flocq **4.2.1**、CompCert **3.15**、VST **2.15**（提交 `5736832b383a4e882e82a4925b335dfc401e39c2`）。CompCert AST 生成器用 OCaml **4.14.2** 和 Menhir **20240715** 构建。Ubuntu 的 Coq 本身使用发行版的 OCaml。
- TLC 回归用 **1.8.0** 的 `tla2tools.jar` 和 Java **21**。本次 JAR 的 SHA-256 为 `28db9aefb82351b746c3d87cfab58a9c82ae704ebcc9ee7544b79e68462d6f1b`。

## 协议验证环境

在仓库根目录执行 `make prove`。准备 Python 3.10+、Make 和 Coq 8.20.1（含 `coqc`、`coqchk` 与标准库）即可。协议证明不依赖 GCC、CompCert、VST 或 Java。

本机缺少 `coqc` 或 `coqchk` 时，`make prove` 和 `make prove-abstract` 默认使用已有的 Docker 容器 `semflow-proof-lab`。如果当前 Docker 上下文为 `orbstack` 且服务未启动，脚本会先启动 OrbStack。脚本确认容器的 `/repo` 挂载了当前仓库后，会按需启动容器并运行证明。

脚本不会下载镜像或新建容器。其他机器可以直接安装 Coq 8.20.1。显式指定工具路径时，命令会使用指定的工具。

`make prove` 每次从独立快照编译七个基础模块、[协议证明](../Acceptance.v)和[命题检查](../rocq/AcceptanceChecks.v)。后者逐一核对五项性质对应的六条定理，分别检查无死锁与最终结束。内核检查不允许引入额外公理。源码变化、编译失败或审计失败都会使本次验证返回非零。

## 进阶工具链安装和运行

在独立 Ubuntu 26.04 ARM64 环境中安装构建工具。源码检查固定 GCC 15.2.0、glibc 2.43、AArch64 Linux 和默认生产选项 `-D_DEFAULT_SOURCE -Iinclude -O2 -std=c17 -Wall -Wextra -Wpedantic`。Clight 接收对应的 `-std=c18`，另启用规范化和按值结构体参数。只在生成 `main.c` 的 Clight 时屏蔽 glibc 暴露的、程序未使用的 AArch64 信号帧和 ucontext 定义；生产编译不增加这两个宏。命令中 `$PWD` 须为可写的 SemFlow 仓库。

```sh
sudo apt-get update
sudo apt-get install build-essential python3 ca-certificates curl git opam m4 pkg-config \
    coq=8.20.1+dfsg-1build4 libcoq-flocq=4.2.1-1build5
make prove-abstract

semflow_repo=$PWD
semflow_tools=$PWD/build/toolchain
mkdir -p "$semflow_tools"
cd "$semflow_tools"
curl -fLO https://codeload.github.com/ocaml/ocaml/tar.gz/refs/tags/4.14.2
printf '%s\n' 'c2d706432f93ba85bd3383fa451d74543c32a4e84a1afaf3e8ace18f7f097b43  4.14.2' | sha256sum -c
tar -xf 4.14.2
cd ocaml-4.14.2
./configure --prefix="$semflow_tools/ocaml"
make -j3 world.opt
make install

export PATH="$semflow_tools/ocaml/bin:$PATH"
export OPAMROOT="$semflow_tools/opam"
opam init --bare -y
opam switch create semflow-tools ocaml-system.4.14.2 -y
opam install menhir.20240715 -y
eval "$(opam env --switch=semflow-tools --set-switch)"
export OCAMLPATH="$OPAMROOT/semflow-tools/lib"

cd "$semflow_tools"
curl -fLo CompCert-3.15.tar.gz https://codeload.github.com/AbsInt/CompCert/tar.gz/refs/tags/v3.15
printf '%s\n' '6baae8f69bdbf0192d02fae911207cbde73bb1ff6b9790b1e745be0bd9b2342a  CompCert-3.15.tar.gz' | sha256sum -c
tar -xf CompCert-3.15.tar.gz
cd CompCert-3.15
./configure -clightgen -ignore-coq-version -use-external-Flocq aarch64-linux
make depend
make -j3 clightgen

cd "$semflow_tools"
git clone --branch v2.15 --depth 1 https://github.com/PrincetonUniversity/VST.git VST-2.15
test "$(git -C VST-2.15 rev-parse HEAD)" = '5736832b383a4e882e82a4925b335dfc401e39c2'
make -C VST-2.15 -j3 vst COMPCERT=src_dir COMPCERT_SRC_DIR="$semflow_tools/CompCert-3.15" \
    ARCH=aarch64 BITSIZE=64 IGNORECOQVERSION=true

cd "$semflow_repo"
export COMPCERT_ROOT="$semflow_tools/CompCert-3.15"
export VST_ROOT="$semflow_tools/VST-2.15"
make prove-buffer
make prove-source
make prove-stage2
```

CompCert 和 VST 的版本名单列出了 Coq 8.20.0。上述构建使用实测的 8.20.1 补丁版本，关闭构建脚本的版本名单检查。证明入口固定 8.20.1，完整运行内核检查和依赖审计。若在容器内以 root 构建，`opam init` 需加 `--disable-sandboxing`，安装 apt 依赖时可直接执行 `apt-get`。

## 回归命令

```sh
make test
make stress ROUNDS=1000 SEED=20261208
make fault-test
make model
make verify TLA_JAR=/path/to/tla2tools.jar
make sanitize
make bench BASELINE=/path/to/c8ea342/shared_buffer
```

TLA+ 配置和 BFS 只检查各自明确列出的有限配置。任务书对应关系、证明范围和实测数据见 [正确性和验收覆盖](../../docs/correctness.md)。

[剩余证明义务与可复用定理](reuse.md)记录固定工具链中的模块、相关研究和兼容性实验。
