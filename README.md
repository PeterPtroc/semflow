# SemFlow

SemFlow 是 Linux 多进程生产者–消费者实验。A、B 两类进程共享一个容量为 `K` 的缓冲区，每类最多占 `K−1` 格，并按本类任务的放入顺序取出。

## 构建与运行

在 Ubuntu 26.04 LTS 上使用 GCC 和 GNU Make。

```sh
make
./shared_buffer input.txt output.csv
```

`input.txt` 是任务书样例。第一条非空记录是 `CONFIG K PA PB CA CB`，之后可交错写入 `DELAY actor start_delay work_delay` 和 `TASK id type producer value`。

`K` 为 2–32，四组进程数各为 1–8，任务数为 0–100。延迟为 0–3000 毫秒，默认 0，同一进程以最后一条 `DELAY` 为准。任务 ID 为全局唯一的正整数，`value` 为 −1000 到 1000 的整数。

父进程回收子进程后统一写出 `seq,event,actor,pid,id,type,na,nb,value` 九列 CSV。`DONE` 的结果为 `2 * value + 1`。输出须为独立的普通文件，已有内容会被覆盖。成功返回 `0`，失败返回非零并写入标准错误。

## 自测

| 命令 | 用途 |
| --- | --- |
| `python3 tests/validate.py input.txt output.csv` | 重放一次 CSV |
| `make test` | 运行边界与非法输入用例 |
| `make stress ROUNDS=1000 SEED=20261208` | 运行可复现的随机压力测试 |
| `make fault-test` / `make sanitize` | 运行故障注入 / ASan 与 UBSan |
| `make model` / `make verify TLA_JAR=/path/to/tla2tools.jar` | 检查协议模型，后者加跑 TLC |
| `make prove-abstract` | 检查 Coq 参数化协议和局部轨迹定理 |
| `make prove-buffer` / `make prove-source` | 检查缓冲区契约，或重建全部 Clight 翻译单元并检查局部源码证明与进程语义片段 |
| `make prove` | 源码级端到端验收入口，剩余证明义务会使其返回非零 |
| `make bench` | 测量 100 个零延迟任务的端到端中位耗时与 P95 |

测试使用 Python 3.10+，TLC 另需 Java 和 `tla2tools.jar`。

可用 `make bench BASELINE=/path/to/baseline/shared_buffer` 复测；[正确性文档](docs/correctness.md#实测结果)记录了最近一轮对照结果。

**形式化验证状态：PARTIALLY VERIFIED。** [正确性和验收覆盖](docs/correctness.md) · [证明工具链](verification/README.md)
