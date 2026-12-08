# DualFlow

DualFlow 让 A、B 两类 Linux 生产者和消费者共用一个容量为 `K` 的缓冲区。每类最多占 `K−1` 格，按该类任务的实际放入顺序取出。

## 构建与运行

在 Ubuntu 26.04 LTS 上使用 GCC 和 GNU Make。

```sh
make
./shared_buffer input.txt output.csv
```

`input.txt` 是任务书样例。第一条非空记录是 `CONFIG K PA PB CA CB`，之后可交错写入 `DELAY actor start_delay work_delay` 和 `TASK id type producer value`。

`K` 为 2–32，四组进程数各为 1–8，任务数为 0–100。延迟为 0–3000 毫秒，默认 0，同一进程以最后一条 `DELAY` 为准。任务 ID 为全局唯一的正整数，`value` 为 −1000 到 1000 的整数。

输出是 `seq,event,actor,pid,id,type,na,nb,value` 九列 CSV，`DONE` 的结果为 `2 * value + 1`。输出路径指向普通文件，已有内容会被覆盖。输入与输出须指向不同文件。成功返回 `0`，失败返回非零并写入标准错误。

## 验证

| 命令 | 用途 |
| --- | --- |
| `python3 tests/validate.py input.txt output.csv` | 重放一次运行的 CSV，检查任务、容量、FIFO 和进程回收 |
| `make test` | 运行边界、非法输入和轨迹对照用例 |
| `make stress ROUNDS=1000 SEED=20261208` | 运行可复现的随机和变形测试 |
| `make fault-test` / `make sanitize` | 运行故障注入 / ASan 与 UBSan 回归 |
| `make model` / `make verify TLA_JAR=/path/to/tla2tools.jar` | 运行 Python 状态空间搜索 / Python 与 TLC 检查 |
| `make debug` / `make clean` | 生成调试版本 / 清理可执行文件和 `build/` |

测试使用 Python 3.10+，TLC 另需 Java 和 `tla2tools.jar`。

[同步协议与正确性](docs/correctness.md) · [模型配置与检查结果](verification/README.md)
