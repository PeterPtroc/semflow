# 有限状态验证

`DualFlow.tla` 将数组投影为两条分类 FIFO，分别建模原子申请、持锁提交和许可发布。`make model` 用独立的 Python BFS 检查安全不变量和非终止死锁，保留前驱以复现最短反例。BFS 还检查每一步迁移都使有界秩严格增加。TLC 在 `WF_vars(Progress)` 下检查任务最终完成、消费者退出和父进程回收，同时检查安全性质及死锁。

```sh
make verify TLA_JAR=/path/to/tla2tools.jar
python3 verification/tlc.py --jar /path/to/tla2tools.jar --config Zero.cfg
python3 verification/model.py --mutations-only
```

`make verify` 先运行 Python 检查，再调用 Java/TLC。TLC 日志写入 `build/tlc/`。

## 检查结果

以下是 Python 与 TLC 2.19（两个 worker）的一次运行结果。五个配置均通过，两种检查器的不同状态数逐项一致。

| 配置 | K | PA/PB/CA/CB | A/B 任务数 | 不同状态 | Python / TLC 耗时（秒） |
| --- | ---: | --- | --- | ---: | ---: |
| `DualFlow.cfg` | 2 | 1/1/1/1 | 2/1 | 1,042 | 0.06 / 1.52 |
| `K3Multi.cfg` | 3 | 2/1/2/1 | 3/1 | 42,537 | 1.87 / 7.02 |
| `OnlyA.cfg` | 3 | 1/1/1/1 | 2/0 | 459 | 0.01 / 1.54 |
| `OnlyB.cfg` | 2 | 1/1/1/2 | 0/2 | 1,056 | 0.03 / 1.35 |
| `Zero.cfg` | 2 | 1/1/2/1 | 0/0 | 199 | 0.01 / 1.01 |

| 变异 | 最短反例 |
| --- | --- |
| `quota_k` | 初态违反额度守恒。继续搜索可在 5 步内违反分类容量 |
| `non_fifo` | 8 步，从队列 `[7,5]` 先取出 `5` |
| `early_close` | 7 步，一名 A 生产者尚可生产时关闭 A 类 |
| `split` | 6 步，生产者持锁等待 A 额度，消费者无法取得锁，形成死锁 |

[同步协议与 C 实现的对应关系](../docs/correctness.md)
