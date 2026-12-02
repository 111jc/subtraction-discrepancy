# 累积减法博弈中平局规则所致收益差的精确上界

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741942`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741942) · [GitHub Release](https://github.com/111jc/subtraction-discrepancy/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

对任何非空正整数动作集 S，每个玩家的收益差至多为 min S−gcd S，并给出可达族和加法三元组首次分歧的参数范围。

## 复核结果与发表范围

复现 4,095 个非空步长集的四种约定。所有并列最优选择的独立检查覆盖 528,255 个动作集与堆大小组合。

v1.1 补入有限堆截断证明，涵盖无限动作集。与最终周期性稿共享模型，本稿的核心是收益差的界、取等与首次分歧。 [Bhagat 等的猜想与定义](https://arxiv.org/html/2510.24280v2)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[无限动作集的补证](source/ArbitraryMoves.lean) · [任意平局选择核验](source/check_all_ties.py) · [本版复核记录](source/复核记录.txt)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.1。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py subtraction-discrepancy
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
