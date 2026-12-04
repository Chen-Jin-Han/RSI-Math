# 哥德巴赫研究台：D 对 P 实验（2026-11-29 → 12-04）

结论：12 道开放题两组都是 0；P 组证出 176 个子引理。5 道题只差最后一个子引理，但这些最后一步都是公开数学问题，所以这批题不再投入算力。完整说明见 RSI-Math PR #28 的「实验结果」一节，进展页见 `progress.html`（也发布在 https://claude.ai/artifact/RKK19BA4zfaQRYwSrikqN7）。

- 运行记录：`forge/data/runs/gb*.jsonl`（D 组的运行名以 `-D*` 结尾，P 组的以 `-P*` 结尾或以 `gbf*`/`gbyf*`/`gbzf*` 开头），以及 `forge/data/bench/runs/gb-*`。
- 题目集：`forge/data/bench/gb-*.jsonl`。
- `cut-*.md`：Fable 5.2 对 5 个卡点的分析（不是机器验证的结论）。原本是 Claude Code 自动记忆写下的笔记，搬到这里以免泄给后续运行。文献调研的结果和这些分析一致。
- portfolio 状态文件（约 90 MB）没有入库，在 `~/.rsi-math/gb-exp/scratch/portfolio/`。
