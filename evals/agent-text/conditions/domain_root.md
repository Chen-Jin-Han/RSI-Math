# RSI Math

- 测试：`python -m unittest discover -s forge/tests -t .`
- `python scripts/risk_tier.py` 报 high 的路径是判定代码：这里的 bug 会把假证明、假提升记成成功。改它时先写一个修好前失败、修好后通过的测试。
- 声称"变好了"要给真实运行的结果；单次运行差一两题不算变好。
- 领域说明：`forge/README.md`（设计与局限）、`forge/AGENT_GUIDE.md`（forge 命令和 Lean 提交格式）。
