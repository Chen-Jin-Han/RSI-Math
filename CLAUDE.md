# AI-formal-verification

- 开始任何论文审计或证明实验之前，先读 `.claude/skills/project-lessons/SKILL.md`（过去的真实结果与教训）。先让直接 Agent 试，它做不到时才用本项目的流水线。
- 测试：`python -m unittest discover -s forge/tests -t .`
- `python scripts/risk_tier.py` 报 high 的路径是判定代码：这里的 bug 会把假证明、假提升记成成功。改它时先写一个修好前失败、修好后通过的测试。
- 声称"变好了"要给真实运行的结果；单次运行差一两题不算变好。
- 不合并中、高风险 PR，不 force-push `main`，不绕过失败的 CI：`main` 还没有分支保护，没有检查能拦住这些。
