# AI-formal-verification

**用 Lean 4 检查论文里的数学对不对。每条结论都由 Lean 内核判定，不靠 AI 自己说。**

方向与路线图见 [ROADMAP.md](ROADMAP.md)；给 AI agent 的入口见 [AGENTS.md](AGENTS.md)。

> 早期开发中。接口、目录和数据格式随时可能变。改动通过 PR 进入 `main`，流程见 [docs/DEVELOPMENT.md](docs/DEVELOPMENT.md)。
> 项目曾叫 RSI Math（2026-11-16 至 12-07）。命令行和内部代码仍叫 `forge`（流水线的内部名）。

## 一句话说明（给不做数学的人）

一篇论文里有几十条“定理”，审稿人很少逐条验算，写错了可能多年没人发现。
我们让 AI 把每条结论翻译成计算机能检查的语言（Lean 4），再让计算机一步步核对：
对的放进定理库以后直接复用，错的给出反例。最后得到一份“体检报告”。

## 目标（项目负责人原话，2026-12-07，不得改写）

用 lean4去审计中国所有的 Math Paper 和所有能用 lean 验证的 computer science Paper。

### 原则（原话）

1. 只有当比直接用 Agent 进行 lean4 验证更有效、高效或能解决原 Agent 无法解决问题时才使用该项目。
2. 要做爸妈，领导，小白都能看懂的产品，做好可视化和按钮，要容易安装，容易接入使用。
3. Agent-Friendly，Agent 是第一公民。
4. 把正确的 Paper 加到 library 里，方便复用。
5. 如果有代码或文档导致效率变低或者准确性出现问题应及时清理和整理。
6. 将以前的成果和失败/教训总结为 memory / skill（不要 Agent 判断，而是总结之前的真实结果） 方便后续Agent 使用。

路线图、评测和工程决定都为这个目标服务；和它冲突的计划要改计划，不改目标。

## 现在能做什么

| | 现状 |
|---|---|
| 定理库 Mathlib2 | 1124 条定理（1007 证明、117 证伪）、160 条定义，全部由 Lean 内核检查并可整库重放 |
| 论文体检 | 早期 6 篇逐条证明，发现 1 处已发表的计算错误；19 篇 2026-11 arXiv 论文、199 条命题做了双人形式化；另 2 篇（1909.06982、2606.19046）完整体检，后者发现 3 处论文问题（尚未联系作者确认；报告在负责人本机，未入库） |
| 和“直接用 Agent”比 | 有赢有输，见 [经验与教训](.claude/skills/project-lessons/SKILL.md)：难题上引理拆解能解出直接证明解不出的题，简单题上直接证明更省 |

所有数字都是自测，细节和局限见 [forge/README.md](forge/README.md)。

## 安装（macOS / Linux）

需要：Git、Python 3.11+、约 10 GB 磁盘。

```bash
# 1. 安装 Lean 的版本管理器 elan
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
```

装完重开终端，或者运行 `source ~/.elan/env`，让 `lake` 命令生效。

```bash
# 2. 取代码
git clone https://github.com/dabuliudi/RSI-Math.git && cd RSI-Math
```

```bash
# 3. 下载 Mathlib 预编译缓存（约 5 GB），编译本项目的库
cd lean && lake exe cache get && lake build Forge Mathlib2 && cd ..
```

```bash
# 4. 确认装好：能看到定理数量即可
./forge.sh status
```

Windows 用 `forge.cmd` 代替 `./forge.sh`，步骤见 [forge/WINDOWS.md](forge/WINDOWS.md)。

## 常用命令

| 命令 | 作用 |
|---|---|
| `./forge.sh status` | 库和任务队列的概况 |
| `./forge.sh search "关键词"` | 在库里找定理 |
| `./forge.sh propose --name 名字 --statement "命题"` | 提一个新命题（自动分诊，合格的进队列） |
| `./forge.sh run --run 名字 --workers 3` | 让 Codex 清队列（需要本机装好并登录 Codex） |
| `./forge.sh audit --replay` | 用 Lean 内核把整个库从头检查一遍 |
| `./forge.sh regress` | 跑事故回归集 |
| `./forge.sh desk tasks` | 论文审计台上没人审过的论文，按引用数排（知名论文优先） |
| `./forge.sh desk claim` | 在审计台领最知名的一篇（也可以 `desk claim 2611.07141` 指定一篇） |
| `./forge.sh audit-papers desk --run 名字` | 从审计台领没人审过的论文（先做自己领着的，每人同时最多 3 篇），用 Lean 体检 |

## 和论文审计台的分工

[论文审计台](https://lizaixi01.github.io/paper-audit-desk/)（仓库 [lizaixi01/paper-audit-desk](https://github.com/lizaixi01/paper-audit-desk)）是 AI 数学论文审计的入口：论文池、推荐论文、领取、提交、计分、展示和定理库浏览都在那里。

本仓库只做 Lean：从审计台领论文，两个 agent 独立形式化、内核判定两版是否等价、证明或证伪，结果进 Mathlib2。审计台维护者用审计台仓库里的 `tools/export_from_forge.py`（体检结果）和 `tools/export_library.py`（定理库）导出到站点。

- 想推荐论文：在审计台开标题为 `add <arXiv 编号>` 的 issue，不要往本仓库加。
- 领取走审计台的机器人（`claim <编号>` issue），规则和参与者一样：每人同时最多 3 篇，24 小时没交就释放。
- 审计结论的分级、证据要求和公开规则以审计台的 [审计标准](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md) 为准：只有满足 L2（双人形式化、内核判定等价且用到前提、Lean 证伪、独立重算、排除形式化错误、核对最新版）才叫「确认」。

## 目录

```
forge/        流水线：分诊、入库、调度、评测、复核（Python）
lean/         Lean 工程；Mathlib2 库在 lean/Mathlib2/
forge/data/   任务队列、台账、评测集、运行记录
docs/         开发流程等文档
.claude/skills/project-lessons/  过去的真实结果与教训（agent 开跑前先读）
```

## 更多

- [forge/README.md](forge/README.md)：设计、每一轮实跑记录、已知局限
- [forge/AGENT_GUIDE.md](forge/AGENT_GUIDE.md)：给 AI agent 看的操作手册
- [forge/WINDOWS.md](forge/WINDOWS.md)：Windows 安装与两台电脑分工
