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
| `./forge.sh pool add 2611.07141 --note "为什么值得审"` | 往论文池加一篇 arXiv 论文（编号或链接都行）。已在池里、本项目体检过、或 DeepMind formal-papers 已形式化的不收 |
| `./forge.sh pool list` | 看论文池（`--status queued` 只看还没体检的） |
| `./forge.sh pool tasks` | 看可以领的论文（没体检、没人领） |
| `./forge.sh pool claim` | 领下一篇来体检（也可以 `pool claim 2611.07141` 指定一篇）；`pool release 编号` 放弃 |
| `./forge.sh audit-papers pool --run 名字` | 体检论文池里还没体检、也没被别人领的论文 |

**领取**（照哥德巴赫台）：`pool claim` 在本仓库开一个标题为 `claim <编号>` 的 issue 登记，需要装好并登录 `gh`。每人同时最多 3 篇，24 小时没交就过期；同一篇多人领，最早开 issue 的人算数。体检完把 `forge/data/papers/<编号>.json` 开 PR 提交就算交了，PR 描述里写 `Closes #<领取 issue 号>`（忘了写，下次 `pool claim` 时也会自动关掉）。领取和 `pool tasks` 只看本地的论文池，别人新加的论文先 `git pull`。

**任何人都可以往论文池加论文：** 运行 `pool add` 后，把新增的 `forge/data/pool/<编号>.json` 开 PR 提交（属低风险，CI 通过即合）。一篇一个文件，两人同时加同一篇会在合并时冲突，不会重复做。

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
