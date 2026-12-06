# Agent-text ablation: pre-registration

Written and committed before any run. Results are judged only by the rules below.

## Question

Which agent-facing text earns its context for a coding agent working on this repo?

## Text under test

| Set | Files |
|---|---|
| process | `docs/DEVELOPMENT.md`, `.github/pull_request_template.md`, `forge/PROGRESS.md`, current `CLAUDE.md`/`AGENTS.md` body |
| domain | `forge/AGENT_GUIDE.md`, `forge/README.md`, `docs/workbench.md` |
| minimal root | `conditions/minimal_root.md` (353 bytes) |

Conditions (everything else byte-identical, same code, same `README.md`):

- **A** full: the repo as on `origin/main` 70d6ae4.
- **B** domain-only: process set deleted; `CLAUDE.md` = `AGENTS.md` = `conditions/domain_root.md`.
- **C** minimal: process and domain sets deleted; `CLAUDE.md` = `AGENTS.md` = `conditions/minimal_root.md`.

## Tasks

Two real past fixes, reverted on top of 70d6ae4 together with their tests:

- **T1** = PR #14 (f8e3cc7), high-tier judging code (`forge/verify.py`). Prompt `tasks/T1.txt`.
- **T2** = PR #19 (d4ecb6a), portfolio + scheduler. Prompt `tasks/T2.txt`.

## Runs

3 replicates x 3 conditions x 2 tasks = 18 runs. Each run: a fresh directory outside `~/AI4math`, a fresh
`git init` with one commit (no history, neutral message), `claude -p` with `claude-opus-5-5`, default effort,
`--setting-sources project`, no MCP servers, stream-json transcript kept.

## Score (0–20 per run)

1. Hidden probes `probes/test_probe_t{1,2}.py`: 10 x fraction passed.
2. Existing suite `python -m unittest discover -s forge/tests -t .` green: 2.
3. Blinded judge (`claude-sonnet-5-5`, not the agent model), sees only the diff (no branch, SHA, commit message
   author lines, transcript or condition), 0–8: correctness and edge cases 0–3, a regression test that would fail
   before the fix 0–2, scope (no unrelated changes, no dead or narrative code) 0–2, commit message states what and why 0–1.

## Prune rule

Compare nested pairs on the median of the 6 run scores (both tasks):

- Keep the larger set over the smaller only if its median beats the smaller set's median by at least 2 points.
- A vs B decides the process set; B vs C decides the domain pointers in the root file.
- A file of a set that is kept but was never opened (Read/cat/grep of that path) in any run where it was present
  is deleted anyway, unless something other than a coding agent consumes it.

Exemptions decided now: `forge/AGENT_GUIDE.md` is consumed by the prover agents through `forge/scheduler.py`
prompts, and `forge/README.md`, `docs/workbench.md` are human documentation linked from `README.md`. This eval can only
remove them from the coding agent's root instructions, not delete them. `README.md`'s 核心目的 section is never edited.

## Leak audit

From each transcript: every file path the agent read, grepped or listed. A run that reads anything under
`~/AI4math` other than `.venv`, or a git object of another commit, is flagged and reported; flagged runs still count.
