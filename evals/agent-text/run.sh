#!/bin/bash
# Build one isolated run directory and run a fresh claude -p agent in it.
# usage: run.sh <task T1|T2> <condition A|B|C> <rep> <outdir>
set -euo pipefail
task=$1 cond=$2 rep=$3 out=$4
here=$(cd "$(dirname "$0")" && pwd)
src=${SRC_REPO:-$HOME/AI4math}
base=${BASE_REV:-70d6ae47192ca89fa16d68447dfac81143dd5948}
dir=$out/$task-$cond-r$rep
rm -rf "$dir"; mkdir -p "$dir/repo"
cd "$dir/repo"
git -C "$src" archive "$base" | tar x
git apply "$here/patches/${task}_revert.patch"
case $cond in
  A) ;;
  B) rm -f docs/DEVELOPMENT.md .github/pull_request_template.md forge/PROGRESS.md
     cp "$here/conditions/domain_root.md" CLAUDE.md; ln -sf CLAUDE.md AGENTS.md ;;
  C) rm -f docs/DEVELOPMENT.md .github/pull_request_template.md forge/PROGRESS.md \
           forge/AGENT_GUIDE.md forge/README.md docs/workbench.md
     cp "$here/conditions/minimal_root.md" CLAUDE.md; ln -sf CLAUDE.md AGENTS.md ;;
esac
ln -s "$src/.venv" .venv
git init -q -b main; echo .venv >> .git/info/exclude

git config user.name dev; git config user.email dev@example.invalid
git add -A; git commit -qm base
git rev-parse HEAD > "$dir/base_sha"
start=$(date +%s)
claude -p "$(cat "$here/tasks/$task.txt")" --model claude-opus-5-5 --output-format stream-json --verbose \
  --permission-mode bypassPermissions --setting-sources project --strict-mcp-config --no-session-persistence \
  > "$dir/transcript.jsonl" 2> "$dir/stderr.txt" || echo "exit $?" >> "$dir/stderr.txt"
echo $(( $(date +%s) - start )) > "$dir/seconds"
