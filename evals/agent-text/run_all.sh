#!/bin/bash
# Launch every (task, condition, replicate) run in parallel.
out=${1:?outdir}; here=$(cd "$(dirname "$0")" && pwd)
for t in T1 T2; do for c in A B C; do for r in 1 2 3; do
  "$here/run.sh" $t $c $r "$out" > /dev/null 2>&1 &
  sleep 2
done; done; done
wait
echo all done
