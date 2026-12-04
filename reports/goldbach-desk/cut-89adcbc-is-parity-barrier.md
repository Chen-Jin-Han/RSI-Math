---
name: cut-89adcbc-is-parity-barrier
description: "Benchmark problem L_goldbach_cut_89adcbc1abd237fddab23d1d (semiprime+semiprime pairs, upper half window, <= 23/100 of volume) is true heuristically but needs a beyond-parity pointwise bound (analysed 2026-12-04)"
metadata:
  node_type: memory
  type: project
  originSessionId: a349e48c-9245-4dba-b611-8479628e848f
  modified: 2026-12-04T07:58:17.546Z
---

`L_goldbach_cut_89adcbc1abd237fddab23d1d` counts m in (n/2, 2n/3] with m = p*q and
n-m = r*s (all prime, least factors > n^(1/3)) and claims count <= (23/100) * V(n),
V(n) = |I| * phi(n)/n * prod_{p<=sqrt n, p∤n}(1-2/p). It is child 2 of the bridge
`Conjectures.Cuts.Cut2823e15a2ec61f8c52bf1780` (parent: full window <= 23/50).

Findings (2026-12-04, my analysis, not machine-checked unless noted):
- No quirk: V(n) > 0 for even n, the set is nonempty of order n/log^2 n, and the `have`
  binders are ordinary nondependent lets.
- Heuristic limit of count/V is (e^(2*gamma)/4) * (log 2)^2 / 2 = 0.1905 < 0.23.
  My numerics: ratio 0.135 at n=1e5, 0.157 at n=4e6, rising slowly. So it cannot be
  disproved, and the mean-refutation method of the `Refute*` files does not apply
  (the full-window constant 189/500 = 0.378 is below the mean 0.381, 23/50 is above it).
- A proof needs a pointwise upper bound within a factor 1.21 of the conjectured asymptotic
  for a binary additive problem with both summands of fixed parity. Sieve bounds lose a
  factor >= 2 (parity), in practice about 4 to 6.
- Earlier runs left drafts under
  `/Users/zaixi/.rsi-math/gb-exp/scratch/agents/gbyf-89a/goldbach-drafts/L_goldbach_cut_89adcbc1abd237fddab23d1d/gbyf-89a-w0/Cut89TemporaryCheck.lean`
  (630 KB, no `sorry` by grep; I did not recompile it). It states that the target is
  equivalent, up to constants, to a signed minor-arc sum bound, and that the sum of
  minor-arc norms is not O(model), so absolute-value circle-method bounds fail.

- Checked 2026-12-04 (run gbz-D-w2): the recommended imports
  `Conjectures.Goldbach.FareyLateFirstHitFactorSwitch` and `FareyLatePrimeSquareLoss` are
  purely combinatorial (a factor-switch identity and a `2*sqrt n` prime-square count), with
  no analytic upper bound. No verified module in `Conjectures/Cuts` bounds the
  both-semiprime count by a constant times V; `Taskb3d1bc1b78ae4a9632051af5` only shows the
  poorly separated pairs are <= V/1000. Best sieve route I can see (switching, level 1/2)
  is about 5x above the truth.

**Why:** runs gbf-89a, gbn, gbn13, gbo13, gbyf-89a and gbz-D all ended on the same hole.
Same situation as [[cut-396efec-is-hardy-littlewood-strength]].

**How to apply:** if assigned this problem (or its sibling child 1 / parent 23/50) again,
do not redo the heuristics or the circle-method reduction; report unsolved unless there
is a new idea giving signed cancellation on minor arcs.
