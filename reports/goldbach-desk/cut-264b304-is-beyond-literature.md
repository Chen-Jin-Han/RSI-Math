---
name: cut-264b304-is-beyond-literature
description: "Benchmark problem L_goldbach_cut_264b3049e8c18745630a0681 (cubic values, near-equal Goldbach, N^(5/8+eps) exceptions) is stronger than the published theorem; no quirk found (analysed 2026-12-04)"
metadata:
  node_type: memory
  type: project
  originSessionId: 45a4618f-4571-43cb-9151-9160e84b3716
  modified: 2026-12-04T07:59:16.018Z
---

`L_goldbach_cut_264b3049e8c18745630a0681`: for every cubic P in Z[x] with positive leading
coefficient and 0 < eps <= 3/16, the n <= N with 2P(n) not a sum of two primes p, q with
|p-q|^3 <= (2P(n))^2 number at most C * N^(5/8+eps).

Findings (2026-12-04, my analysis, not machine-checked):
- No quirk: the counted set is a finite subset of Icc 1 N, the exponent is a real rpow, the
  constant is chosen before N, and the `have` binders are ordinary nondependent lets. It is the
  small-eps leaf of the split in `Conjectures/Cuts/Cut0eef72948c58534f60b37561.lean`, and by
  monotonicity in eps it carries the whole original claim.
- It cannot be disproved: there is no local obstruction for any centre m, so a counterexample
  would be infinitely many failures of a Goldbach-type statement.
- The exponent 5/8 comes from https://arxiv.org/abs/2611.09386 (Theorem 1, alpha_3 = 5/8).
  As summarised by a fetch of the arXiv HTML page, that theorem has no near-equal restriction
  on the primes and rests on a zero-free strip for Dirichlet L-functions, a minor-arc fourth
  moment over primes, and an eighth-moment bound over arbitrary subsets of cubic values.
  The benchmark adds the window |p-q| <= (2m)^(2/3), which that paper does not cover.

**Why:** runs gbf-264, gbyf-264 and gbzf-264 all reduced it to a short-interval prime number
theorem (proved by inlining about 1 MB of library code, half the 2 MiB limit) plus a
mean-square or minor-arc estimate over cubic values, which stayed unsolved after 33 attempts.
Their records are in `/Users/zaixi/.rsi-math/gb-exp/scratch/portfolio/gbzf-264.json`.

**How to apply:** if assigned this problem again, do not redo the reduction or hunt for a
trick; report unsolved unless the mean-square estimate itself becomes available as a verified
module. Note the forge-run format only admits `import Mathlib`, so even a verified module would
have to be inlined inside the 2 MiB limit alongside the ~1 MB already needed. Re-checked in a
fourth run (gbz-D, 2026-12-04): same conclusion, nothing new in the checkout for this cut.
Related: [[cut-396efec-is-hardy-littlewood-strength]].

Sub-lemma `..._d1_h2` (sum over `Icc T N` of `cubic264Deficit (P n) n ^ 2` at most
`C * N^(5/8+eps)`) IS the mean-square hole (worker gbzf-264-w0, 2026-12-04): deficit > 0 iff
Pair < 2*Mass - 6*card, i.e. the windowed pair sum drops below about 76% of its
Hardy-Littlewood size. Numerics for P = n^3, n <= 220 gave positive deficits only at
n = 16, 19, 26, 61, so no disproof either. The local checkout (2026-11-30) is older than the
public index https://www.goldbach.tech/verified-imports.json (6673 modules); newer files are
readable from the GitHub raw URL. Near misses there: `ChenSparseCubicTargets` (existential
delta, no window, over 2 MiB of dependencies) and `CubicSharedWindowResidueMass` (polylog
saving only). Research target `L-goldbach-cubic-balanced-goldbach-values` is `challenge_only`
and absent from the index.
