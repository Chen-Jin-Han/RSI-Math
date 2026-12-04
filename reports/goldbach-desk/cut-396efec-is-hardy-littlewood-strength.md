---
name: cut-396efec-is-hardy-littlewood-strength
description: Benchmark problem L_goldbach_cut_396efec22160e2071837e2fc needs a Hardy-Littlewood-strength bound; no formalization quirk found (analysed 2026-12-04)
metadata:
  node_type: memory
  type: project
  originSessionId: 42f48174-0605-4595-994c-f4af1f39958d
  modified: 2026-12-04T08:02:56.207Z
---

`L_goldbach_cut_396efec22160e2071837e2fc` counts m in the middle third of even n with
m = p1*q1, n-m = p2*q2 (all prime), n^(2/5) < p2, p2*n^eps < p1 <= n^(1/2-delta),
and claims count <= (159/2000) * M(n), M(n) = |I| * phi(n)/n * prod_{p<=sqrt n, p∤n}(1-2/p).

Findings (2026-12-04, my analysis, not machine-checked):
- No quirk: the set is nonempty and of order n/log^2 n, M(n) > 0 for even n; the `have`
  binders in the signature are ordinary nondependent lets, so the statement is the substituted one.
- Heuristic limit of count/M is (e^(2*gamma)/4) * J with J <= (1/2)*(log 1.5)^2, i.e. <= 0.0652,
  below 0.0795. Numerics at n up to 4e6 give ratio about 0.04; re-run to n = 2e8
  (second session, same day) gives 0.038 rising slowly to 0.048. So it is true under
  Hardy-Littlewood and cannot be disproved.
- A proof needs an upper bound within a factor 1.22 of the conjectured asymptotic for a binary
  additive problem. A 2-dimensional Selberg bound is off by a factor of about 80; the trivial
  bound has no log^2 saving. Not reachable from Mathlib plus the two Farey modules.

- Decomposition d1 (circle method; analysed 2026-12-04 in run gbzf-396, my analysis): h1 (volume)
  and h2 (major arcs <= 9/100 scale, with an inlined Siegel-Walfisz development) are proved. The
  whole open core sits in `_d1_h3` (minor arcs <= 429/50000 * lateScale): since minor = count - major
  and major is about the Hardy-Littlewood term, h3 is exactly "count <= HL + 0.0086 scale", i.e. an
  upper bound within about 10% of the truth for p1*q1 + p2*q2 = n. No quirk in lateMajor, lateKernel
  or lateScale (arcs do not cover the period for large n, scale > 0 for even n, pairs nonempty).
  Not disprovable either: the minor-arc term is small for almost all n by Parseval. Its sub-splits
  `_d1_h3_d1_h1/h2` restate the same core; 27 attempts had failed before this one.

- Third pass (2026-12-04, run gbz-D-w3, my analysis): the statement is child 2 of `Cutdc5d5a…`
  (an AI budget split, not a step of a verified proof); the two suggested Farey-late modules are
  pure counting identities with no analytic input. The verified module
  `Conjectures.Goldbach.FareySemiprimeFactorRectangle` gives the L1 mean over even n of
  R(n)/V(n, n^(1/3)) = (e^gamma/3)^2 * w(a,b) * w(c,d), which matches the 0.0652 limit, so the
  bound holds for almost all even n and a disproof is ruled out; only the pointwise step is open.
  `ChenG3SwitchedUpper` (verified, constant 8) shows the best pointwise sieve tool in the repo
  loses a factor 4 or more, against the 1.22 allowed here.

**Why:** runs gbn13, gbo13 and gbz all stalled on the same hole (the prime-pair count in
progressions modulo p1*p2); the Mertens side is provable but does not help.

**How to apply:** if assigned this problem again, do not redo the decomposition; only a new
idea that avoids prime-pair counting would change the outcome. Report unsolved otherwise.
