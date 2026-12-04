---
name: cut-62b1e40-deep-spikes-need-grh-quality
description: "Benchmark problem L_goldbach_cut_62b1e40368efaa6c32e172a5 (packet long-lag sum at most n/4608) reduces to an open large-values bound for the prime exponential sum on the packet mask; no quirk, no disproof (analysed 2026-12-04)"
metadata:
  node_type: memory
  type: project
  originSessionId: c57919ae-4090-4974-a7fb-86edfe79db06
  modified: 2026-12-04T08:03:15.967Z
---

`L_goldbach_cut_62b1e40368efaa6c32e172a5`: for large even n,
`2 * sum_{h in Icc (L^2+1) n} corr(n,h,high) * moment(n,h) <= n/4608`, where `high` is the
prime-log weight on p^3 > n, L = max 1 (Nat.log 2 n / 2), and `moment` is the cosine
coefficient of the mask {t not in arcs(q <= log2^2, radius log2^2/(q n)), packet kernel > 1/2}.
The `x11` wheel binder is unused.

Findings (2026-12-04, my analysis, not machine-checked):
- No quirk: the mask is measurable, the integrand bounded, odd lags vanish for n >= 8, and the
  statement is exactly "long-lag part of the masked energy of the high prime sum is o(n)-small".
- long = (masked energy of |S_high|^2) - short, and short is negligible, so the claim is
  equivalent to: integral over the mask of |S_high|^2 is at most about n/4608.
- Heuristically true (mass near q = 1, 2 just outside the arcs is about 3n/(pi^2 log2(n)^2),
  everything else smaller), so no disproof. The verified lower-bound trick (sum over all a mod
  prime q, as in `DeepArcSecondMomentFloor`) does not apply because the mask keeps only the
  few a in the doubling orbit.
- The missing piece is the "deep spikes" bound: mass of |S_high|^2 on mask minus windows
  (q <= log2^4) where |S_high|^2 > 2^(L/16) n (1+log n)^4. It needs control of S near a/q for
  q up to about n^0.48 restricted to a sparse set of numerators. Vaughan's bound has an
  n^(4/5) term (so cannot exclude spikes), the large sieve and sieve majorants cannot remove
  the major arcs, and Bombieri-Vinogradov or zero-density input stops near q = n^(5/12).
  GRH would suffice; unconditionally I believe it is open.

**Why:** runs gbn-P2, gbo13-P, gbx-P, gby-P, gbzf-62b all reached the same hole. In
`/Users/zaixi/.rsi-math/gb-exp/scratch/portfolio/gbzf-62b.json`, dag d1 has h1 (lag identity),
h2 (short part), h3 (mask ∩ windows, 406 KB body with inlined Siegel-Walfisz), h4 (moderate
values) proved and h5 (deep spikes) unsolved; its split leaves `_d1_h5_d1_h3` (pointwise
bound outside q <= n^(1/3) arcs) and `_d1_h5_d1_h4` (packing bound for the bands) unsolved.
The library's `Conjectures/Goldbach/PacketSpikesFromLateLevels.lean` is the same reduction
with the "late levels" hypothesis left open.

Second pass (2026-12-04, worker gbzf-62b-w0 on `_d1_h5`, same conclusion):
- `_d1_h5` is the catalogue's open target `L-goldbach-packet-deep-late-levels` (also
  `-deep-spike-energy`, `-deep-weak-levels`) in `research/gaps.json`, track `minor-truncation`;
  `Conjectures/Goldbach/PacketDeepLateLevels.lean` does not exist and
  https://www.goldbach.tech/verified-imports.json had no late-level or deep-spike module.
- The open range is narrower than L/16: `Conjectures/Cuts/Cute75ea78a1dbd4df8f2693677.lean`
  reduces the late levels to height bins `L/4 < j`, `y < 4 n^2` (mask area pays for the rest).
- Partial verified inputs for those bins exist but only for a Type II model sum and only for
  `0.2601 L < j`, `y < n^1.601`: `Conjectures/Cuts/Task9d7ebeec1c1fcebc900d68f7` (319 KB),
  `Task683c4164bdae18eeca65d66e` (1.1 MB), `Taskdee83681f78c3c5770bfee04` (1.1 MB),
  `Task20309af3e791a34eee456cdb` (1.0 MB). Together they exceed the 2 MiB single-file limit,
  so inlining is ruled out even if the assembly were complete.

**How to apply:** if assigned this problem again, do not redo the analysis or hunt for a
trick; report unsolved unless a verified module proving the late-level or deep-spike bound
has appeared (search `Conjectures/Goldbach/Packet*` and the public index). The forge format
only admits `import Mathlib`, so such a module would have to be inlined next to the ~450 KB
of proved bodies inside the 2 MiB limit.
Related: [[cut-396efec-is-hardy-littlewood-strength]], [[cut-264b304-is-beyond-literature]].
