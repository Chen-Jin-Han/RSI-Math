---
name: cut-1b6c6ed-residual-is-open-sixth-moment
description: Cut 1b6c6ed hole d2_h4 (cutContrResidual ≤ C·N^ε·|A|^3 for deg P ≥ 4) is an open problem; preamble has a circular shortcut that must not be used
metadata:
  node_type: memory
  type: project
  originSessionId: ba18cbba-4cf4-4184-9662-7a31c6183ca4
  modified: 2026-12-04T07:58:01.362Z
---

Lemma `L_goldbach_cut_1b6c6edffd3d1aba902fcbe7_d2_h4` (assessed 2026-12-04): for every P ∈ ℤ[X] with natDegree ≥ 4 and every A ⊆ [1,N], the "residual" (six distinct inputs, no pair relation) part of the 3-fold additive energy of P(A) is ≤ C·N^ε·|A|^3.

- Not provable with available tools: this is the generic part of the p = 6 discrete-restriction / paucity problem for degree ≥ 4. Even P = X^4, A = [1,N] is at the level of the open N^(3+ε) sixth moment for biquadrates (literature has N^(3.5+ε) from Hua; paucity for three d-th powers only for d ≥ 33 by Browning–Heath-Brown, determinant method). Elementary methods give only |A|^4·N^ε.
- Not disprovable: the solution hypersurface has isolated singularities, so it has no 4-dimensional low-degree subvarieties; numerics for X^4, X^4+X, X^4−3X^2, X^5, X^6 on [1,160] show the residual is non-empty but far below N^3 (my reading: consistent with the conjecture, no quirk).
- Hazard: the checker preamble contains the parent `cutContrEnergyBound` with `sorry` for this very hole. The lemma follows from it in five lines (Residual ⊆ Energy), but the result depends on `sorryAx` and is circular. Verified with `#print axioms`.

**Why:** a future worker handed this hole (or siblings d2_h1..h3 of the same cut) should not re-derive the assessment or fall for the shortcut.

**How to apply:** report `unsolved` quickly unless new mathematics is supplied; never cite `cutContrEnergyBound` in a submission. Related: [[cut-396efec-is-hardy-littlewood-strength]], [[cut-264b304-is-beyond-literature]]. Environment note: `lake` is not on PATH in forge shells; use `export PATH="$HOME/.elan/bin:$PATH"` before `lake env lean`.
