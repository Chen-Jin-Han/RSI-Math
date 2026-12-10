# Independent statement-fidelity review

A fresh-context reviewer compared the three Lean modules with the supplied source extracts and two independently prepared formulation records. No mathematical blocker was found for the bounded scope below. This is a statement review; build and axiom-check evidence is recorded separately by the authors.

| Source | Covered scope | Limits |
| --- | --- | --- |
| arXiv:2601.01079v2 | Lemma 2 coordinate criterion; conditional Theorems 1 and 2, including two distinct reconstructed roots | Supplied invertible row transformation with explicit inserted-identity structure; no rank, transformation construction, complexity or latency result |
| arXiv:2003.00398v1 | Weighted reflection from Lemma 2.1 and recurrence from Theorem 2.2 for the explicit Gamma-product expression | No equality with the original integral, integral convergence, analytic continuation, meromorphicity, poles or residues |
| arXiv:2208.09731v1 | Lemma 3.1 linearity of the explicit update/residual maps; single-update row enforcement used in Proposition 2.2 | No full loop invariant, zero-forcing correctness, residual annihilation, reconstruction, core lifting or complexity result |

Binary statements quantify over every positive dimension and retain genuine invertibility of the supplied matrix. The transformed linear system is input data for reconstruction, not an assumed field root. The arbitrary-basis formulation specializes to the source power basis through `coordinateMatrix_entry`.

Gamma's simultaneous regularity assumptions at `s` and `s+1` retain the source recurrence exclusions. Its product expression is defined directly; this definition does not prove the integral-to-product identity in equation (2.1). The scope is therefore an algebraic component of the named source results.

`forcingRev` executes the tail of its input list before the head. A source chronological schedule corresponds to a reversed input list. The selected linearity result holds for arbitrary lists, but extending it to the algorithm's correctness requires matching this convention and proving the forcing invariant. Additivity and scalar compatibility jointly establish each linearity assertion: the four declarations for forcing and residual together cover one original Lemma 3.1, rather than four independent source claims. The single-update row theorem is only part of Proposition 2.2.

`TwinStatements.lean` adapts selected A/B signatures to the shared module definitions. The frozen formulations were initially uncompiled proposals. Binary's two adapted coordinate signatures are definitionally identical; Gamma's comparison transports equivalent domain predicates; zero forcing's comparison transports combined additive/scalar laws to and from existence of linear maps. These equivalence proofs use their implication premises rather than separately proving both paper statements. They compare adapted statement content, not independently implemented definitions.

None of these results constitutes verification of an entire paper. The formulation participants and reviewer are separate agent contexts, not asserted to be distinct people or GitHub identities.

## Final artifact check

The final source changes narrow Mathlib imports; they preserve the reviewed definitions, statements and proof bodies. The reviewer inspected the final import lists and the author-produced `kernel-verification.json`, and independently checked that its four source hashes match the current files. The author evidence reports a successful Lean 4.33.1 run for all four modules, with no errors or warnings, and 18 checked declarations whose transitive axioms are confined to `propext`, `Classical.choice`, and `Quot.sound`. This count includes supporting statements and six adapted-signature equivalence/helper declarations; it is not a count of original paper claims. The reviewer did not run Lean independently.

| Proof source | SHA256 |
| --- | --- |
| `BinaryQuadratic.lean` | `fd4d38be97180e0402f0476756cad3e0c93d89bf0a153dc9c3e9e56dd586c319` |
| `Gamma.lean` | `135cfb4353646d8e6bd598b766b11affa7dd0987b3724f8a33c306b191dde08c` |
| `ZeroForcing.lean` | `9ad8deaa1e1c23945c1fd97ab84586f31daaf62eeb24013b3c05b830c0020ad4` |
| `TwinStatements.lean` | `a1106bd6120371eb0fe1e027cb7898c217499e3525dd9ea21c17871d5ee5eb57` |

The verifier now invalidates any previous success report when a new run starts and rejects warnings during the declaration-query stage. The static review is ready for the explicitly bounded partial-result delivery described above.
