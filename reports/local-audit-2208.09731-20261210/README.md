# 2208.09731: first bounded local Lean results

Linearity of explicit forcing/residual updates and one-step row enforcement. Full forcing invariants, reconstruction, complexity, and whole-paper validation remain unproved.

Source: https://arxiv.org/abs/2208.09731v1. Claim: https://github.com/lizaixi01/paper-audit-desk/issues/1437.

The pinned Lean 4.33.1 / Mathlib v4.33.1 source was actually compiled, with declaration types and transitive axioms queried by the existing Forge checker. `evidence.json` contains the source hash, elaborated target types and standard axiom dependencies. This worktree contains a byte-identical copy on the same base; no separate worktree compilation is claimed.

[Full reproducible batch evidence and independent review](https://github.com/Chen-Jin-Han/RSI-Math/tree/7d6e4ad898d9cc72bd29d5442423a1898ee2c7df/reports/local-audits-20261210) includes independent proposals, selected signature-equivalence proofs, the verifier and its successful output. Separate AI contexts are not distinct GitHub participants; desk review/freeze is outstanding. No L2 finding is claimed.

To check this module from a fresh checkout, install the pinned toolchain, run `lake exe cache get` in `lean/`, then `lake env lean Research/LocalAudits20261210/ZeroForcing.lean`. For the full reproducible axiom/equivalence check, use the linked batch revision and its `verify.py`.

Selection-time desk checks found no claim/submission/report. ID-based indexed Lean searches and the corresponding DeepMind formal-papers directory found no prior formalization. Related-domain hits and the limits of these searches are documented in the batch; absence of indexed records does not guarantee no prior work.

The inherited Windows Python test suite still has its previously reproduced Lean-slot concurrency failure (165 pass, 13 skip, 1 fail). No test, checker, toolchain or CI is changed. Merge remains subject to upstream CI.

`forcingRev` consumes its list from tail to head; a source chronological schedule must be reversed. Additivity and scalar compatibility jointly express each linearity result; four laws cover one original Lemma 3.1. The single-update theorem is not all of Proposition 2.2.
