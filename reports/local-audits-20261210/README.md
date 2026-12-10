# Three incremental local Lean audits (2026-12-10)

These are **bounded partial results**, not three completed paper audits. The
source papers were unclaimed and had no submission/report in the audit-desk
snapshot at selection time. Indexed searches found no existing Lean files by
their arXiv IDs. This is a documented search result, not a guarantee that no
prior formalization exists.

| Paper | Version / year | Delivered mathematical scope | Still pending |
| --- | --- | --- | --- |
| [Binary quadratic equations](https://arxiv.org/abs/2601.01079v2) | v2 / 2026 | Lemma 2's coordinate criterion; Theorems 1/2 given the source's invertible row transformation, with two distinct reconstructed roots | Reed-Muller identity; rank and construction of the row transformation; complexity and latency; tables and examples |
| [Zero forcing and linear systems](https://arxiv.org/abs/2208.09731v1) | v1 / 2022 | Lemma 3.1's forcing/residual linearity; single-update row enforcement used in Proposition 2.2 | Full forcing invariant; annihilation, uniqueness and reconstruction; core matrix and grid results; complexity |
| [Degenerate Gamma functions](https://arxiv.org/abs/2003.00398v1) | v1 / 2020 | Weighted reflection and recurrence of the explicit Gamma-product expression in equation (2.1) | Equality with the original integral; convergence and analytic continuation; poles/residues; integer, beta and contour formulas |

The Gamma results do **not** prove the named results for the original
integral-defined function. The integral-to-product bridge is a separate,
unproved obligation. Source pole exclusions remain explicit in the statements.

The binary-field statements cover arbitrary positive basis size, including
dimension one. The arbitrary-basis matrix specializes to the source power
basis via `coordinateMatrix_entry`. No existence of the supplied invertible
row transformation is assumed proved.

The zero-forcing implementation consumes a list from tail to head. For a
source chronological schedule `chron`, use `forcingRev A chron.reverse b`.
Additivity and scalar compatibility together validate linearity; the four
forcing/residual laws cover **one** original Lemma 3.1, not four paper claims.
The one-step calculation is not the full Proposition 2.2.

## Participation and provenance

- GitHub participant: `Chen-Jin-Han`.
- Claims: [2601.01079 / #1436](https://github.com/lizaixi01/paper-audit-desk/issues/1436),
  [2208.09731 / #1437](https://github.com/lizaixi01/paper-audit-desk/issues/1437),
  [2003.00398 / #1438](https://github.com/lizaixi01/paper-audit-desk/issues/1438).
- `manifest.json` records the base revision, source versions/hashes, selection
  evidence and the pending numbered-claim inventory.
- `formulation-a.json` and `formulation-b.json` preserve independently prepared
  proposals. The contexts did not see one another's proposals while drafting.
  They are separate AI contexts under one participant, not two human identities.
- `TwinStatements.lean` compares selected signatures adapted to shared
  definitions. Frozen proposals were uncompiled text. It compares coordinates,
  Gamma domain presentations and reflection/recurrence, and linearity laws
  versus existence of linear maps. It does not independently validate the
  shared definitions or certify every selected binary theorem's full A/B
  representation equivalence.
- `independent-review.md` records a fresh-context statement-fidelity review.
  Human review/freeze in the audit desk remains outstanding; no L2 finding or
  complete paper validation is claimed.

The delivered obligations were solved by direct agents. No DAG or prompt
optimization was used, and no efficiency advantage over direct agents is
claimed. These results stay in `lean/Research/` as incremental research
artifacts; they are not automatically admitted to Mathlib2.

## Reproduce

Use the repository's pinned Lean **4.33.1** and Mathlib **v4.33.1**, without
running `lake update`. The audit-desk's separate Lean workflow currently pins
a different version; no cross-version compatibility is claimed.

```powershell
# From the repository root; install elan/Python first as in project docs.
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$env:PYTHONUTF8 = '1'
Set-Location lean
lake exe cache get
Set-Location ..
python reports/local-audits-20261210/verify.py
python -m forge consistency
python -m unittest discover -s forge/tests -t .
```

The verifier serially compiles the four modules and queries declaration types
and transitive axiom dependencies with the existing `#forge_info` checker.
It rejects errors, warnings, absent declarations and axioms outside
`propext`, `Classical.choice`, and `Quot.sound`. `kernel-verification.json`
is the actual output, including source hashes and elaborated types.

The inherited Python suite on Windows ran 179 tests: 165 passed, 13 skipped,
one failed (`LeanSlotTests` expects two concurrent checks; Windows skips the
slot lock and observed five). This same failure was reproduced before these
changes. `python-tests.txt` retains the output. No test or admission code was
changed; upstream CI must still pass before merge.

## Next proof obligations

1. Extend the source inventory to examples, remarks and algorithms as they are
   taken up; the numbered inventory is not a full claim extraction.
2. Prove the zero-forcing invariant and then column annihilation/reconstruction.
3. Connect the Gamma integral to its product expression on the convergence
   strip before claiming results for the original function.
4. Prove the binary matrix's rank and construct the required row transformation;
   compare the full remaining independent A/B representations.
5. Seek the desk's independent participant review/freeze and port to its pinned
   Lean version before submitting through its `formalise` / `prove` flow.

Further verified units should be separate data PRs. Pending obligations remain
pending; a compiler success for these modules does not close them.
