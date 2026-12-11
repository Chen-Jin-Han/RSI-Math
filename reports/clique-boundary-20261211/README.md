# Version-specific counterexample: clique boundary in Lemma 1

In [arXiv:2601.01869v1](https://arxiv.org/html/2601.01869v1), *Exact Clique
Number Manipulation via Edge Interdiction* (2026), Lemma 1's literal conclusion
excludes a residual subclique of size **at least** p. The displayed constraints
permit a clique of size exactly p. This submission records that finite boundary
counterexample for review, provisionally classified as a likely typo. It does
not refute the intended bound omega <= p or the algorithm.

Source location: section 3.3, equations (5)-(8), Lemma 1, PDF page 9. The relevant
quoted conclusion is: “Then, there exists no subclique” with the mathematical
condition |C'| >= p. The proof instead considers size p+1.

## Witness and source mapping

Let the original graph and maximal clique C be K3 on {0,1,2}. Delete only edge
{0,1}, and set p=2. Each permutation orients an edge from lower to higher rank.
Set z(u)=0 exactly when u has a deleted outgoing edge; otherwise set z(u)=1.
For every one of the six permutations, exactly one endpoint of {0,1} has z=0,
and the other two vertices have z=1. Equations (5)-(8) all hold. The residual
edge {0,2} is a clique of size 2, contradicting the literal >=p conclusion.

Fin n represents all vertices of the original complete clique, so every
distinct pair is an original edge; the original graph may be that clique
itself. Every bijective rank map represents one permutation. Formulation A
uses integer binary x/z, while independently authored B uses Boolean x and
Fin 2 for binary z. B independently found a second witness, K2 with no deleted
edges and p=2. A's K3 witness also satisfies the stronger natural restrictions
|C|>p, a genuine deletion, and maximality of the original clique.

## Evidence and limitations

- Two agents independently read and formalized the source; a third agent
  reviewed the original assumptions and independently enumerated the K3 case.
- The bridge proves parameterwise equivalence of the complete implication for
  every n, Boolean deletion map and integer p, lifting Boolean/Fin 2 data to
  integers. It transports and consumes the feasibility hypotheses. It does not
  claim a separate theorem equating the raw global A/B universal declarations
  with their different admissibility conventions.
- `kernel-verification.json` records actual local builds, source hashes, theorem
  types and axioms using the repository's unchanged Forge checker. No `sorry`,
  custom axiom, or `native_decide` is used.
- `recompute.py` checks all six orders and all 48 binary assignments. It verifies
  inequalities (5)-(8), the residual clique, and the same K3 witness as Lean.
- The recorded GitHub ID/title/Lean searches found no indexed prior Lean
  formalization; the checked DeepMind formal-papers-2026 path returned 404.
  Searches establish **no match found**, not worldwide novelty or absence of
  private, unindexed, differently named, or non-Lean work.
- arXiv currently lists v1 only. A later journal version exists,
  [DOI 10.1016/j.ejor.2026.07.036](https://doi.org/10.1016/j.ejor.2026.07.036).
  Its metadata/abstract were inspected; full text could not be retrieved.
  Whether it already fixes this boundary is **unknown**. Publisher production
  status “Corrected Proof” does not answer that mathematical question.
- The project L2 checklist is therefore **incomplete**. This is a Lean-checked
  statement about the specified preprint version, not a confirmed present-day
  error in the journal paper. Human expert review and author contact are also
  outstanding. No author contact has been performed.

## Reproduce

Use this repository's pinned Lean 4.33.1 and Mathlib dependencies/cache:

```text
python reports/clique-boundary-20261211/recompute.py
python reports/clique-boundary-20261211/verify.py
```

The verifier rebuilds the three modules serially, invalidates stale success
before starting, and checks exported theorem types and axiom lists. It does not
add an admission rule, modify Forge, or mark the whole paper audited.

Delivery note: validation ran on upstream `4e71b49`. The audit-only commits
use the existing fork baseline `dc3225c` because the available OAuth token
cannot push upstream workflow additions. The Lean project, dependencies,
`forge/leanrun.py` and `forge/library.py` are identical between those bases.
No workflow file is included or changed by this contribution.
