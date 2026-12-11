# Independent A audit, 2026-12-11

Source: arXiv:2601.01869v1, Lemma 1, supplied local text lines 220-270.
Read CLAUDE.md, project-lessons/SKILL.md and AUDIT_STANDARD.md before auditing.
No other agent result read until A formalization/counterexample was complete and the parent explicitly authorized post-independent equivalence work.

## Source mapping

- Original clique C: the complete graph on `Fin n`; this includes all subsets C-prime through `Finset (Fin n)`.
- Every permutation of C: universal `r : Equiv.Perm (Fin n)`, interpreted as vertex-to-rank map.
- Outgoing neighbors: `Out n r u = univ.filter (r u < r v)`, exactly lower to higher rank.
- Blocked x=1 and retained x=0: integer function x, with binary/symmetry/zero diagonal checked explicitly in `Lemma1Statement`.
- Inequalities (5), (6), (7), (8): the four conjuncts in `Equations58`, retaining binary z even though the Lemma text explicitly lists (5)-(7).
- Residual subclique: `UnblockedClique` quantifies every distinct pair in the subset and demands x=0.
- Literal conclusion: every such subset has NOT p <= cardinality. Thus `>= p` is retained, not silently repaired to `> p`.
- Integer p is preserved as Int; cardinality is cast to Int.

## Counterexample

C is K3; p=2; block only edge {0,1}. For each of the six permutations, z is 0 exactly at the earlier endpoint of the blocked edge, and 1 at the other two vertices. All (5)-(8) hold, sum z=2. Residual subset {0,2} is an unblocked clique of cardinality 2 >= p.

This concerns the literal v1 statement. Its proof instead targets a clique of size p+1; the surrounding formulation targets clique number at most p. The concrete counterexample is consistent with that intended at-most-p bound. A separate proof-text issue is that merely making a residual clique consecutive does not guarantee no later blocked outgoing edges; placing it last repairs that step. No broader algorithmic invalidity is established.

## Kernel records

`Lemma1A.lean` compiled successfully using Lean 4.33.1 via
`lake env lean Research/Counterexamples20261211/FormulationA.lean` from the repository lean directory (historical first-run command normalized for portability).
`#print axioms all_permutations` and `#print axioms lemma1_false` each printed only `[propext, Classical.choice, Quot.sound]`.

`recompute.py` independently enumerates all six permutations and all four displayed conditions; run succeeded with each z-sum 2.

`Equivalence.lean` is a self-contained integration check, copying the completed A and B formalizations after independence ended. Its pointwise constraint iff, all-orders existential premise iff and full parameterwise mathematical implication iff compiled successfully, each with only the same allowed axioms. `EquivalenceForRoot.lean` contains only the bridge body under namespace `AuditEquivalence` with imports of the final planned modules. The bridge explicitly consumes/forwards each hypothesis. It is not a proof made from two independent refutations. It proves complete parameterwise equivalence on Boolean x versus its integer lift; it does not directly assert equivalence between the differently packaged raw global propositions with their separate admissibility conventions.

Version/publisher/errata status is being checked by the parent; no latest-version or publisher claim is made by A. No public action taken.
