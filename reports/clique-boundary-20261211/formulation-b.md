# Independent blind B audit

Agent: /root/clique_b. Date: 2026-12-11 (Asia/Shanghai). I read the assigned
source and project/audit instructions, and did not inspect formulation A.

Source: local `2601.01869.txt`, assigned as arXiv:2601.01869v1.
SHA256: 240E90C5BD8D7ECAD032F669AD1B73EBEA1BB162C466C1E2E980657E0D974D1E.
Source locations use its text-file line numbers.

## Source statement and interpretation

Lines 120–134 define a simple undirected graph, a clique, and edge removal.
Lines 220–224 orient each complete-clique edge from its lower permutation
rank to its higher rank. Lines 230–244 give (5), (6), (7); line 246 gives
binary z in (8). The lemma references only (5)–(7), but surrounding text
makes z binary; the counterexample satisfies (8) as well.

Lines 260–261 say x_e=1 exactly for removed edges, fix an integer p,
and quantify `for every permutation ... there exists an assignment ... z`.
Its conclusion literally says there exists no subclique C'⊆C with |C'|≥p.
I read 'subclique' as a clique of the graph remaining after blocking, which
is the weaker and contextually intended reading (the proof explicitly uses
the remaining graph). The witness also refutes the original-graph reading.

`IndependentB.lean` maps these data as follows:

| Source | Independent B |
|---|---|
| vertices in the complete original clique | `Fin n` |
| blocked undirected edge | symmetric `x : Fin n → Fin n → Bool` |
| arbitrary permutation | `rank : Equiv.Perm (Fin n)` |
| outgoing neighborhood | `univ.filter (fun v => rank u < rank v)` |
| z binary | `z : Fin n → Fin 2`, cast to natural numbers |
| (5) | first conjunct of `constraints` |
| (6) | second conjunct of `constraints` |
| (7), integer p | final conjunct, natural sum cast to integers |
| residual clique | every distinct pair in finite S has `x u v = false` |
| literal conclusion | no S satisfying residualClique and `p ≤ S.card` |

Every finite original clique is representable by numbering its vertices;
the formulation does not impose maximality, a budget, or a relation between
p and n, none of which is stated in Lemma 1. Diagonal values of x are
irrelevant: rank inequalities and distinct-pair tests exclude loops.

## Counterexample and exact evidence

Take the complete graph on two vertices, p=2, and block no edge. In both
vertex orders set z=(1,1). Each (5) is 1+0≥1, each applicable (6) is
1+0≤1, and (7) is 2≤2. Both vertices remain a clique of size 2≥p.
This witness is nonempty, p is positive, and C has size at least two.

The Lean theorem `literalLemma_false` kernel-checks this refutation.
The first-run command, normalized to the final module path and run from lean/, is:

```powershell
lake env lean Research/Counterexamples20261211/FormulationB.lean
```

Successful first run: exit code 0; output:
`'IndependentB.literalLemma_false' depends on axioms: [propext, Classical.choice, Quot.sound]`.
No `sorry`, extra axiom, native_decide, or full Mathlib import is used.

Lean: 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
Mathlib git commit: 0df444a360eaa60ab8c11dca51a86af692955474.
RSI-Math assigned checkout commit: 4e71b493cab92ba5df04ecf4becb14cbfbfafc2d.

The shipped independent K3 recomputation is `recompute.py`; its results are
recorded in `recompute-output.json`.

## Limits and likely intended correction

The evidence establishes failure of the literal ≥p conclusion of the
assigned version, not a failure of the intended ≤p clique-number bound or
of the reported algorithm. The proof starts with a clique of size p+1
(line 267), matching the corrected conclusion 'no clique of size >p'.
The subsequent formulation also says the clique number does not exceed p.

There is a separate proof-exposition issue: merely placing the forbidden
clique consecutively does not force its vertices' z values to one when
blocked edges go from those vertices to later outside vertices. Placing
the clique at the end of the order fixes that step. No claim of a second
theorem counterexample is made.

Finite enumeration is evidence, not a general theorem about the corrected
statement. This B task has not established equivalence with A, verified
latest arXiv/publisher versions or errata, obtained human confirmation, or
contacted authors. Those remaining AUDIT_STANDARD requirements must be
completed before any L2 or stronger classification. No public action was
taken. The initial independent work was performed privately; this note records that historical stage.
