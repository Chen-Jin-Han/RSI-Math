# Independent review: arXiv:2601.01869v1, Lemma 1

Reviewer: fresh-context `clique_review` agent, 2026-12-11 Asia/Shanghai. Read repository CLAUDE.md, project-lessons skill and desk-docs/AUDIT_STANDARD.md before reviewing. Review was performed privately before this evidence submission. Repository HEAD read: `4e71b493cab92ba5df04ecf4becb14cbfbfafc2d`.

## Result and scope

The supplied K3 witness refutes the **literal v1 Lemma 1 conclusion excluding residual cliques of size >= p**. The same example does **not** refute the intended bound omega <= p, Definition 1, or the algorithms. The mismatch is an off-by-one statement issue, plausibly a typographical error: the proof assumes size p+1 and the surrounding formulation repeatedly promises at most p. Severity remains provisional; human review has not occurred.

No finding about the current journal text is established. A newer publication DOI 10.1016/j.ejor.2026.07.036 exists according to the parent task's version research; its full text is inaccessible in that research (Elsevier 429). This reviewer did not independently access publisher full text or establish latest arXiv-version status. AUDIT_STANDARD L2 must **not** be declared complete before version/errata review and the other remaining steps.

## Exact source mapping

Read the locally downloaded UTF-8 source from https://arxiv.org/html/2601.01869v1, whose SHA256 is recorded in the independent output. It identifies itself as arXiv:2601.01869v1, 05 January 2026. Relevant line positions:

- 193: EBCP parameter p is natural and target is omega <= p.
- 220-225: C is maximal in original graph; orientation is lower rank to higher rank, outgoing neighbors are in the original complete induced graph.
- 230-250: (5) z[u]+sum(outgoing x)>=1; (6) z[u]+x[u,v]<=1; (7) sum z<=p; (8) binary z.
- 260-261: x=1 denotes removed edges; Lemma conclusion excludes subcliques of size >=p. “Subclique” is interpreted in the residual graph, following the proof and surrounding discussion.
- 265-270: proof instead assumes a residual clique of size p+1.
- 292-293: formulation promises resulting clique number at most p.

The displayed lemma mentions (5)-(7) but the preceding text specifies binary variables and (8). Both Lean encodings retain the stronger binary restriction. The witness satisfies (8), so adding the natural hidden domain constraint cannot remove this counterexample.

## Independent recomputation

`independent_recompute.py` was authored directly from the original graph and displays above without using either earlier Python script. Standard-library Python 3.13.6 ran with exit code 0; see `execution_log.txt`, `recompute_output.json` and `recompute_stdout.txt`. JSON includes source/script hashes and every inequality's left-hand side.

Original graph G=C=K3 on 0,1,2; removed edge {0,1}; p=2. This is exactly A's witness, not B's smaller K2 witness. C is a nonempty maximal original clique, p is positive, p<|C|, and one actual edge is removed. Thus common objections about zero budget, singleton cliques, n=p, or no deletions do not apply.

All six vertex orders were checked against all eight binary assignments each (48 tests). The unique feasible assignments, indexed by vertices 0,1,2, are:

| Low-to-high order | z |
|---|---|
| 0,1,2 | 0,1,1 |
| 0,2,1 | 0,1,1 |
| 1,0,2 | 1,0,1 |
| 1,2,0 | 1,0,1 |
| 2,0,1 | 0,1,1 |
| 2,1,0 | 1,0,1 |

For every order, each (5) left-hand side is exactly 1, each (6) left-hand side is 0 or 1, and sum z=2. Removing {0,1} leaves edges {0,2} and {1,2}. The subclique {0,2} has cardinality 2>=p; all residual subsets were enumerated and the maximum clique size is 2.

## Formalization review and possible objections

Read `../a/Lemma1A.lean` and `../b/IndependentB.lean` directly. Both rank permutations orient the complete original clique exactly as the source does. A uses symmetric integer edge indicators with binary/zero diagonal conditions and binary integer z; B uses symmetric Bool edge indicators and Fin 2 z. A's universal residual-clique prohibition and B's negated existential are logically equivalent after encoding/normalization. Integer p is literal in Lemma 1 and the witness is natural as required in Definition 1.

B does not constrain the diagonal. This has no semantic effect because outgoing inequalities require strict rank and residual-clique adjacency excludes u=v; diagonal normalization is needed if proving equivalence to A's more constrained domain. Neither encoding explicitly says C is maximal in a larger G; every encoded complete clique may itself be the entire graph, and this witness takes G=C=K3, so maximality is satisfied. Both allow empty cliques/negative p globally, but the explicit disproof uses positive p and a two-vertex residual clique. “Subclique” need not be proper, and the witness is proper anyway. A redundant (9) maximal-clique lower bound would also hold here: one removed edge is exactly enough to reduce K3 to clique number at most 2.

The original proof's merely “consecutive” ordering does not guarantee all outgoing edges from a selected subclique stay inside that subclique. A selected vertex could have a blocked outgoing edge to a later outside vertex. This is repairable by placing the selected residual clique **last**, as a suffix. Then each selected vertex has only unblocked outgoing edges, (5) forces z>=1, binary z gives z=1, and (7) rules out a residual clique of size p+1. This proves the intended upper-bound implication and confirms the limited off-by-one scope. It does not prove the reverse characterization or all other claims in the paper.

## Trust and completion limits

- This independent recomputation is finite executable evidence. It trusts Python, machine arithmetic, filesystem source fidelity and this reviewer's translation. It is not a Lean theorem or human specialist signoff.
- Lean source review found `decide` rather than `native_decide` in A and ordinary proofs in B; no `sorry` or new `axiom` declarations were present in the reviewed files. This reviewer did not independently compile A/B; parent compilation must establish kernel acceptance and record versions/hashes. B's existing output reports only `[propext, Classical.choice, Quot.sound]` for `literalLemma_false`; that log was read, not independently regenerated by this reviewer.
- At review time, `../a/Equivalence.lean` had a pointwise `constraint_equivalence` for Bool/Fin2 lifts. This is useful but does not itself prove full universal proposition equivalence or demonstrate full statement-level hypothesis use. Parent task is still constructing equivalence separately. No completion claim is made here.
- Full L2 status requires actual A/B independence records, kernel disproof/axiom checks, full equivalence with genuine premise use, independent recomputation, source/hidden-condition review, and version/errata completion. Current journal text and manual L3 confirmation remain unverified.

Recommended private wording: “For arXiv:2601.01869v1 Lemma 1 as literally written, K3 with edge {0,1} removed and p=2 satisfies (5)-(8) for every ordering but retains a size-2 clique. The intended at-most-p conclusion is consistent with this example; newer journal text has not been checked.”


# Final private addendum, 2026-12-11

Reviewer: `/root/clique_review`. Reviewed final tracked `lean/Research/Counterexamples20261211/{FormulationA,FormulationB,Equivalence}.lean` and `reports/clique-boundary-20261211/{README.md,verify.py,recompute.py,manifest.json}`. No shared edits or public actions performed.

The final bridge now provides meaningful generic instance equivalence. `order_feasibility_equivalence` transports the actual feasibility witness and its binary proof using `liftZ_surjective`; `all_orders_equivalence` applies the input premise to each rank. `residual_clique_equivalence` and `conclusion_equivalence` consume the provided residual adjacency and size assumptions. Finally, each direction of `lemma_instance_equivalence` takes the actual all-orders hypothesis, translates it, applies the input implication, then translates the resulting conclusion. This is not equivalence obtained by independently refuting two closed propositions. The proof uses its mathematical premises directly.

Precise limit: the final theorem compares the **entire parameterwise implication for every Boolean edge map through liftX**. It does not literally state `AuditA.Lemma1Statement ↔ IndependentB.literalLemma`, and it does not formalize the integer-x-to-Boolean reverse encoding or diagonal normalization needed for a full globally quantified domain bridge. This is acceptable as generic shared-domain semantic transport and should be described that way. It includes every symmetric zero-diagonal Boolean graph and the K3 witness. If the exact audit standard is interpreted as requiring the two exported global propositions themselves to be equivalent, that narrow item remains incomplete. The existing L2-incomplete status must remain.

Packaged `recompute.py` was rerun independently from the worktree with exit code 0; captured output is `final-recompute-output.json` in this private review directory. It preserves the independently authored exhaustive K3 calculation (six orders, eight candidates per order), while replacing the former private source-file dependency with an explicitly labeled manifest provenance hash. It has no paper-download or machine-specific-path requirement.

`verify.py` derives repo/project paths from its own location, uses the repository's unchanged Forge checker and allowlist, serially rebuilds A/B/bridge, rejects Lean warnings/errors in those builds, extracts actual theorem metadata and rejects disallowed axioms. It writes `ok:false` before starting, so a failed run cannot leave an old success file advertised as current. No machine-specific absolute paths were found in the reviewed source/scripts. Prerequisites remain the pinned Lean/Mathlib environment plus git and dependency/cache availability as stated by README. This reviewer did not run the full verifier concurrently with the parent's active verifier; final kernel acceptance and recorded version/hash agreement depend on that parent's run.

An expanded directory search found historical machine-specific commands in copied `formulation-a.md:27` and `formulation-b.md:56` (including a private D-drive source path), plus private-only delivery wording in B's title/end. These were not in the portable verifier/recompute scripts, but should be sanitized or explicitly labeled historical provenance with current relative reproduction commands before publishing. Parent was notified; reviewer made no shared edit.

README accurately limits the mathematical finding to the literal v1 boundary, provisionally calls it a likely typo, does not infer algorithm failure, does not assert worldwide novelty, and explicitly says current journal boundary status is unknown and L2 is incomplete. Manifest likewise marks journal full-text comparison, human review and author contact incomplete. The PDF page number and current arXiv-version-list claim were not independently web-verified in this final addendum; they rely on parent provenance research. No blocking new mathematical issue was found beyond the exact global-equivalence qualification above.

Parent packaging resolution: historical absolute commands were replaced with repository-relative commands; stale private-only titles were corrected. The bridge unused-simp-argument warning was removed before the final verifier rerun. See kernel-verification.json for actual final status.
