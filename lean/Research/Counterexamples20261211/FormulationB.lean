import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/- Independent B formalization, source arXiv:2601.01869v1 Lemma 1.
Vertices of the original clique are Fin n. A permutation is represented by
the bijective rank assigned to each vertex. The symmetric Boolean function
x encodes blocked edges. Values on the diagonal never enter an inequality.
Binary z is made explicit, as required by the preceding display (8).
-/
namespace IndependentB
open Finset

def outgoing (n : ℕ) (rank : Equiv.Perm (Fin n)) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => rank u < rank v)

def constraints (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ)
    (rank : Equiv.Perm (Fin n)) (z : Fin n → Fin 2) : Prop :=
  (∀ u, 1 ≤ (z u : ℕ) + ∑ v ∈ outgoing n rank u, if x u v then 1 else 0) ∧
  (∀ u, ∀ v ∈ outgoing n rank u, (z u : ℕ) + (if x u v then 1 else 0) ≤ 1) ∧
  ((∑ u : Fin n, (z u : ℕ)) : ℤ) ≤ p

def residualClique (n : ℕ) (x : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → x u v = false

-- Literal displayed conclusion: ≥ p, rather than > p.
def literalLemma : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ),
    (∀ u v, x u v = x v u) →
    (∀ rank : Equiv.Perm (Fin n), ∃ z, constraints n x p rank z) →
    ¬ ∃ S : Finset (Fin n), residualClique n x S ∧ p ≤ (S.card : ℤ)

theorem k2_satisfies_every_order :
    ∀ rank : Equiv.Perm (Fin 2),
      ∃ z, constraints 2 (fun _ _ => false) 2 rank z := by
  intro rank
  refine ⟨fun _ => 1, ?_⟩
  simp [constraints]

theorem k2_residual_clique :
    residualClique 2 (fun _ _ => false) (univ : Finset (Fin 2)) ∧
      (2 : ℤ) ≤ ((univ : Finset (Fin 2)).card : ℤ) := by
  constructor
  · intro u hu v hv hne
    rfl
  · decide

theorem literalLemma_false : ¬ literalLemma := by
  intro h
  exact h 2 (fun _ _ => false) 2 (by intros; rfl)
    k2_satisfies_every_order ⟨univ, k2_residual_clique⟩

end IndependentB
