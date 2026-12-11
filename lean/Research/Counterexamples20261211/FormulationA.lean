import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

namespace AuditA
open scoped BigOperators

/- Fin n is the vertex set of the original complete clique C. A permutation r
   assigns each vertex its rank. x=1 means the undirected edge is blocked. -/
def Out (n : ℕ) (r : Equiv.Perm (Fin n)) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => r u < r v)

def Binary {α : Type} (f : α → ℤ) : Prop := ∀ u, f u = 0 ∨ f u = 1

def Equations58 (n : ℕ) (x : Fin n → Fin n → ℤ) (p : ℤ)
    (r : Equiv.Perm (Fin n)) (z : Fin n → ℤ) : Prop :=
  (∀ u, 1 ≤ z u + ∑ v ∈ Out n r u, x u v) ∧
  (∀ u, ∀ v ∈ Out n r u, z u + x u v ≤ 1) ∧
  (∑ u, z u) ≤ p ∧ Binary z

def UnblockedClique (n : ℕ) (x : Fin n → Fin n → ℤ)
    (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → x u v = 0

/- Literal Lemma 1, with the stronger binary condition (8) explicitly retained.
   The residual-clique interpretation follows the surrounding paragraph/proof. -/
def Lemma1Statement : Prop := ∀ (n : ℕ) (x : Fin n → Fin n → ℤ) (p : ℤ),
  (∀ u v, x u v = 0 ∨ x u v = 1) →
  (∀ u v, x u v = x v u) →
  (∀ u, x u u = 0) →
  (∀ r : Equiv.Perm (Fin n), ∃ z, Equations58 n x p r z) →
  ∀ s : Finset (Fin n), UnblockedClique n x s → ¬ (p ≤ (s.card : ℤ))

def blocked : Fin 3 → Fin 3 → ℤ := fun u v =>
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0

def assignment (r : Equiv.Perm (Fin 3)) (u : Fin 3) : ℤ :=
  if ∃ v ∈ Out 3 r u, blocked u v = 1 then 0 else 1

theorem all_permutations : ∀ r : Equiv.Perm (Fin 3),
    Equations58 3 blocked 2 r (assignment r) := by
  unfold Equations58 Binary assignment Out blocked
  decide

def remainingEdge : Finset (Fin 3) := {0, 2}

theorem residual_clique : UnblockedClique 3 blocked remainingEdge := by
  unfold UnblockedClique remainingEdge blocked
  decide
theorem residual_size : (remainingEdge.card : ℤ) = 2 := by decide

theorem lemma1_false : ¬ Lemma1Statement := by
  intro h
  have contradiction := h 3 blocked 2 (by decide) (by decide) (by decide)
    (fun r => ⟨assignment r, all_permutations r⟩) remainingEdge residual_clique
  exact contradiction (by decide)

end AuditA
