import Research.Counterexamples20261211.FormulationA
import Research.Counterexamples20261211.FormulationB
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace AuditEquivalence
open scoped BigOperators

def liftX {n : ℕ} (x : Fin n → Fin n → Bool) : Fin n → Fin n → ℤ :=
  fun u v => if x u v then 1 else 0

def liftZ {n : ℕ} (z : Fin n → Fin 2) : Fin n → ℤ := fun u => (z u : ℕ)

theorem constraint_equivalence (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ)
    (r : Equiv.Perm (Fin n)) (z : Fin n → Fin 2) :
    AuditA.Equations58 n (liftX x) p r (liftZ z) ↔ IndependentB.constraints n x p r z := by
  have binary : AuditA.Binary (liftZ z) := by
    intro u
    have h := (z u).isLt
    rcases show (z u : ℕ) = 0 ∨ (z u : ℕ) = 1 by omega with h | h
    · left; simp [liftZ, h]
    · right; simp [liftZ, h]
  simp only [AuditA.Equations58, binary, and_true, IndependentB.constraints,
    AuditA.Out, IndependentB.outgoing, liftX, liftZ]
  simp only [← Nat.cast_sum]
  norm_cast

end AuditEquivalence
namespace AuditEquivalence

theorem liftZ_surjective (n : ℕ) (z : Fin n → ℤ) (hz : AuditA.Binary z) :
    ∃ w : Fin n → Fin 2, liftZ w = z := by
  classical
  refine ⟨fun u => if z u = 0 then 0 else 1, ?_⟩
  funext u
  rcases hz u with h | h <;> simp [liftZ, h]

theorem order_feasibility_equivalence (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ)
    (r : Equiv.Perm (Fin n)) :
    (∃ z, AuditA.Equations58 n (liftX x) p r z) ↔
      (∃ z, IndependentB.constraints n x p r z) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := liftZ_surjective n z hz.2.2.2
    refine ⟨w, (constraint_equivalence n x p r w).mp ?_⟩
    rw [hw]
    exact hz
  · rintro ⟨w, hw⟩
    exact ⟨liftZ w, (constraint_equivalence n x p r w).mpr hw⟩

theorem all_orders_equivalence (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ) :
    (∀ r : Equiv.Perm (Fin n), ∃ z, AuditA.Equations58 n (liftX x) p r z) ↔
      (∀ r : Equiv.Perm (Fin n), ∃ z, IndependentB.constraints n x p r z) := by
  constructor
  · intro h r
    exact (order_feasibility_equivalence n x p r).mp (h r)
  · intro h r
    exact (order_feasibility_equivalence n x p r).mpr (h r)

theorem residual_clique_equivalence (n : ℕ) (x : Fin n → Fin n → Bool)
    (s : Finset (Fin n)) :
    AuditA.UnblockedClique n (liftX x) s ↔ IndependentB.residualClique n x s := by
  constructor
  · intro h u hu v hv hne
    have h' := h u hu v hv hne
    cases hx : x u v <;> simp [liftX, hx] at h' ⊢
  · intro h u hu v hv hne
    have h' := h u hu v hv hne
    simp [liftX, h']

theorem conclusion_equivalence (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ) :
    (∀ s : Finset (Fin n), AuditA.UnblockedClique n (liftX x) s →
      ¬ (p ≤ (s.card : ℤ))) ↔
    (¬ ∃ s : Finset (Fin n), IndependentB.residualClique n x s ∧
      p ≤ (s.card : ℤ)) := by
  constructor
  · rintro h ⟨s, hs, hp⟩
    exact h s ((residual_clique_equivalence n x s).mpr hs) hp
  · intro h s hs hp
    exact h ⟨s, (residual_clique_equivalence n x s).mp hs, hp⟩

/- Parameterwise equivalence of the entire mathematical implication. This proof
   explicitly transports and consumes the all-permutations feasibility premise.
   It does not prove equivalence by independently refuting both global claims.
   It applies to every Boolean x, hence in particular symmetric, zero-diagonal x. -/
theorem lemma_instance_equivalence (n : ℕ) (x : Fin n → Fin n → Bool) (p : ℤ) :
    ((∀ r : Equiv.Perm (Fin n), ∃ z, AuditA.Equations58 n (liftX x) p r z) →
      ∀ s : Finset (Fin n), AuditA.UnblockedClique n (liftX x) s →
        ¬ (p ≤ (s.card : ℤ))) ↔
    ((∀ r : Equiv.Perm (Fin n), ∃ z, IndependentB.constraints n x p r z) →
      ¬ ∃ s : Finset (Fin n), IndependentB.residualClique n x s ∧
        p ≤ (s.card : ℤ)) := by
  constructor
  · intro h hB
    exact (conclusion_equivalence n x p).mp
      (h ((all_orders_equivalence n x p).mpr hB))
  · intro h hA
    exact (conclusion_equivalence n x p).mpr
      (h ((all_orders_equivalence n x p).mp hA))

end AuditEquivalence
