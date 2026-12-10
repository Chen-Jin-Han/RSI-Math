import Research.LocalAudits20261210.BinaryQuadratic
import Research.LocalAudits20261210.Gamma
import Research.LocalAudits20261210.ZeroForcing

/-!
Selected frozen A/B formulations adapted to shared definitions. The frozen
proposals were uncompiled text. These equivalences compare their selected
statement content after adaptation; they do not certify independent definition
implementations. Each direction transports its premise, without invoking a
proof of the underlying paper claim. Zero-forcing lists use the same reverse
representation: a source chronological list is supplied reversed.
-/
namespace LocalAudits20261210.TwinStatements

section Binary
open BinaryQuadratic
open Module
variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
variable {n : ℕ} (b : Basis (Fin (n + 1)) (ZMod 2) K)

def binaryA : Prop := ∀ (c : K) (i : Fin (n + 1) → ZMod 2),
  reducedPolynomial c (b.equivFun.symm i) = 0 ↔
    b.equivFun c = (coordinateMatrix b).mulVec i

def binaryB : Prop := ∀ (c : K) (i : Fin (n + 1) → ZMod 2),
  reducedPolynomial c (b.equivFun.symm i) = 0 ↔
    b.equivFun c = (coordinateMatrix b).mulVec i

/-- Both frozen coordinate signatures become the same type on shared definitions. -/
theorem binary_equivalent : binaryA b ↔ binaryB b := Iff.rfl
end Binary

section Gamma
open DegenerateGamma

def regularA (lam : ℝ) (s : ℂ) : Prop :=
  (∀ n : ℕ, s ≠ -(n : ℂ)) ∧ (∀ n : ℕ, s ≠ a lam + (n : ℂ))

theorem regular_equivalent (lam : ℝ) (s : ℂ) :
    regularA lam s ↔ Regular lam s := by
  constructor
  · intro h n
    exact ⟨h.1 n, h.2 n⟩
  · intro h
    exact ⟨fun n => (h n).1, fun n => (h n).2⟩

def gammaA : Prop := ∀ (lam : ℝ), 0 < lam → lam < 1 → ∀ s : ℂ,
  regularA lam s → regularA lam (s + 1) →
  expression lam (s + 1) =
    (s / (1 - (lam : ℂ) * (s + 1))) * expression lam s

def gammaB : Prop := ∀ (lam : ℝ), (0 < lam ∧ lam < 1) → ∀ s : ℂ,
  Regular lam s → Regular lam (s + 1) →
  expression lam (s + 1) =
    (s / (1 - (lam : ℂ) * (s + 1))) * expression lam s

theorem gamma_equivalent : gammaA ↔ gammaB := by
  constructor
  · intro h lam hl s hs hs1
    exact h lam hl.1 hl.2 s
      ((regular_equivalent lam s).mpr hs)
      ((regular_equivalent lam (s + 1)).mpr hs1)
  · intro h lam hl hu s hs hs1
    exact h lam ⟨hl, hu⟩ s
      ((regular_equivalent lam s).mp hs)
      ((regular_equivalent lam (s + 1)).mp hs1)

def reflectionA : Prop := ∀ (lam : ℝ), 0 < lam → lam < 1 → ∀ s : ℂ,
  regularA lam s →
  Complex.exp (s * (Real.log lam : ℂ)) * expression lam s =
    Complex.exp ((a lam - s) * (Real.log lam : ℂ)) * expression lam (a lam - s)

def reflectionB : Prop := ∀ (lam : ℝ), (0 < lam ∧ lam < 1) → ∀ s : ℂ,
  Regular lam s →
  Complex.exp (s * (Real.log lam : ℂ)) * expression lam s =
    Complex.exp ((a lam - s) * (Real.log lam : ℂ)) * expression lam (a lam - s)

theorem reflection_equivalent : reflectionA ↔ reflectionB := by
  constructor
  · intro h lam hl s hs
    exact h lam hl.1 hl.2 s ((regular_equivalent lam s).mpr hs)
  · intro h lam hl hu s hs
    exact h lam ⟨hl, hu⟩ s ((regular_equivalent lam s).mp hs)
end Gamma

section ZeroForcing
open ZeroForcing
variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- The combined additive/scalar laws express A's linearity proposition. -/
def linearLaws (f : (V → K) → (V → K)) : Prop :=
  (∀ b c, f (b + c) = f b + f c) ∧
  (∀ (a : K) b, f (a • b) = a • f b)

omit [Fintype V] [DecidableEq V] in
theorem linearLaws_iff_exists (f : (V → K) → (V → K)) :
    linearLaws f ↔ ∃ l : (V → K) →ₗ[K] (V → K), ∀ b, l b = f b := by
  constructor
  · intro h
    exact ⟨{ toFun := f, map_add' := h.1, map_smul' := h.2 }, fun _ => rfl⟩
  · rintro ⟨l, hl⟩
    constructor
    · intro b c
      rw [← hl, l.map_add, hl, hl]
    · intro a b
      rw [← hl, l.map_smul, hl]

def zeroA (A : Matrix V V K) (qs : List (V × V)) : Prop :=
  linearLaws (forcingRev A qs) ∧ linearLaws (residual A qs)

def zeroB (A : Matrix V V K) (qs : List (V × V)) : Prop :=
  (∃ l : (V → K) →ₗ[K] (V → K), ∀ b, l b = forcingRev A qs b) ∧
  (∃ r : (V → K) →ₗ[K] (V → K), ∀ b, r b = residual A qs b)

/-- Four laws together compare one original Lemma 3.1, not four paper claims. -/
theorem zero_equivalent (A : Matrix V V K) (qs : List (V × V)) :
    zeroA A qs ↔ zeroB A qs := by
  exact and_congr (linearLaws_iff_exists _) (linearLaws_iff_exists _)
end ZeroForcing

end LocalAudits20261210.TwinStatements
