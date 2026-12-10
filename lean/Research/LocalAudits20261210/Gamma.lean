import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Direct-agent baseline for arXiv:2003.00398, equation (2.1), Lemma 2.1
(weighted reflection), and Theorem 2.2 (recurrence).

Only the explicit Gamma expression is defined here. No identification with
the integral in (1.11), analytic continuation, pole-order, or residue theorem
is asserted. The regular domain excludes both source pole progressions.
-/
namespace LocalAudits20261210.DegenerateGamma

noncomputable section

def a (lam : ℝ) : ℂ := (lam : ℂ)⁻¹

def expression (lam : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log lam : ℂ)) * Complex.Gamma s *
    Complex.Gamma (a lam - s) / Complex.Gamma (a lam)

def Regular (lam : ℝ) (s : ℂ) : Prop :=
  ∀ n : ℕ, s ≠ -(n : ℂ) ∧ s ≠ a lam + (n : ℂ)

/-- Lemma 2.1's weighted reflection, for the expression in (2.1).
The source assumptions are retained although this algebraic identity
also holds for the totalized expression outside that domain. -/
theorem weighted_reflection (lam : ℝ) (_hlam : 0 < lam ∧ lam < 1)
    (s : ℂ) (_hs : Regular lam s) :
    Complex.exp (s * (Real.log lam : ℂ)) * expression lam s =
      Complex.exp ((a lam - s) * (Real.log lam : ℂ)) *
        expression lam (a lam - s) := by
  have cancel (z : ℂ) :
      Complex.exp (z * (Real.log lam : ℂ)) *
        Complex.exp (-z * (Real.log lam : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    rw [show z * (Real.log lam : ℂ) + -z * (Real.log lam : ℂ) = 0 by ring,
      Complex.exp_zero]
  unfold expression
  rw [show a lam - (a lam - s) = s by ring]
  calc
    _ = (Complex.exp (s * (Real.log lam : ℂ)) *
          Complex.exp (-s * (Real.log lam : ℂ))) *
        (Complex.Gamma s * Complex.Gamma (a lam - s) /
          Complex.Gamma (a lam)) := by ring
    _ = Complex.Gamma s * Complex.Gamma (a lam - s) /
          Complex.Gamma (a lam) := by rw [cancel]; ring
    _ = (Complex.exp ((a lam - s) * (Real.log lam : ℂ)) *
          Complex.exp (-(a lam - s) * (Real.log lam : ℂ))) *
        (Complex.Gamma (a lam - s) * Complex.Gamma s /
          Complex.Gamma (a lam)) := by rw [cancel]; ring
    _ = _ := by ring

/-- Theorem 2.2, for the expression in (2.1). Requiring regularity
at both s and s+1 is precisely the combined source exclusion set. -/
theorem recurrence (lam : ℝ) (hlam : 0 < lam ∧ lam < 1)
    (s : ℂ) (hs : Regular lam s) (hs1 : Regular lam (s + 1)) :
    expression lam (s + 1) =
      (s / (1 - (lam : ℂ) * (s + 1))) * expression lam s := by
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.1.ne'
  have hs0 : s ≠ 0 := by simpa using (hs 0).1
  have ht : a lam - s - 1 ≠ 0 := by
    intro h
    apply (hs1 0).2
    simp only [Nat.cast_zero, add_zero]
    linear_combination -h
  have hexp : Complex.exp (Real.log lam : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hlam.1]
  have shift_exp :
      Complex.exp (-(s + 1) * (Real.log lam : ℂ)) =
        Complex.exp (-s * (Real.log lam : ℂ)) * (lam : ℂ)⁻¹ := by
    rw [show -(s + 1) * (Real.log lam : ℂ) =
        -s * (Real.log lam : ℂ) + -(Real.log lam : ℂ) by ring,
      Complex.exp_add, Complex.exp_neg, hexp]
  have shift_gamma : Complex.Gamma (a lam - s - 1) =
      Complex.Gamma (a lam - s) / (a lam - s - 1) := by
    apply (eq_div_iff ht).2
    have h := Complex.Gamma_add_one (a lam - s - 1) ht
    rw [sub_add_cancel] at h
    rw [h]
    ring
  have heq : 1 - (lam : ℂ) * (s + 1) =
      (lam : ℂ) * (a lam - s - 1) := by
    dsimp [a]
    field_simp [hl]
    ring
  unfold expression
  rw [shift_exp, Complex.Gamma_add_one s hs0,
    show a lam - (s + 1) = a lam - s - 1 by ring, shift_gamma]
  rw [heq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end LocalAudits20261210.DegenerateGamma
