import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Initial audit of arXiv:2208.09731v1.
The actual coordinate-update algorithm is formalized here. `forcingRev` consumes
the chronological list in reverse: the tail is executed before the head.
This file establishes Lemma 3.1 and the single-update algebra in Proposition 2.2.
It does not yet establish the zero-forcing invariant or the complexity bounds.
-/
namespace LocalAudits20261210.ZeroForcing

open Matrix

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

def forceStep (A : Matrix V V K) (q : V × V) (b x : V → K) : V → K :=
  Function.update x q.2 ((b q.1 - A.mulVec x q.1) / A q.1 q.2)

def forcingRev (A : Matrix V V K) : List (V × V) → (V → K) → (V → K)
  | [], _ => 0
  | q :: qs, b => forceStep A q b (forcingRev A qs b)

def residual (A : Matrix V V K) (qs : List (V × V)) (b : V → K) : V → K :=
  b - A.mulVec (forcingRev A qs b)

theorem forceStep_add (A : Matrix V V K) (q : V × V) (b c x y : V → K) :
    forceStep A q (b + c) (x + y) = forceStep A q b x + forceStep A q c y := by
  ext v
  by_cases hv : v = q.2
  · subst v
    simp [forceStep, Matrix.mulVec_add, sub_div, add_div]
    ring
  · simp [forceStep, hv]

theorem forceStep_smul (A : Matrix V V K) (q : V × V) (a : K) (b x : V → K) :
    forceStep A q (a • b) (a • x) = a • forceStep A q b x := by
  ext v
  by_cases hv : v = q.2
  · subst v
    simp [forceStep, Matrix.mulVec_smul, smul_eq_mul]
    ring
  · simp [forceStep, hv]

theorem forcing_add (A : Matrix V V K) (qs : List (V × V)) (b c : V → K) :
    forcingRev A qs (b + c) = forcingRev A qs b + forcingRev A qs c := by
  induction qs with
  | nil => simp [forcingRev]
  | cons q qs ih =>
      simpa [forcingRev, ih] using
        forceStep_add A q b c (forcingRev A qs b) (forcingRev A qs c)

theorem forcing_smul (A : Matrix V V K) (qs : List (V × V)) (a : K) (b : V → K) :
    forcingRev A qs (a • b) = a • forcingRev A qs b := by
  induction qs with
  | nil => simp [forcingRev]
  | cons q qs ih =>
      simpa [forcingRev, ih] using
        forceStep_smul A q a b (forcingRev A qs b)

theorem residual_add (A : Matrix V V K) (qs : List (V × V)) (b c : V → K) :
    residual A qs (b + c) = residual A qs b + residual A qs c := by
  simp only [residual, forcing_add, Matrix.mulVec_add]
  abel

theorem residual_smul (A : Matrix V V K) (qs : List (V × V)) (a : K) (b : V → K) :
    residual A qs (a • b) = a • residual A qs b := by
  simp [residual, forcing_smul, Matrix.mulVec_smul, smul_sub]

theorem forceStep_enforces_row (A : Matrix V V K) (r u : V) (b x : V → K)
    (hu : x u = 0) (hA : A r u ≠ 0) :
    A.mulVec (forceStep A (r, u) b x) r = b r := by
  have hs : forceStep A (r, u) b x =
      x + Pi.single u ((b r - A.mulVec x r) / A r u) := by
    ext v
    by_cases hv : v = u
    · subst v
      simp [forceStep, hu]
    · simp [forceStep, hv]
  rw [hs, Matrix.mulVec_add, Pi.add_apply]
  have hsingle :
      A.mulVec (Pi.single u ((b r - A.mulVec x r) / A r u)) r =
        A r u * ((b r - A.mulVec x r) / A r u) := by
    change (A r) ⬝ᵥ Pi.single u ((b r - A.mulVec x r) / A r u) = _
    rw [dotProduct_single]
  rw [hsingle]
  field_simp [hA]
  ring

end LocalAudits20261210.ZeroForcing
