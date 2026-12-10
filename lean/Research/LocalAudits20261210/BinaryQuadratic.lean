import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Binary quadratic solver: bounded audit of arXiv:2601.01079v2

The source is `forge/data/staging/papers/2601.01079.txt`.
We prove Lemma 2 and the algebraic content of Theorems 1 and 2, for every
positive basis size. The supplied invertible row transformation is not
constructed here: rank, existence of this transformation, RREF terminology,
and operation/latency bounds are outside the scope of these declarations.

The basis need not be a power basis. Specializing `b j = alpha ^ j.val`
gives precisely the paper's matrix, as `coordinateMatrix_entry` records.
`rowOrder 0` is the exceptional zero row; the other rows are the inserted
identity rows. Thus no unproved assertion about a matrix's range is assumed.
-/

namespace LocalAudits20261210.BinaryQuadratic

noncomputable section

open Matrix Module

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]

def quadraticAdd : K →+ K where
  toFun x := x ^ 2 + x
  map_zero' := by simp
  map_add' x y := by rw [CharTwo.add_sq]; ring

def quadraticLinear : K →ₗ[ZMod 2] K :=
  (quadraticAdd (K := K)).toZModLinearMap 2

@[simp] theorem quadraticLinear_apply (x : K) :
    quadraticLinear x = x ^ 2 + x := rfl

def reducedPolynomial (c x : K) : K := x ^ 2 + x + c

variable {n : ℕ} (b : Basis (Fin (n + 1)) (ZMod 2) K)

def coordinateMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  LinearMap.toMatrix b b quadraticLinear

theorem coordinateMatrix_entry (alpha : K)
    (hpow : ∀ j, b j = alpha ^ j.val) (r j : Fin (n + 1)) :
    coordinateMatrix b r j = b.repr (alpha ^ j.val + alpha ^ (2 * j.val)) r := by
  simp only [coordinateMatrix, LinearMap.toMatrix_apply, quadraticLinear_apply, hpow]
  have hpow2 : (alpha ^ j.val) ^ 2 = alpha ^ (2 * j.val) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow2]
  exact congrArg (fun t : K => b.repr t r) (add_comm _ _)

/-- Lemma 2, with field elements instead of their redundant integer enumeration. -/
theorem lemma2 (c x : K) :
    reducedPolynomial c x = 0 ↔
      b.equivFun c = (coordinateMatrix b).mulVec (b.equivFun x) := by
  simp only [coordinateMatrix, b.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  change x ^ 2 + x + c = 0 ↔ b.equivFun c = b.equivFun (x ^ 2 + x)
  rw [b.equivFun.injective.eq_iff, CharTwo.add_eq_zero]
  exact eq_comm

/-- Lemma 2 in the paper's bit-vector presentation. -/
theorem lemma2_coordinates (c : K) (i : Fin (n + 1) → ZMod 2) :
    reducedPolynomial c (b.equivFun.symm i) = 0 ↔
      b.equivFun c = (coordinateMatrix b).mulVec i := by
  simpa only [b.equivFun.apply_symm_apply] using
    lemma2 b c (b.equivFun.symm i)

/-- The square matrix `(0 | I0)`, permitting the zero row at any position. -/
def reducedMatrix (rowOrder : Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  fun r j => if rowOrder.symm r = 0 then 0 else if j = rowOrder.symm r then 1 else 0

theorem reducedMatrix_mulVec (rowOrder : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1) → ZMod 2) (r : Fin (n + 1)) :
    (reducedMatrix rowOrder).mulVec i r =
      if rowOrder.symm r = 0 then 0 else i (rowOrder.symm r) := by
  classical
  by_cases h : rowOrder.symm r = 0 <;>
    simp [reducedMatrix, Matrix.mulVec, dotProduct, h]

def insertedIdentity (rowOrder : Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin n) (ZMod 2) :=
  fun r j => reducedMatrix rowOrder r j.succ

theorem reducedMatrix_cons (rowOrder : Equiv.Perm (Fin (n + 1)))
    (z : Fin n → ZMod 2) :
    (reducedMatrix rowOrder).mulVec (Fin.cons 0 z) =
      (insertedIdentity rowOrder).mulVec z := by
  classical
  ext r
  change (∑ j : Fin (n + 1), reducedMatrix rowOrder r j *
      (Fin.cons (0 : ZMod 2) z : Fin (n + 1) → ZMod 2) j) =
    ∑ j : Fin n, reducedMatrix rowOrder r j.succ * z j
  rw [Fin.sum_univ_succ]
  simp

/-- Theorem 1: solvability is exactly the exceptional transformed coordinate. -/
theorem theorem1 (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (rowOrder : Equiv.Perm (Fin (n + 1))) (hP : IsUnit P)
    (hPB : P * coordinateMatrix b = reducedMatrix rowOrder) (c : K) :
    (∃ x : K, reducedPolynomial c x = 0) ↔
      P.mulVec (b.equivFun c) (rowOrder 0) = 0 := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg (fun v => P.mulVec v) ((lemma2 b c x).mp hx)
    rw [Matrix.mulVec_mulVec, hPB] at h
    simpa [reducedMatrix_mulVec] using congrFun h (rowOrder 0)
  · intro hzero
    let s := P.mulVec (b.equivFun c)
    let i : Fin (n + 1) → ZMod 2 := fun j => s (rowOrder j)
    have hJi : (reducedMatrix rowOrder).mulVec i = s := by
      ext r
      rw [reducedMatrix_mulVec]
      by_cases hr : rowOrder.symm r = 0
      · have hre : r = rowOrder 0 := by
          simpa using congrArg rowOrder hr
        simpa [hr, hre, s] using hzero.symm
      · simp [hr, i]
    have hBi : b.equivFun c = (coordinateMatrix b).mulVec i := by
      apply Matrix.mulVec_injective_of_isUnit hP
      rw [Matrix.mulVec_mulVec, hPB]
      exact hJi.symm
    exact ⟨b.equivFun.symm i, (lemma2_coordinates b c i).mpr hBi⟩

omit [Algebra (ZMod 2) K] in
theorem reducedPolynomial_add_one (c x : K) :
    reducedPolynomial c (x + 1) = reducedPolynomial c x := by
  simp only [reducedPolynomial, CharTwo.add_sq, one_pow]
  have h : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  calc
    (x ^ 2 + 1) + (x + 1) + c = (x ^ 2 + x + c) + (1 + 1) := by ring
    _ = x ^ 2 + x + c := by rw [h, add_zero]

/-- Theorem 2: solving the transformed tail system constructs both distinct roots. -/
theorem theorem2 (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (rowOrder : Equiv.Perm (Fin (n + 1))) (hP : IsUnit P)
    (hPB : P * coordinateMatrix b = reducedMatrix rowOrder) (c : K)
    (z : Fin n → ZMod 2)
    (hsolve : P.mulVec (b.equivFun c) = (insertedIdentity rowOrder).mulVec z) :
    let x := b.equivFun.symm (Fin.cons 0 z)
    reducedPolynomial c x = 0 ∧ reducedPolynomial c (x + 1) = 0 ∧ x ≠ x + 1 := by
  dsimp only
  have hBi : b.equivFun c = (coordinateMatrix b).mulVec (Fin.cons 0 z) := by
    apply Matrix.mulVec_injective_of_isUnit hP
    rw [Matrix.mulVec_mulVec, hPB, reducedMatrix_cons]
    exact hsolve
  have hx := (lemma2_coordinates b c (Fin.cons 0 z)).mpr hBi
  refine ⟨hx, ?_, ?_⟩
  · rw [reducedPolynomial_add_one]
    exact hx
  · intro h
    have h10 : (0 : K) = 1 := by
      have h' : b.equivFun.symm (Fin.cons 0 z) + 0 =
          b.equivFun.symm (Fin.cons 0 z) + 1 := by rw [add_zero]; exact h
      exact add_left_cancel h'
    exact zero_ne_one h10

end

end LocalAudits20261210.BinaryQuadratic
