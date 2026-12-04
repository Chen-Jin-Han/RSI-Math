/- Mathlib2 分片 64（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0063
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1909_06982_fourierTensor kind=definition origin=definition
section
/-- Fourier transformed tensor `X̂ = X ×₃ F_{n3} = fold3(F_{n3} X_(3))` (DFT along the tubes) of a
real tensor. -/
noncomputable def x1909_06982_fourierTensor {n1 n2 n3 : ℕ} (X : Fin n1 → Fin n2 → Fin n3 → ℝ) :
    Fin n1 → Fin n2 → Fin n3 → ℂ :=
  x1909_06982_mode3Prod (fun i j k => ((X i j k : ℝ) : ℂ)) (x1909_06982_dftMatrix n3)
end

-- forge:entry x1909_06982_tconj kind=definition origin=definition
section
/-- Tensor conjugate transpose (Def. II.3): for `A ∈ R^{n2×n1×n3}`, `Aᴴ ∈ R^{n1×n2×n3}` with
`(Aᴴ)^{(1)} = (A^{(1)})ᴴ` and `(Aᴴ)^{(i)} = (A^{(n3+2-i)})ᴴ`; 0-indexed: slice `k` is the conjugate
transpose of slice `(n3 - k) mod n3`. -/
def x1909_06982_tconj {R : Type*} [Star R] {n1 n2 n3 : ℕ} (A : Fin n2 → Fin n1 → Fin n3 → R) :
    Fin n1 → Fin n2 → Fin n3 → R :=
  fun i j k => star (A j i ⟨(n3 - (k : ℕ)) % n3, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)
end

-- forge:entry x1909_06982_tprod kind=definition origin=definition
section
/-- t-prod (Def. II.4): `C(i,j,:) = ∑_k A(i,k,:) ⋆ B(k,j,:)` with `⋆` the circular convolution of
tubes of length `n3`: `(a ⋆ b)_t = ∑_s a_s b_{(t - s) mod n3}`. -/
def x1909_06982_tprod {R : Type*} [CommSemiring R] {n1 n2 n4 n3 : ℕ}
    (A : Fin n1 → Fin n2 → Fin n3 → R) (B : Fin n2 → Fin n4 → Fin n3 → R) :
    Fin n1 → Fin n4 → Fin n3 → R :=
  fun i j t => ∑ k, ∑ s : Fin n3,
    A i k s * B k j ⟨((t : ℕ) + n3 - (s : ℕ)) % n3, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩
end

-- forge:entry x1909_06982_identityTensor kind=definition origin=definition
section
/-- Identity tensor (Def. II.5): first frontal slice is the `n1 × n1` identity, other slices zero. -/
def x1909_06982_identityTensor {R : Type*} [Zero R] [One R] (n1 n3 : ℕ) :
    Fin n1 → Fin n1 → Fin n3 → R :=
  fun i j k => if (k : ℕ) = 0 ∧ i = j then 1 else 0
end

-- forge:entry x1909_06982_IsOrthogonalTensor kind=definition origin=definition
section
/-- Orthogonal tensor (Def. II.6): `Qᴴ * Q = Q * Qᴴ = I` (t-prod). -/
def x1909_06982_IsOrthogonalTensor {R : Type*} [CommSemiring R] [Star R] {n1 n3 : ℕ}
    (Q : Fin n1 → Fin n1 → Fin n3 → R) : Prop :=
  x1909_06982_tprod (x1909_06982_tconj Q) Q = x1909_06982_identityTensor n1 n3 ∧
  x1909_06982_tprod Q (x1909_06982_tconj Q) = x1909_06982_identityTensor n1 n3
end

-- forge:entry x1909_06982_TNN kind=definition origin=definition
section
/-- Tensor nuclear norm (Def. II.10, eq. (7)): `‖A‖_TNN = ‖Ā‖_*` where
`Ā = blockdiag(Â)` is the block-diagonal matrix of the Fourier-domain frontal slices (Def. II.9). -/
noncomputable def x1909_06982_TNN {n1 n2 n3 : ℕ} (A : Fin n1 → Fin n2 → Fin n3 → ℝ) : ℝ :=
  x1909_06982_nuclearNorm
    (Matrix.blockDiagonal (fun k : Fin n3 => (fun i j => x1909_06982_fourierTensor A i j k :
      Matrix (Fin n1) (Fin n2) ℂ)))
end

-- forge:entry x1909_06982_FTNN kind=definition origin=definition
section
/-- Framelet based TNN (Def. III.2, first expression of eq. (9)):
`‖X‖_{F-TNN} = ‖blockdiag(X_W)‖_*` with `X_W = fold3(W X_(3)) = X ×₃ W`, `W ∈ ℝ^{wn3 × n3}`. -/
noncomputable def x1909_06982_FTNN {n1 n2 n3 N : ℕ} (W : Matrix (Fin N) (Fin n3) ℝ)
    (X : Fin n1 → Fin n2 → Fin n3 → ℝ) : ℝ :=
  x1909_06982_nuclearNorm
    (Matrix.blockDiagonal (fun k : Fin N => (fun i j => ((x1909_06982_mode3Prod X W i j k : ℝ) : ℂ) :
      Matrix (Fin n1) (Fin n2) ℂ)))
end

-- forge:entry x1909_06982_frameletMultiRank kind=definition origin=definition
section
/-- Framelet based multi-rank (Def. III.1): `r_w(k) = rank(X_W(:,:,k))`, `X_W = X ×₃ W`. -/
noncomputable def x1909_06982_frameletMultiRank {n1 n2 n3 N : ℕ} (W : Matrix (Fin N) (Fin n3) ℝ)
    (X : Fin n1 → Fin n2 → Fin n3 → ℝ) : Fin N → ℕ :=
  fun k => Matrix.rank (fun i j => x1909_06982_mode3Prod X W i j k : Matrix (Fin n1) (Fin n2) ℝ)
end

-- forge:entry x1909_06982_IsFDiagonal kind=definition origin=definition
section
/-- f-diagonal tensor (Def. II.7): every frontal slice is a diagonal matrix. -/
def x1909_06982_IsFDiagonal {R : Type*} [Zero R] {n1 n2 n3 : ℕ}
    (A : Fin n1 → Fin n2 → Fin n3 → R) : Prop :=
  ∀ (i : Fin n1) (j : Fin n2) (k : Fin n3), (i : ℕ) ≠ (j : ℕ) → A i j k = 0
end

-- forge:entry x1909_06982_tnn_eq_sum_slices kind=proved origin=paper
section
/- Def. II.10 / eq. (8) -/
open Polynomial in
theorem x1909_06982_tnn_eq_sum_slices_aux1 {n o : Type*} [Fintype n] [DecidableEq n]
    [Fintype o] [DecidableEq o] {R : Type*} [CommRing R] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  unfold Matrix.charpoly
  rw [← Matrix.det_blockDiagonal]
  congr 1
  ext ⟨i, k⟩ ⟨j, k'⟩
  by_cases hk : k = k'
  · subst hk
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply]
    · simp [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, hij]
  · simp [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, hk]

theorem x1909_06982_tnn_eq_sum_slices_aux2 {n o : Type*} [Fintype n] [DecidableEq n]
    [Fintype o] [DecidableEq o] (C : o → Matrix n n ℂ) (hC : ∀ k, (C k).IsHermitian)
    (H : Matrix (n × o) (n × o) ℂ) (hH : H.IsHermitian) (hHC : H = Matrix.blockDiagonal C)
    (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = ∑ k, ∑ j, f ((hC k).eigenvalues j) := by
  have hroots : H.charpoly.roots = ∑ k, (C k).charpoly.roots := by
    rw [hHC, x1909_06982_tnn_eq_sum_slices_aux1, Polynomial.roots_prod]
    · rfl
    · exact Finset.prod_ne_zero_iff.mpr (fun k _ => (Matrix.charpoly_monic _).ne_zero)
  have key : ∀ (G : Matrix n n ℂ) (hG : G.IsHermitian),
      ∑ j, f (hG.eigenvalues j) = (G.charpoly.roots.map (fun z => f z.re)).sum := by
    intro G hG
    rw [hG.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 1
  have key2 : ∑ i, f (hH.eigenvalues i) = (H.charpoly.roots.map (fun z => f z.re)).sum := by
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 1
  rw [key2, hroots]
  have hm := map_sum ((Multiset.sumAddMonoidHom).comp
    (Multiset.mapAddMonoidHom fun z : ℂ => f z.re)) (fun k => (C k).charpoly.roots) Finset.univ
  simp only [AddMonoidHom.comp_apply, Multiset.mapAddMonoidHom_apply,
    Multiset.coe_sumAddMonoidHom] at hm
  rw [hm]
  exact Finset.sum_congr rfl (fun k _ => (key _ (hC k)).symm)

theorem x1909_06982_tnn_eq_sum_slices (n1 n2 n3 : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℝ) : x1909_06982_TNN A = ∑ k : Fin n3, x1909_06982_nuclearNorm (fun i j => x1909_06982_fourierTensor A i j k : Matrix (Fin n1) (Fin n2) ℂ) := by
  unfold x1909_06982_TNN x1909_06982_nuclearNorm
  apply x1909_06982_tnn_eq_sum_slices_aux2 _ (fun k => Matrix.isHermitian_conjTranspose_mul_self _)
  exact (congrArg (· * _) (Matrix.blockDiagonal_conjTranspose _)).trans
    (Matrix.blockDiagonal_mul _ _).symm
end

-- forge:entry x1909_06982_tprod_iff_blockdiag_mul kind=proved origin=paper
section
/- Def. II.9 remark (t-prod) -/
open Complex

theorem x1909_06982_tprod_iff_blockdiag_mul_aux1 (n : ℕ) (k s : Fin n) :
    x1909_06982_dftMatrix n k s = ((Complex.exp (2 * Real.pi * Complex.I / n))⁻¹) ^ ((k : ℕ) * (s : ℕ)) := by
  unfold x1909_06982_dftMatrix
  rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1; push_cast; ring

theorem x1909_06982_tprod_iff_blockdiag_mul_aux2 (n1 n2 n4 n3 : ℕ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℝ) (B : Fin n2 → Fin n4 → Fin n3 → ℝ)
    (i : Fin n1) (l : Fin n4) (k : Fin n3) :
    x1909_06982_fourierTensor (x1909_06982_tprod A B) i l k =
      ∑ j, x1909_06982_fourierTensor A i j k * x1909_06982_fourierTensor B j l k := by
  have : NeZero n3 := ⟨by have := k.pos; omega⟩
  have hn : n3 ≠ 0 := NeZero.ne n3
  set ζ := (Complex.exp (2 * Real.pi * Complex.I / n3))⁻¹ with hζ
  have hprim : IsPrimitiveRoot ζ n3 := (Complex.isPrimitiveRoot_exp n3 hn).inv
  have hper : ∀ a b : ℕ, a % n3 = b % n3 → ζ ^ ((k : ℕ) * a) = ζ ^ ((k : ℕ) * b) := by
    intro a b h
    have h1 : (ζ ^ (k : ℕ)) ^ n3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    rw [pow_mul, pow_mul, pow_eq_pow_mod a h1, pow_eq_pow_mod b h1, h]
  have hsub : ∀ t s : Fin n3, (⟨((t : ℕ) + n3 - (s : ℕ)) % n3,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)⟩ : Fin n3) = t - s := by
    intro t s
    ext
    rw [Fin.val_sub]
    simp only
    congr 1
    have := s.isLt
    omega
  have hmul : ∀ t s : Fin n3, ζ ^ ((k : ℕ) * (t : ℕ)) = ζ ^ ((k : ℕ) * (s : ℕ)) * ζ ^ ((k : ℕ) * ((t - s : Fin n3) : ℕ)) := by
    intro t s
    rw [← pow_add, ← mul_add]
    apply hper
    rw [Fin.val_sub]
    have := s.isLt
    have := t.isLt
    rw [Nat.add_mod_mod, show (s : ℕ) + (n3 - s + t) = t + n3 by omega, Nat.add_mod_right]
  unfold x1909_06982_fourierTensor x1909_06982_mode3Prod x1909_06982_tprod
  simp only [x1909_06982_tprod_iff_blockdiag_mul_aux1, ← hζ, hsub]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := Equiv.sum_comp (Equiv.subRight s)
    (fun u : Fin n3 => (A i j s : ℂ) * ζ ^ ((k : ℕ) * (s : ℕ)) * ((B j l u : ℂ) * ζ ^ ((k : ℕ) * (u : ℕ))))
  simp only [Equiv.subRight_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hmul t s]
  ring

theorem x1909_06982_tprod_iff_blockdiag_mul_aux3 (n1 n2 n3 : ℕ)
    (X Y : Fin n1 → Fin n2 → Fin n3 → ℝ)
    (h : x1909_06982_fourierTensor X = x1909_06982_fourierTensor Y) : X = Y := by
  funext i j t
  rcases Nat.eq_zero_or_pos n3 with hn | hn
  · subst hn; exact t.elim0
  set ζ := (Complex.exp (2 * Real.pi * Complex.I / n3))⁻¹ with hζ
  have hprim : IsPrimitiveRoot ζ n3 := (Complex.isPrimitiveRoot_exp n3 hn.ne').inv
  have hinj : Function.Injective (fun k : Fin n3 => ζ ^ (k : ℕ)) := by
    intro a b hab
    exact Fin.ext (hprim.pow_inj a.isLt b.isLt hab)
  have hdet := (Matrix.det_vandermonde_ne_zero_iff (v := fun k : Fin n3 => ζ ^ (k : ℕ))).2 hinj
  have hunit : IsUnit (Matrix.vandermonde (fun k : Fin n3 => ζ ^ (k : ℕ))) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hmv := Matrix.mulVec_injective_iff_isUnit.2 hunit
  have key : (fun s => ((X i j s : ℝ) : ℂ)) = (fun s => ((Y i j s : ℝ) : ℂ)) := by
    apply hmv
    funext k
    have := congrFun (congrFun (congrFun h i) j) k
    unfold x1909_06982_fourierTensor x1909_06982_mode3Prod at this
    simp only [x1909_06982_tprod_iff_blockdiag_mul_aux1, ← hζ] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, ← pow_mul]
    simpa [mul_comm] using this
  exact_mod_cast congrFun key t

theorem x1909_06982_tprod_iff_blockdiag_mul (n1 n2 n3 n4 : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℝ) (B : Fin n2 → Fin n4 → Fin n3 → ℝ) (C : Fin n1 → Fin n4 → Fin n3 → ℝ) : x1909_06982_tprod A B = C ↔ (Matrix.blockDiagonal (fun k : Fin n3 => (fun i j => x1909_06982_fourierTensor A i j k : Matrix (Fin n1) (Fin n2) ℂ))) * (Matrix.blockDiagonal (fun k : Fin n3 => (fun i j => x1909_06982_fourierTensor B i j k : Matrix (Fin n2) (Fin n4) ℂ))) = Matrix.blockDiagonal (fun k : Fin n3 => (fun i j => x1909_06982_fourierTensor C i j k : Matrix (Fin n1) (Fin n4) ℂ)) := by
  erw [← Matrix.blockDiagonal_mul, Matrix.blockDiagonal_injective.eq_iff]
  constructor
  · rintro rfl
    funext k i l
    rw [x1909_06982_tprod_iff_blockdiag_mul_aux2]
    rfl
  · intro h
    apply x1909_06982_tprod_iff_blockdiag_mul_aux3
    funext i l k
    rw [x1909_06982_tprod_iff_blockdiag_mul_aux2]
    exact congrFun (congrFun (congrFun h k) i) l
end

-- forge:entry x1909_06982_blockdiag_conjTranspose kind=proved origin=paper
section
/- Def. II.9 remark (conjugate transpose) -/
open Matrix

theorem x1909_06982_blockdiag_conjTranspose_aux1 (N : ℕ) (k n : Fin N) :
    x1909_06982_dftMatrix N k ⟨(N - (n : ℕ)) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) n.isLt)⟩
      = star (x1909_06982_dftMatrix N k n) := by
  have hN : (N : ℂ) ≠ 0 := by
    have : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) n.isLt
    exact_mod_cast this.ne'
  unfold x1909_06982_dftMatrix
  rw [Complex.star_def, ← Complex.exp_conj, Complex.exp_eq_exp_iff_exists_int]
  have hq : ∃ q : ℕ, (N - (n : ℕ)) % N + (n : ℕ) = N * q := by
    by_cases h0 : (n : ℕ) = 0
    · exact ⟨0, by simp [h0]⟩
    · refine ⟨1, ?_⟩
      have : N - (n : ℕ) < N := by omega
      rw [Nat.mod_eq_of_lt this]; omega
  obtain ⟨q, hq⟩ := hq
  have hq' : (((N - (n : ℕ)) % N : ℕ) : ℂ) = (N : ℂ) * q - n := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hq
  refine ⟨-((k : ℕ) * q : ℤ), ?_⟩
  simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat, Fin.val_mk]
  rw [hq']
  push_cast
  field_simp
  ring

theorem x1909_06982_blockdiag_conjTranspose (n1 n2 n3 : ℕ) (A : Fin n2 → Fin n1 → Fin n3 → ℝ) : Matrix.blockDiagonal (fun k : Fin n3 => (fun i j => x1909_06982_fourierTensor (x1909_06982_tconj A) i j k : Matrix (Fin n1) (Fin n2) ℂ)) = (Matrix.blockDiagonal (fun k : Fin n3 => (fun i j => x1909_06982_fourierTensor A i j k : Matrix (Fin n2) (Fin n1) ℂ))).conjTranspose := by
  ext ⟨i, k⟩ ⟨j, k'⟩
  rw [conjTranspose_apply]
  erw [blockDiagonal_apply, blockDiagonal_apply]
  by_cases hk : k = k'
  · subst hk
    simp only [if_true]
    simp only [x1909_06982_fourierTensor, x1909_06982_mode3Prod, x1909_06982_tconj, star_sum, star_trivial]
    let σ : Fin n3 → Fin n3 := fun n => ⟨(n3 - (n : ℕ)) % n3, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) n.isLt)⟩
    have hσ : Function.Involutive σ := by
      intro n
      ext
      simp only [σ]
      have := n.isLt
      by_cases h0 : (n : ℕ) = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : n3 - (n : ℕ) < n3)]
        rw [Nat.mod_eq_of_lt (by omega : n3 - (n3 - (n : ℕ)) < n3)]
        omega
    refine Fintype.sum_bijective σ hσ.bijective _ _ ?_
    intro x
    have h1 := x1909_06982_blockdiag_conjTranspose_aux1 n3 k x
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, h1, star_star]
  · rw [if_neg hk, if_neg (Ne.symm hk), star_zero]
end

-- forge:entry x1909_06982_ftnn_eq_sum_slices kind=proved origin=paper
section
/- Definition III.2 eq. (9) -/
theorem x1909_06982_ftnn_eq_sum_slices_aux1 {n1 n2 n3 N : ℕ} (W : Matrix (Fin N) (Fin n3) ℝ)
    (X : Fin n1 → Fin n2 → Fin n3 → ℝ) (i : Fin n1) (j : Fin n2) (k : Fin N) :
    (x1909_06982_fold3 (W * x1909_06982_unfold3 X) : Fin n1 → Fin n2 → Fin N → ℝ) i j k
      = x1909_06982_mode3Prod X W i j k := by
  simp only [x1909_06982_fold3, x1909_06982_unfold3, x1909_06982_mode3Prod, Matrix.mul_apply,
    Equiv.symm_apply_apply]
  exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)

theorem x1909_06982_ftnn_eq_sum_slices (n1 n2 n3 w : ℕ) (W : Matrix (Fin (w * n3)) (Fin n3) ℝ) (X : Fin n1 → Fin n2 → Fin n3 → ℝ) : x1909_06982_FTNN W X = ∑ k : Fin (w * n3), x1909_06982_nuclearNorm (fun i j => (((x1909_06982_fold3 (W * x1909_06982_unfold3 X) : Fin n1 → Fin n2 → Fin (w * n3) → ℝ) i j k : ℝ) : ℂ) : Matrix (Fin n1) (Fin n2) ℂ) := by
  simp only [x1909_06982_ftnn_eq_sum_slices_aux1]
  unfold x1909_06982_FTNN x1909_06982_nuclearNorm
  apply x1909_06982_tnn_eq_sum_slices_aux2 _ (fun k => Matrix.isHermitian_conjTranspose_mul_self _)
  exact (congrArg (· * _) (Matrix.blockDiagonal_conjTranspose _)).trans
    (Matrix.blockDiagonal_mul _ _).symm
end

-- forge:entry x1909_06982_uep_reconstruction kind=proved origin=paper
section
/- Sec. III-A (UEP reconstruction) -/
theorem x1909_06982_uep_reconstruction_aux1 {R : Type*} {n1 n2 n3 : ℕ}
    (M : Matrix (Fin n3) (Fin (n2 * n1)) R) :
    x1909_06982_unfold3 (x1909_06982_fold3 M : Fin n1 → Fin n2 → Fin n3 → R) = M := by
  funext k l
  simp only [x1909_06982_unfold3, x1909_06982_fold3, Prod.mk.eta, Equiv.apply_symm_apply]

theorem x1909_06982_uep_reconstruction_aux2 {R : Type*} {n1 n2 n3 : ℕ}
    (X : Fin n1 → Fin n2 → Fin n3 → R) :
    x1909_06982_fold3 (x1909_06982_unfold3 X) = X := by
  funext i j k
  simp [x1909_06982_unfold3, x1909_06982_fold3]

theorem x1909_06982_uep_reconstruction (n1 n2 n3 w : ℕ) (W : Matrix (Fin (w * n3)) (Fin n3) ℝ) (hW : W.transpose * W = 1) (X : Fin n1 → Fin n2 → Fin n3 → ℝ) : X = x1909_06982_fold3 (W.transpose * x1909_06982_unfold3 (x1909_06982_fold3 (W * x1909_06982_unfold3 X) : Fin n1 → Fin n2 → Fin (w * n3) → ℝ)) := by
  rw [x1909_06982_uep_reconstruction_aux1, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    x1909_06982_uep_reconstruction_aux2]
end

-- forge:entry x1909_06982_e_subproblem_soft_threshold kind=proved origin=paper
section
/- Eq. (27) (solution of E-subproblem) -/
theorem x1909_06982_e_subproblem_soft_threshold_aux1 (lam β x e : ℝ) (hlam : 0 ≤ lam) (hβ : 0 < β) :
    lam * |Real.sign x * max (|x| - lam / β) 0| + β / 2 * (x - Real.sign x * max (|x| - lam / β) 0) ^ 2
      ≤ lam * |e| + β / 2 * (x - e) ^ 2 := by
  set t := lam / β with ht
  have hl : lam = β * t := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := div_nonneg hlam hβ.le
  rw [hl]
  have he1 : e ≤ |e| := le_abs_self e
  have he2 : -e ≤ |e| := neg_le_abs e
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    rcases le_total (-x - t) 0 with h | h
    · rw [max_eq_right h]; simp
      nlinarith [mul_nonneg hβ.le (sq_nonneg e), mul_nonneg hβ.le (mul_nonneg (by linarith : (0:ℝ) ≤ t + x) (abs_nonneg e)), mul_nonneg hβ.le (mul_nonneg (by linarith : (0:ℝ) ≤ -x) (by linarith : (0:ℝ) ≤ |e| + e))]
    · rw [max_eq_left h, abs_of_nonpos (by linarith : -1 * (-x - t) ≤ (0:ℝ)) ]
      nlinarith [mul_le_mul_of_nonneg_left he2 (mul_nonneg hβ.le ht0), mul_nonneg hβ.le (sq_nonneg (x - e + t))]
  · subst hx; simp
    have : 0 ≤ t * |e| := mul_nonneg ht0 (abs_nonneg e)
    positivity
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    rcases le_total (x - t) 0 with h | h
    · rw [max_eq_right h]; simp
      nlinarith [mul_nonneg hβ.le (sq_nonneg e), mul_nonneg hβ.le (mul_nonneg (by linarith : (0:ℝ) ≤ t - x) (abs_nonneg e)), mul_nonneg hβ.le (mul_nonneg (by linarith : (0:ℝ) ≤ x) (by linarith : (0:ℝ) ≤ |e| - e))]
    · rw [max_eq_left h, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 * (x - t)) ]
      nlinarith [mul_le_mul_of_nonneg_left he1 (mul_nonneg hβ.le ht0), mul_nonneg hβ.le (sq_nonneg (x - e - t))]

theorem x1909_06982_e_subproblem_soft_threshold (n1 n2 n3 : ℕ) (lam β : ℝ) (hlam : 0 ≤ lam) (hβ : 0 < β) (O L Λ2 : Fin n1 → Fin n2 → Fin n3 → ℝ) : ∀ E : Fin n1 → Fin n2 → Fin n3 → ℝ, lam * (∑ i, ∑ j, ∑ k, |(fun i j k => Real.sign ((O - L + (1 / β) • Λ2) i j k) * max (|(O - L + (1 / β) • Λ2) i j k| - lam / β) 0 : Fin n1 → Fin n2 → Fin n3 → ℝ) i j k|) + β / 2 * (∑ i, ∑ j, ∑ k, (O - L - (fun i j k => Real.sign ((O - L + (1 / β) • Λ2) i j k) * max (|(O - L + (1 / β) • Λ2) i j k| - lam / β) 0 : Fin n1 → Fin n2 → Fin n3 → ℝ) + (1 / β) • Λ2) i j k ^ 2) ≤ lam * (∑ i, ∑ j, ∑ k, |E i j k|) + β / 2 * (∑ i, ∑ j, ∑ k, (O - L - E + (1 / β) • Λ2) i j k ^ 2) := by
  intro E
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have h := x1909_06982_e_subproblem_soft_threshold_aux1 lam β ((O - L + (1 / β) • Λ2) i j k) (E i j k) hlam hβ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  refine le_of_eq_of_le ?_ (le_of_le_of_eq h ?_) <;> ring
end

-- forge:entry x1909_06982_l_subproblem_solution kind=proved origin=paper
section
/- Eq. (26) (solution of L-subproblem) -/
open Matrix

theorem x1909_06982_l_subproblem_solution_aux1 {N n : ℕ} (W : Matrix (Fin N) (Fin n) ℝ)
    (hW : W.transpose * W = 1) (a : Fin N → ℝ) (b x : Fin n → ℝ) :
    let s := (1 / 2 : ℝ) • (W.transpose *ᵥ a) + (1 / 2 : ℝ) • b
    (W *ᵥ s - a) ⬝ᵥ (W *ᵥ s - a) + (b - s) ⬝ᵥ (b - s) ≤
      (W *ᵥ x - a) ⬝ᵥ (W *ᵥ x - a) + (b - x) ⬝ᵥ (b - x) := by
  intro s
  set d := x - s with hd
  have hx : x = s + d := by rw [hd]; abel
  have hWW : ∀ v : Fin n → ℝ, W.transpose *ᵥ (W *ᵥ v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hcross : (W *ᵥ s - a) ⬝ᵥ (W *ᵥ d) = (b - s) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub, hWW]
    congr 1
    funext m
    simp only [s, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add,
      Matrix.mulVec_smul, hWW]
    ring
  have e1 : W *ᵥ x - a = (W *ᵥ s - a) + W *ᵥ d := by
    rw [hx, Matrix.mulVec_add]; abel
  have e2 : b - x = (b - s) - d := by rw [hx]; abel
  rw [e1, e2]
  have c1 : (W *ᵥ d) ⬝ᵥ (W *ᵥ s - a) = (W *ᵥ s - a) ⬝ᵥ (W *ᵥ d) := dotProduct_comm _ _
  have c2 : d ⬝ᵥ (b - s) = (b - s) ⬝ᵥ d := dotProduct_comm _ _
  have h1 : 0 ≤ (W *ᵥ d) ⬝ᵥ (W *ᵥ d) := dotProduct_self_star_nonneg _ |>.trans_eq' rfl
  have h2 : 0 ≤ d ⬝ᵥ d := dotProduct_self_star_nonneg _ |>.trans_eq' rfl
  rw [add_dotProduct, dotProduct_add, dotProduct_add, c1, sub_dotProduct (b - s) d,
    dotProduct_sub (b - s) (b - s) d, dotProduct_sub d (b - s) d, c2, hcross]
  linarith

theorem x1909_06982_l_subproblem_solution (n1 n2 n3 w : ℕ) (W : Matrix (Fin (w * n3)) (Fin n3) ℝ) (hW : W.transpose * W = 1) (β : ℝ) (hβ : 0 < β) (O E : Fin n1 → Fin n2 → Fin n3 → ℝ) (V Λ1 : Fin n1 → Fin n2 → Fin (w * n3) → ℝ) (Λ2 : Fin n1 → Fin n2 → Fin n3 → ℝ) : ∀ L : Fin n1 → Fin n2 → Fin n3 → ℝ, β / 2 * (∑ i, ∑ j, ∑ k, ((x1909_06982_fold3 (W * x1909_06982_unfold3 ((1 / 2 : ℝ) • x1909_06982_fold3 (W.transpose * (x1909_06982_unfold3 V - (1 / β) • x1909_06982_unfold3 Λ1)) + (1 / 2 : ℝ) • (O - E + (1 / β) • Λ2) : Fin n1 → Fin n2 → Fin n3 → ℝ)) : Fin n1 → Fin n2 → Fin (w * n3) → ℝ) - V + (1 / β) • Λ1) i j k ^ 2) + β / 2 * (∑ i, ∑ j, ∑ k, (O - ((1 / 2 : ℝ) • x1909_06982_fold3 (W.transpose * (x1909_06982_unfold3 V - (1 / β) • x1909_06982_unfold3 Λ1)) + (1 / 2 : ℝ) • (O - E + (1 / β) • Λ2) : Fin n1 → Fin n2 → Fin n3 → ℝ) - E + (1 / β) • Λ2) i j k ^ 2) ≤ β / 2 * (∑ i, ∑ j, ∑ k, ((x1909_06982_fold3 (W * x1909_06982_unfold3 L) : Fin n1 → Fin n2 → Fin (w * n3) → ℝ) - V + (1 / β) • Λ1) i j k ^ 2) + β / 2 * (∑ i, ∑ j, ∑ k, (O - L - E + (1 / β) • Λ2) i j k ^ 2) := by
  intro L
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := x1909_06982_l_subproblem_solution_aux1 W hW (fun k => V i j k - 1 / β * Λ1 i j k)
    (fun m => O i j m - E i j m + 1 / β * Λ2 i j m) (L i j)
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.transpose_apply] at h
  simp only [x1909_06982_fold3, x1909_06982_unfold3, Matrix.mul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Equiv.symm_apply_apply, smul_eq_mul]
  convert h using 2 <;> first | rfl | (apply Finset.sum_congr rfl; intro k _; ring)
end

-- forge:entry x1909_06982_x_subproblem_solution kind=proved origin=paper
section
/- Eq. (19) (solution of X-subproblem (17)) -/
open Matrix

theorem x1909_06982_x_subproblem_solution_aux1 {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (W : Matrix m n ℝ) (hW : W.transpose * W = 1) (Y : Matrix n p ℝ) (B : Matrix m p ℝ) :
    (W * Y - B).transpose * (W * Y - B)
      = (Y - W.transpose * B).transpose * (Y - W.transpose * B) + B.transpose * B
        - (W.transpose * B).transpose * (W.transpose * B) := by
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W.transpose W Y, hW, Matrix.one_mul]
  abel

theorem x1909_06982_x_subproblem_solution_aux2 {m p : Type*} [Fintype m] [Fintype p]
    (M : Matrix m p ℝ) : ∑ a, ∑ b, M a b ^ 2 = (M.transpose * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

theorem x1909_06982_x_subproblem_solution_aux3 {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (W : Matrix m n ℝ) (hW : W.transpose * W = 1) (Y : Matrix n p ℝ) (B : Matrix m p ℝ) :
    ∑ a, ∑ b, (W * Y - B) a b ^ 2
      = ∑ a, ∑ b, (Y - W.transpose * B) a b ^ 2 + ((B.transpose * B).trace
        - ((W.transpose * B).transpose * (W.transpose * B)).trace) := by
  rw [x1909_06982_x_subproblem_solution_aux2, x1909_06982_x_subproblem_solution_aux2,
    x1909_06982_x_subproblem_solution_aux1 W hW, Matrix.trace_sub, Matrix.trace_add]
  ring

theorem x1909_06982_x_subproblem_solution (n1 n2 n3 w : ℕ) (W : Matrix (Fin (w * n3)) (Fin n3) ℝ) (hW : W.transpose * W = 1) (β : ℝ) (hβ : 0 < β) (Ω : Finset (Fin n1 × Fin n2 × Fin n3)) (O : Fin n1 → Fin n2 → Fin n3 → ℝ) (V Λ : Fin n1 → Fin n2 → Fin (w * n3) → ℝ) : (∀ i j k, (i, j, k) ∈ Ω → (fun i j k => (if (i, j, k) ∈ Ω then 0 else x1909_06982_fold3 (W.transpose * (x1909_06982_unfold3 V - (1 / β) • x1909_06982_unfold3 Λ)) i j k) + (if (i, j, k) ∈ Ω then O i j k else 0) : Fin n1 → Fin n2 → Fin n3 → ℝ) i j k = O i j k) ∧ ∀ X : Fin n1 → Fin n2 → Fin n3 → ℝ, (∀ i j k, (i, j, k) ∈ Ω → X i j k = O i j k) → β / 2 * ∑ a, ∑ b, (W * x1909_06982_unfold3 (fun i j k => (if (i, j, k) ∈ Ω then 0 else x1909_06982_fold3 (W.transpose * (x1909_06982_unfold3 V - (1 / β) • x1909_06982_unfold3 Λ)) i j k) + (if (i, j, k) ∈ Ω then O i j k else 0) : Fin n1 → Fin n2 → Fin n3 → ℝ) - (x1909_06982_unfold3 V - (1 / β) • x1909_06982_unfold3 Λ)) a b ^ 2 ≤ β / 2 * ∑ a, ∑ b, (W * x1909_06982_unfold3 X - (x1909_06982_unfold3 V - (1 / β) • x1909_06982_unfold3 Λ)) a b ^ 2 := by
  refine ⟨fun i j k h => by simp [h], fun X hX => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [x1909_06982_x_subproblem_solution_aux3 W hW, x1909_06982_x_subproblem_solution_aux3 W hW]
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  simp only [Matrix.sub_apply, x1909_06982_unfold3, x1909_06982_fold3, Prod.mk.eta,
    Equiv.apply_symm_apply]
  split_ifs with h
  · rw [hX _ _ _ h]; simp
  · simp; positivity
end

-- forge:entry x1909_06982_thm2_1_tsvd_s1h1 kind=proved origin=decomposition
section
/- x1909_06982_thm2_1_tsvd 的证明骨架中第 1 个空洞 -/
theorem x1909_06982_thm2_1_tsvd_s1h1 : ∀ (n3 : ℕ) {a b c : ℕ} (X : Fin a → Fin b → Fin n3 → ℝ) (Y : Fin b → Fin c → Fin n3 → ℝ) (k : Fin n3), ((Matrix.of : (Fin a → Fin c → ℂ) → Matrix (Fin a) (Fin c) ℂ) fun (i : Fin a) (j : Fin c) => x1909_06982_fourierTensor (x1909_06982_tprod X Y) i j k) = ((Matrix.of : (Fin a → Fin b → ℂ) → Matrix (Fin a) (Fin b) ℂ) fun (i : Fin a) (j : Fin b) => x1909_06982_fourierTensor X i j k) * (Matrix.of : (Fin b → Fin c → ℂ) → Matrix (Fin b) (Fin c) ℂ) fun (i : Fin b) (j : Fin c) => x1909_06982_fourierTensor Y i j k := by
  intro n3 a b c X Y k
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  exact x1909_06982_tprod_iff_blockdiag_mul_aux2 a b c n3 X Y i j k
end

-- forge:entry x1909_06982_thm2_1_tsvd_s1h3 kind=proved origin=decomposition
section
/- x1909_06982_thm2_1_tsvd 的证明骨架中第 3 个空洞 -/
theorem x1909_06982_thm2_1_tsvd_s1h3 : ∀ (n3 a : ℕ) (k : Fin n3), ((Matrix.of : (Fin a → Fin a → ℂ) → Matrix (Fin a) (Fin a) ℂ) fun (i j : Fin a) => x1909_06982_fourierTensor (x1909_06982_identityTensor a n3) i j k) = 1 := by
  intro n3 a k
  have hn : 0 < n3 := k.pos
  ext i j
  simp only [Matrix.of_apply, x1909_06982_fourierTensor, x1909_06982_mode3Prod,
    x1909_06982_identityTensor, x1909_06982_dftMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n3)]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp
end

-- forge:entry x1909_06982_ftnn_convex_envelope kind=disproved origin=paper
section
/- Sec. III-B claim (convex envelope) -/
theorem x1909_06982_ftnn_convex_envelope_aux1 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (a : n) (ha : ∀ x, x = a) (b : m) (hb : ∀ x, x = b) :
    x1909_06982_nuclearNorm A = ‖A b a‖ := by
  have hsub : ∀ f : n → ℂ, ∑ x, f x = f a := fun f =>
    Fintype.sum_eq_single a (fun x hx => absurd (ha x) hx)
  have hsubm : ∀ f : m → ℂ, ∑ x, f x = f b := fun f =>
    Fintype.sum_eq_single b (fun x hx => absurd (hb x) hx)
  have hsubr : ∀ f : n → ℝ, ∑ x, f x = f a := fun f =>
    Fintype.sum_eq_single a (fun x hx => absurd (ha x) hx)
  have ht := (Matrix.isHermitian_conjTranspose_mul_self A).trace_eq_sum_eigenvalues
  unfold x1909_06982_nuclearNorm
  rw [hsubr]
  rw [Matrix.trace, hsub, hsub, Matrix.diag_apply, Matrix.mul_apply, hsubm] at ht
  have h1 : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues a = ‖A b a‖ ^ 2 := by
    have := congrArg RCLike.re ht
    rw [RCLike.ofReal_re] at this
    rw [← this, Matrix.conjTranspose_apply, RCLike.re_to_complex, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    simp
  rw [h1, Real.sqrt_sq (norm_nonneg _)]

theorem x1909_06982_ftnn_convex_envelope_disproof : ¬ (∀ (n1 n2 n3 w : ℕ) (W : Matrix (Fin (w * n3)) (Fin n3) ℝ) (hW : W.transpose * W = 1), ConvexOn ℝ Set.univ (fun X : Fin n1 → Fin n2 → Fin n3 → ℝ => x1909_06982_FTNN W X) ∧ (∀ X : Fin n1 → Fin n2 → Fin n3 → ℝ, x1909_06982_FTNN W X ≤ ∑ k, (x1909_06982_frameletMultiRank W X k : ℝ)) ∧ ∀ g : (Fin n1 → Fin n2 → Fin n3 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ X, g X ≤ ∑ k, (x1909_06982_frameletMultiRank W X k : ℝ)) → ∀ X, g X ≤ x1909_06982_FTNN W X) := by
  intro h
  have hW : Matrix.transpose (Matrix.of fun _ _ => (1:ℝ) : Matrix (Fin (1 * 1)) (Fin 1) ℝ) * (Matrix.of fun _ _ => (1:ℝ) : Matrix (Fin (1 * 1)) (Fin 1) ℝ) = 1 := by
    ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.one_apply]
  have h2 := (h 1 1 1 1 _ hW).2.1 (fun _ _ _ => 2)
  have hr : ∀ k, (x1909_06982_frameletMultiRank (Matrix.of fun _ _ => (1:ℝ) : Matrix (Fin (1 * 1)) (Fin 1) ℝ)
      (fun _ _ _ => (2:ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ) k : ℝ) ≤ 1 := by
    intro k
    unfold x1909_06982_frameletMultiRank
    exact_mod_cast (Matrix.rank_le_width _).trans (le_of_eq (Fintype.card_fin 1))
  have hs : ∑ k, (x1909_06982_frameletMultiRank (Matrix.of fun _ _ => (1:ℝ) : Matrix (Fin (1 * 1)) (Fin 1) ℝ)
      (fun _ _ _ => (2:ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ) k : ℝ) ≤ 1 := by
    simpa [Fintype.sum_unique] using hr 0
  have hf : x1909_06982_FTNN (Matrix.of fun _ _ => (1:ℝ) : Matrix (Fin (1 * 1)) (Fin 1) ℝ)
      (fun _ _ _ => (2:ℝ) : Fin 1 → Fin 1 → Fin 1 → ℝ) = 2 := by
    unfold x1909_06982_FTNN
    have hu : ∀ x : Fin 1 × Fin (1 * 1), x = (0, 0) := by
      rintro ⟨x, y⟩
      have h1 : x = 0 := Subsingleton.elim _ _
      have h2 : y = 0 := Fin.ext (by have := y.isLt; simp at this; omega)
      rw [h1, h2]
    rw [x1909_06982_ftnn_convex_envelope_aux1 _ (0, 0) hu (0, 0) hu]
    simp [Matrix.blockDiagonal_apply, x1909_06982_mode3Prod]
    simp [Matrix.blockDiagonal]
  linarith
end

end Mathlib2
