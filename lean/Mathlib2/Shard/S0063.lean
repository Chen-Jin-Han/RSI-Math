/- Mathlib2 分片 63（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0062
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x2606_19046_prop4_2 kind=proved origin=paper
section
/- Proposition IV.2 -/
open Matrix

theorem x2606_19046_prop4_2_aux1 {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (hL : L * L⁻¹ = 1) (f : Fin n3 → Matrix (Fin n1) (Fin n2) ℂ) (i : Fin n3) :
    x2606_19046_transSlice L (fun a b c => ∑ i', L⁻¹ c i' * f i' a b) i = f i := by
  ext a b
  simp only [x2606_19046_transSlice, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ i' : Fin n3, ∑ j, L i j * (L⁻¹ j i' * f i' a b) = (L * L⁻¹) i i' * f i' a b := by
    intro i'
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [this, hL, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem x2606_19046_prop4_2_aux2 {m n m' : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (N : Matrix (Fin m') (Fin n) ℂ)
    (h : (Mᴴ * M).charpoly = (Nᴴ * N).charpoly) (j : ℕ) :
    x2606_19046_matSV M j = x2606_19046_matSV N j := by
  unfold x2606_19046_matSV
  have he : (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ =
      (Matrix.isHermitian_conjTranspose_mul_self N).eigenvalues₀ := by
    rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, h]
  rw [he]

theorem x2606_19046_prop4_2_aux3 {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ) (hU : Uᴴ * U = 1) (j : ℕ) :
    x2606_19046_matSV (U * M) j = x2606_19046_matSV M j := by
  apply x2606_19046_prop4_2_aux2
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

theorem x2606_19046_prop4_2_aux4 {m n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ) (hV : Vᴴ * V = 1) (j : ℕ) :
    x2606_19046_matSV (M * Vᴴ) j = x2606_19046_matSV M j := by
  apply x2606_19046_prop4_2_aux2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]

theorem x2606_19046_prop4_2_aux5 {n1 n2 n1' n2' n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (ℓ p : ℝ) (k : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℂ) (B : Fin n1' → Fin n2' → Fin n3 → ℂ)
    (hmin : min n1 n2 = min n1' n2')
    (h : ∀ i j, x2606_19046_matSV (x2606_19046_transSlice L A i) j =
      x2606_19046_matSV (x2606_19046_transSlice L B i) j) :
    x2606_19046_tnpk L ℓ p k A = x2606_19046_tnpk L ℓ p k B := by
  have ht : ∀ j, x2606_19046_tsv L ℓ A j = x2606_19046_tsv L ℓ B j := by
    intro j; unfold x2606_19046_tsv; simp only [h]
  unfold x2606_19046_tnpk x2606_19046_tnn x2606_19046_kyFanPK
  simp only [ht, hmin]

theorem x2606_19046_prop4_2 (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (p : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ min n1 n2) (hp : 1 ≤ p) (A : (Fin n1 → Fin n2 → Fin n3 → ℝ)) (Pt : Fin n1 → Fin n1 → Fin n3 → ℝ) (Q : Fin n2 → Fin n2 → Fin n3 → ℝ) (hP : x2606_19046_isOrthTensor L (x2606_19046_toC Pt)) (hQ : x2606_19046_isOrthTensor L (x2606_19046_toC Q)) : x2606_19046_tnpk L ℓ p k (x2606_19046_toC A) = x2606_19046_tnpk L ℓ p k (x2606_19046_tprod L (x2606_19046_toC Pt) (x2606_19046_toC A)) ∧ x2606_19046_tnpk L ℓ p k (x2606_19046_toC A) = x2606_19046_tnpk L ℓ p k (x2606_19046_tprod L (x2606_19046_toC A) (x2606_19046_ttranspose L (x2606_19046_toC Q))) ∧ x2606_19046_tnpk L ℓ p k (x2606_19046_toC A) = x2606_19046_tnpk L ℓ p k (x2606_19046_tprod L (x2606_19046_tprod L (x2606_19046_toC Pt) (x2606_19046_toC A)) (x2606_19046_ttranspose L (x2606_19046_toC Q))) := by
  have hinv : L * L⁻¹ = 1 := by
    have : L * ((ℓ : ℂ)⁻¹ • Lᴴ) = 1 := by
      rw [Matrix.mul_smul, hL.2, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hℓ.ne'), one_smul]
    exact Matrix.mul_nonsing_inv L (Matrix.isUnit_det_of_right_inverse this)
  have sP : ∀ (n2' : ℕ) (B : Fin n1 → Fin n2' → Fin n3 → ℂ) i,
      x2606_19046_transSlice L (x2606_19046_tprod L (x2606_19046_toC Pt) B) i =
        x2606_19046_transSlice L (x2606_19046_toC Pt) i * x2606_19046_transSlice L B i :=
    fun _ B i => x2606_19046_prop4_2_aux1 L hinv _ i
  have sQ : ∀ (n1' : ℕ) (B : Fin n1' → Fin n2 → Fin n3 → ℂ) i,
      x2606_19046_transSlice L (x2606_19046_tprod L B (x2606_19046_ttranspose L (x2606_19046_toC Q))) i =
        x2606_19046_transSlice L B i * (x2606_19046_transSlice L (x2606_19046_toC Q) i)ᴴ := by
    intro _ B i
    refine (x2606_19046_prop4_2_aux1 L hinv (fun i => x2606_19046_transSlice L B i *
      x2606_19046_transSlice L (x2606_19046_ttranspose L (x2606_19046_toC Q)) i) i).trans ?_
    congr 1
    exact x2606_19046_prop4_2_aux1 L hinv (fun i => (x2606_19046_transSlice L (x2606_19046_toC Q) i)ᴴ) i
  refine ⟨?_, ?_, ?_⟩
  · refine x2606_19046_prop4_2_aux5 L ℓ p k _ _ rfl (fun i j => ?_)
    rw [sP, x2606_19046_prop4_2_aux3 _ _ (hP i).1]
  · refine x2606_19046_prop4_2_aux5 L ℓ p k _ _ rfl (fun i j => ?_)
    rw [sQ, x2606_19046_prop4_2_aux4 _ _ (hQ i).1]
  · refine x2606_19046_prop4_2_aux5 L ℓ p k _ _ rfl (fun i j => ?_)
    rw [sQ, sP, x2606_19046_prop4_2_aux4 _ _ (hQ i).1, x2606_19046_prop4_2_aux3 _ _ (hP i).1]
end

-- forge:entry x2606_19046_property4_1_iii kind=disproved origin=paper
section
/- Property IV.1 (III) -/
theorem x2606_19046_property4_1_iii_aux1 (M : Matrix (Fin 1) (Fin 1) ℂ) (hM : M.IsHermitian)
    (h : 0 < Fintype.card (Fin 1)) : ((hM.eigenvalues₀ ⟨0, h⟩ : ℝ) : ℂ) = M 0 0 := by
  have ht := hM.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_one, Matrix.trace_fin_one] at ht
  rw [ht]
  unfold Matrix.IsHermitian.eigenvalues
  congr 2
  haveI : Subsingleton (Fin (Fintype.card (Fin 1))) := by rw [Fintype.card_fin]; infer_instance
  exact Subsingleton.elim _ _

theorem x2606_19046_property4_1_iii_disproof : ¬ (∀ (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (X : (Fin n1 → Fin n2 → Fin n3 → ℝ)), x2606_19046_kyFanPK L ℓ 2 (min n1 n2) (x2606_19046_toC X) = x2606_19046_frob (x2606_19046_toC X)) := by
  intro h
  have hL1 : Matrix.conjTranspose (!![2] : Matrix (Fin 1) (Fin 1) ℂ) * !![2]
      = ((4:ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]; norm_num
  have hL2 : (!![2] : Matrix (Fin 1) (Fin 1) ℂ) * Matrix.conjTranspose !![2]
      = ((4:ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]; norm_num
  have H := h 1 1 1 !![2] 4 (by norm_num) ⟨hL1, hL2⟩ (fun _ _ _ => 1)
  have hsv : x2606_19046_matSV (x2606_19046_transSlice (!![2] : Matrix (Fin 1) (Fin 1) ℂ)
      (x2606_19046_toC (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => (1:ℝ))) 0) 0 = 2 := by
    unfold x2606_19046_matSV
    rw [dif_pos (by simp)]
    have he := x2606_19046_property4_1_iii_aux1 _
      (Matrix.isHermitian_conjTranspose_mul_self (x2606_19046_transSlice (!![2] : Matrix (Fin 1) (Fin 1) ℂ)
      (x2606_19046_toC (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => (1:ℝ))) 0)) (by simp)
    have h4 : (Matrix.isHermitian_conjTranspose_mul_self (x2606_19046_transSlice (!![2] : Matrix (Fin 1) (Fin 1) ℂ)
      (x2606_19046_toC (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => (1:ℝ))) 0)).eigenvalues₀ ⟨0, by simp⟩ = 4 := by
      apply Complex.ofReal_injective
      rw [he]
      simp [Matrix.mul_apply, x2606_19046_transSlice, x2606_19046_toC]
      norm_num
    rw [h4]
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold x2606_19046_kyFanPK x2606_19046_tsv x2606_19046_frob at H
  simp only [Fin.sum_univ_one, min_self, Finset.sum_range_one] at H
  rw [show (0 : Fin 1) = 0 from rfl] at H
  rw [hsv] at H
  simp [x2606_19046_toC] at H
  norm_num at H
end

-- forge:entry x2606_19046_lem4_1 kind=proved origin=paper
section
/- Lemma IV.1 -/
theorem x2606_19046_lem4_1_aux1 {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) (j : ℕ) : 0 ≤ x2606_19046_tsv L ℓ A j := by
  unfold x2606_19046_tsv
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  unfold x2606_19046_matSV
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

theorem x2606_19046_lem4_1 (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) {V : Type*} [AddCommGroup V] [Module ℝ V] (F : (Fin n1 → Fin n2 → Fin n3 → ℝ) →ₗ[ℝ] V) (r : ℕ) (hr : 0 < r) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hN : x2606_19046_nsp L ℓ F r s) : ∀ W ∈ LinearMap.ker F, W ≠ 0 → ∀ k : ℕ, k ≤ r → x2606_19046_kyFan L ℓ k (x2606_19046_toC W) ≤ ∑ j ∈ Finset.range r, x2606_19046_tsv L ℓ (x2606_19046_toC W) j ∧ ∑ j ∈ Finset.range r, x2606_19046_tsv L ℓ (x2606_19046_toC W) j ≤ s * ∑ j ∈ Finset.Ico r (min n1 n2), x2606_19046_tsv L ℓ (x2606_19046_toC W) j ∧ ∑ j ∈ Finset.Ico r (min n1 n2), x2606_19046_tsv L ℓ (x2606_19046_toC W) j - ∑ j ∈ Finset.range r, x2606_19046_tsv L ℓ (x2606_19046_toC W) j ≥ (1 - s) * ∑ j ∈ Finset.Ico r (min n1 n2), x2606_19046_tsv L ℓ (x2606_19046_toC W) j := by
  intro W hW hW0 k hk
  have hB := hN W hW hW0
  refine ⟨?_, hB, by linarith⟩
  unfold x2606_19046_kyFan
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro j _ _
    exact x2606_19046_lem4_1_aux1 L ℓ hℓ _ j
end

-- forge:entry x2606_19046_prop4_1 kind=proved origin=paper
section
/- Proposition IV.1 -/
open Polynomial

theorem x2606_19046_prop4_1_aux1 {n : ℕ} (f g : Fin n → ℝ) (hf : Antitone f) (hg : Antitone g)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) : f = g := by
  have hp : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]
    simpa [Fin.univ_val_map] using h
  have := List.Perm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr hf)
    (List.sortedGE_ofFn_iff.mpr hg) hp
  exact List.ofFn_injective this

theorem x2606_19046_prop4_1_aux2 {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]
    (H K : Matrix m m 𝕜) (hH : H.IsHermitian) (hK : K.IsHermitian) (r : ℝ) (hr : 0 ≤ r)
    (hKH : K = (r : 𝕜) • H) : hK.eigenvalues₀ = fun i => r * hH.eigenvalues₀ i := by
  have hc : K.charpoly = ∏ i, (X - C (((r * hH.eigenvalues i : ℝ)) : 𝕜)) := by
    rw [hKH]
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [← Matrix.diagonal_smul, Matrix.charpoly_diagonal, Function.comp_def]
  have hroots : K.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ (fun i => r * hH.eigenvalues₀ i)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      have e : (fun i => ((r * hH.eigenvalues i : ℝ) : 𝕜)) =
          (RCLike.ofReal ∘ (fun i => r * hH.eigenvalues₀ i)) ∘
            (Fintype.equivOfCardEq (Fintype.card_fin _)).symm := rfl
      rw [e, ← Multiset.map_map]
      congr 1
      simp
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
  rw [hK.roots_charpoly_eq_eigenvalues₀, ← Multiset.map_map, ← Multiset.map_map (g := RCLike.ofReal)] at hroots
  have := Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜)) hroots
  exact x2606_19046_prop4_1_aux1 _ _ hK.eigenvalues₀_antitone
    (fun a b hab => mul_le_mul_of_nonneg_left (hH.eigenvalues₀_antitone hab) hr) this

theorem x2606_19046_prop4_1_aux3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (c : ℝ) (j : ℕ) :
    x2606_19046_matSV ((c : ℂ) • M) j = |c| * x2606_19046_matSV M j := by
  unfold x2606_19046_matSV
  split_ifs with h
  · have heq : ((c : ℂ) • M).conjTranspose * ((c : ℂ) • M) =
        (((c ^ 2 : ℝ)) : ℂ) • (M.conjTranspose * M) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp [Complex.conj_ofReal, sq]
    rw [x2606_19046_prop4_1_aux2 _ _ (Matrix.isHermitian_conjTranspose_mul_self M) _ (c ^ 2)
      (sq_nonneg c) heq]
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  · simp

theorem x2606_19046_prop4_1_aux4 {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (X : Fin n1 → Fin n2 → Fin n3 → ℂ) (c : ℝ) (j : ℕ) :
    x2606_19046_tsv L ℓ ((c : ℂ) • X) j = |c| * x2606_19046_tsv L ℓ X j := by
  unfold x2606_19046_tsv
  have hs : ∀ i, x2606_19046_transSlice L ((c : ℂ) • X) i =
      (c : ℂ) • x2606_19046_transSlice L X i := by
    intro i
    ext a b
    simp [x2606_19046_transSlice, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  simp only [hs, x2606_19046_prop4_1_aux3, ← Finset.mul_sum]
  ring

theorem x2606_19046_prop4_1_aux5 {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (X : Fin n1 → Fin n2 → Fin n3 → ℂ) (j : ℕ) :
    0 ≤ x2606_19046_tsv L ℓ X j := by
  unfold x2606_19046_tsv
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => ?_))
  unfold x2606_19046_matSV
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

theorem x2606_19046_prop4_1_aux6 {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (p : ℝ) (hp : 0 < p) (k : ℕ) (X : Fin n1 → Fin n2 → Fin n3 → ℂ) (c : ℝ) (hc : c ≠ 0) :
    x2606_19046_tnpk L ℓ p k ((c : ℂ) • X) = x2606_19046_tnpk L ℓ p k X := by
  unfold x2606_19046_tnpk x2606_19046_tnn x2606_19046_kyFanPK
  simp only [x2606_19046_prop4_1_aux4]
  have h1 : ∀ j ∈ Finset.range k, (|c| * x2606_19046_tsv L ℓ X j) ^ p =
      |c| ^ p * x2606_19046_tsv L ℓ X j ^ p := fun j _ =>
    Real.mul_rpow (abs_nonneg c) (x2606_19046_prop4_1_aux5 L ℓ hℓ X j)
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.mul_sum,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg (fun j _ =>
      Real.rpow_nonneg (x2606_19046_prop4_1_aux5 L ℓ hℓ X j) _)),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

theorem x2606_19046_prop4_1 (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (p : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ min n1 n2) (hp : 1 ≤ p) (A : (Fin n1 → Fin n2 → Fin n3 → ℝ)) (c : ℝ) (hc : c ≠ 0) : x2606_19046_tnpk L ℓ p k (x2606_19046_toC A) = x2606_19046_tnpk L ℓ p k (x2606_19046_toC (c • A)) := by
  have : x2606_19046_toC (c • A) = (c : ℂ) • x2606_19046_toC A := by
    funext a b d
    simp [x2606_19046_toC]
  rw [this, x2606_19046_prop4_1_aux6 L ℓ hℓ p (by linarith) k _ c hc]
end

-- forge:entry x2606_19046_thm3_2 kind=disproved origin=paper
section
/- Theorem III.2 -/
theorem x2606_19046_thm3_2_disproof : ¬ (∀ (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (p : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ min n1 n2) (hp : 1 ≤ p) (lam : ℝ) (hlam : 0 < lam) (Y : (Fin n1 → Fin n2 → Fin n3 → ℝ)) (U : Fin n1 → Fin n1 → Fin n3 → ℝ) (SY : (Fin n1 → Fin n2 → Fin n3 → ℝ)) (V : Fin n2 → Fin n2 → Fin n3 → ℝ) (hU : x2606_19046_isOrthTensor L (x2606_19046_toC U)) (hV : x2606_19046_isOrthTensor L (x2606_19046_toC V)) (hSY : x2606_19046_isFDiag L (x2606_19046_toC SY)) (hY : x2606_19046_toC Y = x2606_19046_tprod L (x2606_19046_tprod L (x2606_19046_toC U) (x2606_19046_toC SY)) (x2606_19046_ttranspose L (x2606_19046_toC V))), ∃ SX Xs : (Fin n1 → Fin n2 → Fin n3 → ℝ), x2606_19046_isFDiag L (x2606_19046_toC SX) ∧ x2606_19046_toC Xs = x2606_19046_tprod L (x2606_19046_tprod L (x2606_19046_toC U) (x2606_19046_toC SX)) (x2606_19046_ttranspose L (x2606_19046_toC V)) ∧ 0 < x2606_19046_kyFanPK L ℓ p k (x2606_19046_toC Xs) ∧ (∀ X : (Fin n1 → Fin n2 → Fin n3 → ℝ), 0 < x2606_19046_kyFanPK L ℓ p k (x2606_19046_toC X) → lam / x2606_19046_kyFanPK L ℓ p k (x2606_19046_toC Xs) + 1 / 2 * x2606_19046_frob (x2606_19046_toC (Xs - Y)) ^ 2 ≤ lam / x2606_19046_kyFanPK L ℓ p k (x2606_19046_toC X) + 1 / 2 * x2606_19046_frob (x2606_19046_toC (X - Y)) ^ 2) ∧ (∀ σ : ℕ → ℝ, (∀ i j, i ≤ j → j < min n1 n2 → σ j ≤ σ i) → (∀ i, i < min n1 n2 → 0 ≤ σ i) → 0 < ∑ i ∈ Finset.range k, σ i ^ p → lam / (∑ i ∈ Finset.range k, x2606_19046_tsv L ℓ (x2606_19046_toC Xs) i ^ p) ^ (1 / p) + 1 / 2 * ∑ i ∈ Finset.range (min n1 n2), (x2606_19046_tsv L ℓ (x2606_19046_toC Xs) i - x2606_19046_tsv L ℓ (x2606_19046_toC Y) i) ^ 2 ≤ lam / (∑ i ∈ Finset.range k, σ i ^ p) ^ (1 / p) + 1 / 2 * ∑ i ∈ Finset.range (min n1 n2), (σ i - x2606_19046_tsv L ℓ (x2606_19046_toC Y) i) ^ 2)) := by
  intro h
  obtain ⟨SX, Xs, -, -, hpos, -⟩ := h 1 1 0 0 1 one_pos
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ 1 1 le_rfl (by simp) le_rfl 1 one_pos
    0 0 0 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (by funext a b c; exact c.elim0)
  simp [x2606_19046_kyFanPK, x2606_19046_tsv] at hpos
end

-- forge:entry x2606_19046_lemB_9 kind=disproved origin=paper
section
/- Lemma B.9 -/
theorem x2606_19046_lemB_9_disproof : ¬ (∀ (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (X : (Fin n1 → Fin n2 → Fin n3 → ℝ)) (r k : ℕ) (hr : x2606_19046_tubalRank L ℓ (x2606_19046_toC X) = r) (hk1 : 1 ≤ k) (hk2 : k ≤ min n1 n2), x2606_19046_frob (x2606_19046_toC X) ≥ 1 / Real.sqrt k * x2606_19046_kyFan L ℓ k (x2606_19046_toC X) ∧ x2606_19046_frob (x2606_19046_toC X) ≤ Real.sqrt r * x2606_19046_tspec L (x2606_19046_toC X)) := by
  intro h
  have hL1 : Matrix.conjTranspose (!![1/2] : Matrix (Fin 1) (Fin 1) ℂ) * !![1/2]
      = ((1/4:ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]; norm_num
  have hL2 : (!![1/2] : Matrix (Fin 1) (Fin 1) ℂ) * Matrix.conjTranspose !![1/2]
      = ((1/4:ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]; norm_num
  have H := (h 1 1 1 !![1/2] (1/4) (by norm_num) ⟨hL1, hL2⟩ (fun _ _ _ => 1) _ 1 rfl le_rfl
    (by simp)).1
  have hsv : x2606_19046_matSV (x2606_19046_transSlice (!![1/2] : Matrix (Fin 1) (Fin 1) ℂ)
      (x2606_19046_toC (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => (1:ℝ))) 0) 0 = 1/2 := by
    unfold x2606_19046_matSV
    rw [dif_pos (by simp)]
    have he := x2606_19046_property4_1_iii_aux1 _
      (Matrix.isHermitian_conjTranspose_mul_self (x2606_19046_transSlice (!![1/2] : Matrix (Fin 1) (Fin 1) ℂ)
      (x2606_19046_toC (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => (1:ℝ))) 0)) (by simp)
    have h4 : (Matrix.isHermitian_conjTranspose_mul_self (x2606_19046_transSlice (!![1/2] : Matrix (Fin 1) (Fin 1) ℂ)
      (x2606_19046_toC (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) => (1:ℝ))) 0)).eigenvalues₀ ⟨0, by simp⟩ = 1/4 := by
      apply Complex.ofReal_injective
      rw [he]
      simp [Matrix.mul_apply, x2606_19046_transSlice, x2606_19046_toC]
      norm_num
    rw [h4]
    rw [show (1/4:ℝ) = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold x2606_19046_kyFan x2606_19046_tsv x2606_19046_frob at H
  simp only [Fin.sum_univ_one, Finset.sum_range_one] at H
  rw [show (0 : Fin 1) = 0 from rfl] at H
  rw [hsv] at H
  simp [x2606_19046_toC] at H
  norm_num at H
end

-- forge:entry x2606_19046_lemB_10 kind=disproved origin=paper
section
/- Lemma B.10 -/
theorem x2606_19046_lemB_10_aux1 (M : Matrix (Fin 1) (Fin 1) ℂ) :
    x2606_19046_matSV M 0 = ‖M 0 0‖ := by
  unfold x2606_19046_matSV
  rw [dif_pos (by simp)]
  have hH := Matrix.isHermitian_conjTranspose_mul_self M
  have htr := hH.trace_eq_sum_eigenvalues
  have he : hH.eigenvalues₀ ⟨0, by simp⟩ = hH.eigenvalues 0 := by
    unfold Matrix.IsHermitian.eigenvalues
    congr 1
    apply Fin.ext; simp only [Fin.val_zero]; symm
    exact Nat.lt_one_iff.mp ((Fin.isLt _).trans_eq (Fintype.card_fin 1))
  rw [he]
  simp only [Fin.sum_univ_one, Matrix.trace_fin_one, Matrix.mul_apply,
    Matrix.conjTranspose_apply] at htr
  have hc : star (M 0 0) * M 0 0 = ((‖M 0 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
  rw [hc] at htr
  have h2 : hH.eigenvalues 0 = ‖M 0 0‖ ^ 2 := Complex.ofReal_injective (by exact htr.symm)
  rw [h2, Real.sqrt_sq (norm_nonneg _)]

theorem x2606_19046_lemB_10_disproof : ¬ (∀ (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ min n1 n2) (H1 H2 : (Fin n1 → Fin n2 → Fin n3 → ℝ)), |x2606_19046_kyFan L ℓ k (x2606_19046_toC H1) - x2606_19046_kyFan L ℓ k (x2606_19046_toC H2)| ≤ Real.sqrt k * x2606_19046_frob (x2606_19046_toC (H1 - H2))) := by
  intro h
  have hL : Matrix.conjTranspose (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1/2 : ℂ)) *
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1/2 : ℂ)) = (((1/4 : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1/2 : ℂ)) * Matrix.conjTranspose (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (1/2 : ℂ)) = (((1/4 : ℝ)) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    constructor <;> (ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num)
  have := h 1 1 1 _ (1/4) (by norm_num) hL 1 le_rfl (by simp) (fun _ _ _ => 1) (fun _ _ _ => 0)
  simp only [x2606_19046_kyFan, x2606_19046_tsv, x2606_19046_frob, x2606_19046_toC,
    Finset.sum_range_one, Fin.sum_univ_one, x2606_19046_lemB_10_aux1,
    x2606_19046_transSlice] at this
  norm_num at this
end

-- forge:entry x2606_19046_eq13_cubic kind=disproved origin=paper
section
/- Section V-A, case (III), Eq. (13) -/
theorem x2606_19046_eq13_cubic_disproof : ¬ (∀ (lam sF : ℝ) (hlam : 0 < lam) (hsF : 0 ≤ sF), (∃! F : ℝ, 0 < F ∧ F ^ 3 - sF * F ^ 2 - lam = 0) ∧ (∀ F : ℝ, F = x2606_19046_cbrt (lam / 2 + Real.sqrt ((lam / 2) ^ 2 - sF ^ 6 / 27)) + x2606_19046_cbrt (lam / 2 - Real.sqrt ((lam / 2) ^ 2 - sF ^ 6 / 27)) → F ^ 3 - sF * F ^ 2 - lam = 0)) := by
  intro h
  have h2 := (h 16 4 (by norm_num) (by norm_num)).2
  have hs : Real.sqrt (((16:ℝ) / 2) ^ 2 - 4 ^ 6 / 27) = 0 := Real.sqrt_eq_zero'.mpr (by norm_num)
  have hc : x2606_19046_cbrt 8 = 2 := by
    unfold x2606_19046_cbrt
    rw [if_pos (by norm_num)]
    rw [show (8:ℝ) = 2 ^ (3:ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have := h2 4 (by rw [hs]; norm_num [hc])
  norm_num at this
end

-- forge:entry x2606_19046_eq12_cubic kind=proved origin=paper
section
/- Section V-A, case (I), Eq. (12) -/
theorem x2606_19046_eq12_cubic_aux1 (x : ℝ) : x2606_19046_cbrt x ^ 3 = x := by
  unfold x2606_19046_cbrt
  have key : ∀ y : ℝ, 0 ≤ y → (y ^ ((1 : ℝ) / 3)) ^ 3 = y := by
    intro y hy
    have := Real.rpow_inv_natCast_pow hy (n := 3) (by norm_num)
    simpa [one_div] using this
  split_ifs with h
  · exact key x h
  · have := key (-x) (by linarith)
    rw [neg_pow, this]; ring

theorem x2606_19046_eq12_cubic_aux2 (x y : ℝ) (h : x ^ 3 = y ^ 3) : x = y := by
  have h2 : (x - y) * ((x + y / 2) ^ 2 + 3 / 4 * y ^ 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · have hy : y = 0 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    have hx : x = 0 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    rw [hx, hy]

theorem x2606_19046_eq12_cubic (k : ℕ) (hk : 1 ≤ k) (lam Sig : ℝ) (hlam : 0 < lam) (hSig : 0 ≤ Sig) : (∃! S : ℝ, 0 < S ∧ S ^ 3 - Sig * S ^ 2 - k * lam = 0) ∧ (∀ q Δ S : ℝ, q = -(k * lam) - 2 * Sig ^ 3 / 27 → Δ = (k : ℝ) ^ 2 * lam ^ 2 / 4 + k * lam * Sig ^ 3 / 27 → S = Sig / 3 + x2606_19046_cbrt (-q / 2 + Real.sqrt Δ) + x2606_19046_cbrt (-q / 2 - Real.sqrt Δ) → 0 < S ∧ S ^ 3 - Sig * S ^ 2 - k * lam = 0) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkl : 0 < (k : ℝ) * lam := by nlinarith
  have pos : ∀ S : ℝ, S ^ 3 - Sig * S ^ 2 - k * lam = 0 → Sig < S := by
    intro S hS
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (sq_nonneg S) (sub_nonneg.mpr hc)]
  have part2 : ∀ q Δ S : ℝ, q = -(k * lam) - 2 * Sig ^ 3 / 27 → Δ = (k : ℝ) ^ 2 * lam ^ 2 / 4 + k * lam * Sig ^ 3 / 27 → S = Sig / 3 + x2606_19046_cbrt (-q / 2 + Real.sqrt Δ) + x2606_19046_cbrt (-q / 2 - Real.sqrt Δ) → 0 < S ∧ S ^ 3 - Sig * S ^ 2 - k * lam = 0 := by
    intro q Δ S hq hΔ hS
    have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
    have hs := Real.sq_sqrt hΔ0
    set s := Real.sqrt Δ
    set a := x2606_19046_cbrt (-q / 2 + s)
    set b := x2606_19046_cbrt (-q / 2 - s)
    have ha : a ^ 3 = -q / 2 + s := x2606_19046_eq12_cubic_aux1 _
    have hb : b ^ 3 = -q / 2 - s := x2606_19046_eq12_cubic_aux1 _
    have hab3 : (a * b) ^ 3 = (Sig ^ 2 / 9) ^ 3 := by
      rw [mul_pow, ha, hb]; rw [hq] at *; nlinarith [hs, hΔ]
    have hab := x2606_19046_eq12_cubic_aux2 _ _ hab3
    have hroot : S ^ 3 - Sig * S ^ 2 - k * lam = 0 := by
      have e : S ^ 3 - Sig * S ^ 2 - k * lam
          = (a ^ 3 + b ^ 3 + q) + (3 * (a * b) - Sig ^ 2 / 3) * (a + b) + (-(k * lam) - 2 * Sig ^ 3 / 27 - q) := by
        rw [hS]; ring
      rw [e, ha, hb, hab, hq]; ring
    exact ⟨lt_of_le_of_lt hSig (pos S hroot), hroot⟩
  refine ⟨?_, part2⟩
  obtain ⟨h1, h2⟩ := part2 _ _ _ rfl rfl rfl
  refine ⟨_, ⟨h1, h2⟩, ?_⟩
  rintro T ⟨hT, hT2⟩
  set S := Sig / 3 + x2606_19046_cbrt (-(-(k * lam) - 2 * Sig ^ 3 / 27) / 2 + Real.sqrt ((k : ℝ) ^ 2 * lam ^ 2 / 4 + k * lam * Sig ^ 3 / 27)) + x2606_19046_cbrt (-(-(k * lam) - 2 * Sig ^ 3 / 27) / 2 - Real.sqrt ((k : ℝ) ^ 2 * lam ^ 2 / 4 + k * lam * Sig ^ 3 / 27))
  have pS := pos S h2
  have pT := pos T hT2
  have e : (T - S) * (T * (T - Sig) + S * (S - Sig) + T * S) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with h | h
  · linarith
  · nlinarith [mul_pos hT (sub_pos.mpr pT), mul_pos h1 (sub_pos.mpr pS), mul_pos hT h1]
end

-- forge:entry x2606_19046_lemA_1_s1h2 kind=proved origin=decomposition
section
/- x2606_19046_lemA_1 的证明骨架中第 2 个空洞 -/
open Matrix ComplexOrder

theorem x2606_19046_lemA_1_s1h2_aux1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : ℕ)
    (hj : m ≤ j) : x2606_19046_matSV M j = 0 := by
  unfold x2606_19046_matSV
  split_ifs with h
  · set hH := Matrix.isHermitian_conjTranspose_mul_self M
    rw [Real.sqrt_eq_zero']
    by_contra hpos
    push_neg at hpos
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have key : ∀ k : Fin (j+1), hH.eigenvalues (e ⟨k.1, by omega⟩) ≠ 0 := by
      intro k
      have h1 : hH.eigenvalues (e ⟨k.1, by omega⟩) = hH.eigenvalues₀ ⟨k.1, by omega⟩ := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [h1]
      have := hH.eigenvalues₀_antitone (show (⟨k.1, by omega⟩ : Fin (Fintype.card (Fin n))) ≤ ⟨j, h⟩ from by
        simp [Fin.le_def]; omega)
      linarith
    have hinj : Function.Injective (fun k : Fin (j+1) =>
        (⟨e ⟨k.1, by omega⟩, key k⟩ : {i // hH.eigenvalues i ≠ 0})) := by
      intro a b hab
      simp only [Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at hab
      exact Fin.ext hab
    have h1 := Fintype.card_le_of_injective _ hinj
    rw [← hH.rank_eq_card_non_zero_eigs, Matrix.rank_conjTranspose_mul_self] at h1
    have h2 := Matrix.rank_le_height M
    simp at h1
    omega
  · rfl

theorem x2606_19046_lemA_1_s1h2_aux2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : ℕ) :
    0 ≤ x2606_19046_matSV M j := by
  unfold x2606_19046_matSV
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

theorem x2606_19046_lemA_1_s1h2_aux3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k j : ℕ)
    (hkj : k ≤ j) : x2606_19046_matSV M j ≤ x2606_19046_matSV M k := by
  by_cases hj : j < Fintype.card (Fin n)
  · unfold x2606_19046_matSV
    rw [dif_pos hj, dif_pos (by omega)]
    apply Real.sqrt_le_sqrt
    apply Matrix.IsHermitian.eigenvalues₀_antitone
    simp [Fin.le_def]; omega
  · have : x2606_19046_matSV M j = 0 := by
      unfold x2606_19046_matSV; rw [dif_neg hj]
    rw [this]; exact x2606_19046_lemA_1_s1h2_aux2 M k

theorem x2606_19046_lemA_1_s1h2 : ∀ (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ), 0 < ℓ → L.conjTranspose * L = (↑ℓ : ℂ) • 1 ∧ L * L.conjTranspose = (↑ℓ : ℂ) • 1 → ∀ (X : Fin n1 → Fin n2 → Fin n3 → ℝ) (r k : ℕ), x2606_19046_tubalRank L ℓ (x2606_19046_toC X) = r → r ≤ min n1 n2 → ∀ (i : Fin n3) (j : ℕ), r ≤ j → x2606_19046_matSV (x2606_19046_transSlice L (x2606_19046_toC X) i) j = 0 := by
  intro n1 n2 n3 L ℓ hℓ _ X r _ hr _ i j hj
  by_cases hmin : min n1 n2 ≤ j
  · rcases le_total n1 n2 with h | h
    · exact x2606_19046_lemA_1_s1h2_aux1 _ j (by omega)
    · unfold x2606_19046_matSV
      rw [dif_neg (by simp; omega)]
  · push_neg at hmin
    set A := x2606_19046_toC X
    have hz : x2606_19046_tsv L ℓ A j = 0 := by
      by_contra hne
      have hpos : 0 < x2606_19046_tsv L ℓ A j := by
        have : 0 ≤ x2606_19046_tsv L ℓ A j := by
          unfold x2606_19046_tsv
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun i _ => x2606_19046_lemA_1_s1h2_aux2 _ j)
        exact lt_of_le_of_ne this (Ne.symm hne)
      have hsub : Finset.range (j+1) ⊆
          (Finset.range (min n1 n2)).filter (fun j => x2606_19046_tsv L ℓ A j ≠ 0) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have : x2606_19046_tsv L ℓ A j ≤ x2606_19046_tsv L ℓ A k := by
          unfold x2606_19046_tsv
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun i _ => x2606_19046_lemA_1_s1h2_aux3 _ k j (by omega)
        linarith
      have := Finset.card_le_card hsub
      unfold x2606_19046_tubalRank at hr
      rw [Finset.card_range] at this
      omega
    unfold x2606_19046_tsv at hz
    rcases mul_eq_zero.mp hz with h | h
    · have : (1/ℓ) ≠ 0 := by positivity
      exact absurd h this
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => x2606_19046_lemA_1_s1h2_aux2 _ j)).mp h i (Finset.mem_univ _)
end

-- forge:entry x2606_19046_lemA_2_s1h1_s1h2 kind=proved origin=decomposition
section
/- x2606_19046_lemA_2_s1h1 的证明骨架中第 2 个空洞 -/
theorem x2606_19046_lemA_2_s1h1_s1h2_aux1 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (a b : n) :
    inner ℂ (Matrix.toEuclideanLin M ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvectorBasis a))
      (Matrix.toEuclideanLin M ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvectorBasis b)) =
    if a = b then (((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues a : ℝ) : ℂ) else 0 := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self M
  have h1 : inner ℂ (Matrix.toEuclideanLin M (hH.eigenvectorBasis a))
      (Matrix.toEuclideanLin M (hH.eigenvectorBasis b)) =
      (hH.eigenvalues b : ℂ) * inner ℂ (hH.eigenvectorBasis a) (hH.eigenvectorBasis b) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hH.mulVec_eigenvectorBasis, dotProduct_smul, dotProduct_comm]
    simp [RCLike.real_smul_eq_coe_mul]
  rw [h1, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal]
  split_ifs with h
  · subst h; simp
  · simp


theorem x2606_19046_lemA_2_s1h1_s1h2_aux2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : ℕ)
    (hj : j < Fintype.card (Fin n)) :
    x2606_19046_matSV M j = Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨j, hj⟩)) := by
  unfold x2606_19046_matSV
  rw [dif_pos hj]
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

theorem x2606_19046_lemA_2_s1h1_s1h2_aux3 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (a : n) :
    ‖Matrix.toEuclideanLin M ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvectorBasis a)‖ =
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues a) := by
  have h := @norm_sq_eq_re_inner ℂ _ _ _ _
    (Matrix.toEuclideanLin M ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvectorBasis a))
  rw [x2606_19046_lemA_2_s1h1_s1h2_aux1, if_pos rfl] at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]
  congr 1

theorem x2606_19046_lemA_2_s1h1_s1h2 : ∀ (n1 n2 n3 : ℕ) (ℓ : ℝ) (r k m n k : ℕ) (A B : Matrix (Fin m) (Fin n) ℂ) (m n k : ℕ) (M : Matrix (Fin m) (Fin n) ℂ), ∃ (u : Fin k → EuclideanSpace ℂ (Fin m)) (v : Fin k → EuclideanSpace ℂ (Fin n)), (∀ (i j : Fin k), i ≠ j → inner ℂ (u i) (u j) = 0) ∧ (∀ (i : Fin k), ‖u i‖ ≤ 1) ∧ (∀ (i j : Fin k), i ≠ j → inner ℂ (v i) (v j) = 0) ∧ (∀ (i : Fin k), ‖v i‖ ≤ 1) ∧ ∑ j ∈ Finset.range k, x2606_19046_matSV M j = ∑ i : Fin k, (RCLike.re : ℂ → ℝ) (inner ℂ (u i) (((Matrix.toEuclideanLin : Matrix (Fin m) (Fin n) ℂ → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) M : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)) (v i))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ m n k M
  classical
  set hH := Matrix.isHermitian_conjTranspose_mul_self M with hHdef
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) with he
  have hc : ∀ i : ℕ, i < n → i < Fintype.card (Fin n) := fun i h => by simpa using h
  let w : ∀ i : Fin k, i.1 < n → Fin n := fun i h => e ⟨i.1, hc i.1 h⟩
  have hw : ∀ i j : Fin k, ∀ hi : i.1 < n, ∀ hj : j.1 < n, i ≠ j → w i hi ≠ w j hj := by
    intro i j hi hj hij heq
    apply hij
    have := e.injective heq
    simp only [Fin.mk.injEq] at this
    exact Fin.ext this
  have hsv : ∀ (i : Fin k) (hi : i.1 < n), x2606_19046_matSV M i.1 = Real.sqrt (hH.eigenvalues (w i hi)) :=
    fun i hi => x2606_19046_lemA_2_s1h1_s1h2_aux2 M i.1 (hc i.1 hi)
  refine ⟨fun i => if h : i.1 < n then (((x2606_19046_matSV M i.1)⁻¹ : ℝ) : ℂ) •
      Matrix.toEuclideanLin M (hH.eigenvectorBasis (w i h)) else 0,
    fun i => if h : i.1 < n then hH.eigenvectorBasis (w i h) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs with hi hj
    · rw [inner_smul_left, inner_smul_right, x2606_19046_lemA_2_s1h1_s1h2_aux1, if_neg (hw i j hi hj hij)]
      simp
    · simp
    · simp
    · simp
  · intro i
    dsimp only
    split_ifs with hi
    · rw [norm_smul, x2606_19046_lemA_2_s1h1_s1h2_aux3, ← hsv i hi]
      have h0 := x2606_19046_lemA_1_s1h2_aux2 M i.1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h0)]
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [inv_mul_cancel₀ h.ne']
    · simp
  · intro i j hij
    dsimp only
    split_ifs with hi hj
    · rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal, if_neg (hw i j hi hj hij)]
    · simp
    · simp
    · simp
  · intro i
    dsimp only
    split_ifs with hi
    · rw [hH.eigenvectorBasis.orthonormal.1]
    · simp
  · rw [Finset.sum_range (fun j => x2606_19046_matSV M j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    split_ifs with hi
    · rw [inner_smul_left, x2606_19046_lemA_2_s1h1_s1h2_aux1, if_pos rfl, hsv i hi]
      have h0 := Matrix.eigenvalues_conjTranspose_mul_self_nonneg M (w i hi)
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
      set lam := hH.eigenvalues (w i hi)
      rcases (Real.sqrt_nonneg lam).eq_or_lt with h | h
      · rw [← h]; simp
      · have key : (√lam)⁻¹ * lam = √lam := by
          rw [inv_mul_eq_iff_eq_mul₀ h.ne', ← sq, Real.sq_sqrt h0]
        rw [key]; simp
    · unfold x2606_19046_matSV
      rw [dif_neg (by simpa using hi)]
      simp
end

-- forge:entry x2606_19046_thm4_1_s1h1 kind=proved origin=decomposition
section
/- x2606_19046_thm4_1 的证明骨架中第 1 个空洞 -/
open ComplexOrder

theorem x2606_19046_thm4_1_s1h1_aux1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : ℕ) :
    0 ≤ x2606_19046_matSV M j := by
  unfold x2606_19046_matSV
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl _

theorem x2606_19046_thm4_1_s1h1_aux2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (hn : 0 < n)
    (hM : M ≠ 0) : 0 < x2606_19046_matSV M 0 := by
  unfold x2606_19046_matSV
  have h0 : 0 < Fintype.card (Fin n) := by simpa using hn
  rw [dif_pos h0]
  apply Real.sqrt_pos.mpr
  by_contra hle
  push_neg at hle
  apply hM
  have hH := Matrix.isHermitian_conjTranspose_mul_self M
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  have hz : hH.eigenvalues = 0 := by
    funext i
    have h1 : 0 ≤ hH.eigenvalues i := hPSD.eigenvalues_nonneg i
    have h2 : hH.eigenvalues i ≤ hH.eigenvalues₀ ⟨0, h0⟩ := by
      show hH.eigenvalues₀ _ ≤ _
      apply hH.eigenvalues₀_antitone
      exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    simp only [Pi.zero_apply]
    linarith
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (hH.eigenvalues_eq_zero_iff.mp hz)

theorem x2606_19046_thm4_1_s1h1 : ∀ (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ), 0 < ℓ → L.conjTranspose * L = (↑ℓ : ℂ) • 1 ∧ L * L.conjTranspose = (↑ℓ : ℂ) • 1 → ∀ {V : Type*} [inst : AddCommGroup V] [Module ℝ V] (k : ℕ), 1 ≤ k → ∀ (Y : Fin n1 → Fin n2 → Fin n3 → ℝ), Y ≠ 0 → 0 < x2606_19046_kyFan L ℓ k (x2606_19046_toC Y) := by
  intro n1 n2 n3 L ℓ hℓ hL V _ _ k hk Y hY
  obtain ⟨a, b, c, habc⟩ : ∃ a b c, Y a b c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hY (funext fun a => funext fun b => funext fun c => h a b c)
  have hn2 : 0 < n2 := Fin.pos b
  set v : Fin n3 → ℂ := fun c => (Y a b c : ℂ) with hv
  have hvne : v ≠ 0 := by
    intro h
    have := congrFun h c
    simp [hv] at this
    exact habc this
  obtain ⟨i, hi⟩ : ∃ i, x2606_19046_transSlice L (x2606_19046_toC Y) i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hvne
    have hLv : L.mulVec v = 0 := by
      funext i
      have := congrFun (congrFun (h i) a) b
      simpa [x2606_19046_transSlice, x2606_19046_toC, Matrix.mulVec, dotProduct, hv] using this
    have : L.conjTranspose.mulVec (L.mulVec v) = (ℓ : ℂ) • v := by
      rw [Matrix.mulVec_mulVec, hL.1, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hLv, Matrix.mulVec_zero] at this
    have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    exact (smul_eq_zero.mp this.symm).resolve_left hℓ'
  have htsv_nonneg : ∀ j, 0 ≤ x2606_19046_tsv L ℓ (x2606_19046_toC Y) j := fun j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => x2606_19046_thm4_1_s1h1_aux1 _ _)
  have htsv0 : 0 < x2606_19046_tsv L ℓ (x2606_19046_toC Y) 0 := by
    unfold x2606_19046_tsv
    apply mul_pos (by positivity)
    exact Finset.sum_pos' (fun i _ => x2606_19046_thm4_1_s1h1_aux1 _ _)
      ⟨i, Finset.mem_univ _, x2606_19046_thm4_1_s1h1_aux2 _ hn2 hi⟩
  unfold x2606_19046_kyFan
  calc 0 < x2606_19046_tsv L ℓ (x2606_19046_toC Y) 0 := htsv0
    _ ≤ _ := Finset.single_le_sum (fun j _ => htsv_nonneg j) (Finset.mem_range.mpr (by omega))
end

-- forge:entry x2606_19046_lemA_2_s1h1_s1h1 kind=proved origin=decomposition
section
/- x2606_19046_lemA_2_s1h1 的证明骨架中第 1 个空洞 -/


open Matrix ComplexOrder

theorem x2606_19046_lemA_2_s1h1_s1h1_aux1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (u : ι → E) (horth : ∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0)
    (hn : ∀ i, ‖u i‖ ≤ 1) (x : E) : ∑ i, ‖inner ℂ (u i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let e : {i // u i ≠ 0} → E := fun i => ((‖u i.1‖ : ℂ)⁻¹) • u i.1
  have hne : ∀ i : {i // u i ≠ 0}, (‖u i.1‖ : ℂ) ≠ 0 := fun i => by
    exact_mod_cast norm_ne_zero_iff.mpr i.2
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with h
    · subst h
      simp only [e, inner_self_eq_norm_sq_to_K]
      have hp : ‖u i.1‖ ≠ 0 := norm_ne_zero_iff.mpr i.2
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hp]; simp
    · have hij : i.1 ≠ j.1 := fun h' => h (Subtype.ext h')
      simp [e, inner_smul_left, inner_smul_right, horth _ _ hij]
  have h1 := he.sum_inner_products_le (s := Finset.univ) (x := x)
  have h2 : ∑ i, ‖inner ℂ (u i) x‖ ^ 2 = ∑ i : {i // u i ≠ 0}, ‖inner ℂ (u i.1) x‖ ^ 2 := by
    rw [← Finset.sum_filter_of_ne (p := fun i => u i ≠ 0)]
    · exact Finset.sum_subtype _ (by simp) _
    · intro i _ hi h0
      apply hi
      simp [h0]
  rw [h2]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [e, inner_smul_left, norm_mul, norm_inv, map_inv₀, Complex.conj_ofReal,
    Complex.norm_real, norm_norm]
  have hp : 0 < ‖u i.1‖ := norm_pos_iff.mpr i.2
  rw [← div_eq_inv_mul, le_div_iff₀ hp]
  exact mul_le_of_le_one_right (norm_nonneg _) (hn _)

theorem x2606_19046_lemA_2_s1h1_s1h1_aux2 (s : ℕ → ℝ) (hs : Antitone s) (hs0 : ∀ j, 0 ≤ s j)
    {N : ℕ} (k : ℕ) (c : Fin N → ℝ) (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
    (hck : ∑ t, c t ≤ k) : ∑ t, s t.1 * c t ≤ ∑ j ∈ Finset.range k, s j := by
  classical
  have e1 : ∑ t, s t.1 * c t = ∑ t, (s t.1 - s k) * c t + s k * ∑ t, c t := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : ∑ t : Fin N, (s t.1 - s k) * c t ≤ ∑ t : Fin N, (if t.1 < k then s t.1 - s k else 0) := by
    apply Finset.sum_le_sum
    intro t _
    split_ifs with h
    · have : 0 ≤ s t.1 - s k := by linarith [hs h.le]
      nlinarith [hc1 t, hc0 t]
    · push Not at h
      have : s t.1 - s k ≤ 0 := by linarith [hs h]
      nlinarith [hc0 t]
  have e3 : ∑ t : Fin N, (if t.1 < k then s t.1 - s k else 0)
      ≤ ∑ j ∈ Finset.range k, (s j - s k) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then s j - s k else 0), ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact hj.2
    · intro j hj _
      simp only [Finset.mem_range] at hj
      linarith [hs hj.le]
  have e4 : ∑ j ∈ Finset.range k, (s j - s k) + s k * k = ∑ j ∈ Finset.range k, s j := by
    rw [Finset.sum_sub_distrib]; simp; ring
  have : s k * ∑ t, c t ≤ s k * k := mul_le_mul_of_nonneg_left hck (hs0 k)
  linarith

theorem x2606_19046_lemA_2_s1h1_s1h1_aux3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M y)
      = inner ℂ x (Matrix.toEuclideanLin (Mᴴ * M) y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, dotProduct_comm (Mᴴ *ᵥ _), dotProduct_mulVec,
    dotProduct_comm]

theorem x2606_19046_lemA_2_s1h1_s1h1 : ∀ (n1 n2 n3 : ℕ) (ℓ : ℝ) (r k m n k : ℕ) (A B : Matrix (Fin m) (Fin n) ℂ) (m n k : ℕ) (M : Matrix (Fin m) (Fin n) ℂ) (u : Fin k → EuclideanSpace ℂ (Fin m)) (v : Fin k → EuclideanSpace ℂ (Fin n)), (∀ (i j : Fin k), i ≠ j → inner ℂ (u i) (u j) = 0) → (∀ (i : Fin k), ‖u i‖ ≤ 1) → (∀ (i j : Fin k), i ≠ j → inner ℂ (v i) (v j) = 0) → (∀ (i : Fin k), ‖v i‖ ≤ 1) → ∑ i : Fin k, (RCLike.re : ℂ → ℝ) (inner ℂ (u i) (((Matrix.toEuclideanLin : Matrix (Fin m) (Fin n) ℂ → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) M : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)) (v i))) ≤ ∑ j ∈ Finset.range k, x2606_19046_matSV M j := by
  intro _ _ _ _ _ _ _ _ _ _ _ m n k M u v hu hun hv hvn
  classical
  set hH := Matrix.isHermitian_conjTranspose_mul_self M with hHdef
  set b := hH.eigenvectorBasis with hb
  set lam := hH.eigenvalues with hlamdef
  have hlam : ∀ j, 0 ≤ lam j := (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  set T := Matrix.toEuclideanLin M with hT
  let σ : Fin n → ℝ := fun j => Real.sqrt (lam j)
  let w : Fin n → EuclideanSpace ℂ (Fin m) := fun j => T (b j)
  have hHb : ∀ j, Matrix.toEuclideanLin (Mᴴ * M) (b j) = (lam j : ℂ) • b j := by
    intro j
    have := hH.mulVec_eigenvectorBasis j
    ext t
    have := congrFun this t
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    convert this using 1
    simp [Complex.real_smul]
    rfl
  have hww : ∀ i j, inner ℂ (w i) (w j) = (lam j : ℂ) * inner ℂ (b i) (b j) := by
    intro i j
    simp only [w, T]
    rw [x2606_19046_lemA_2_s1h1_s1h1_aux3, hHb, inner_smul_right]
  have hwn : ∀ j, ‖w j‖ = σ j := by
    intro j
    have h1 := hww j j
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j] at h1
    have h2 : ‖w j‖ ^ 2 = lam j := by
      have h1' : ((‖w j‖ ^ 2 : ℝ) : ℂ) = ((lam j : ℝ) : ℂ) := by
        simp only [RCLike.ofReal_one, one_pow, mul_one] at h1
        push_cast
        exact h1
      exact_mod_cast h1'
    simp only [σ]
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  let f : Fin n → EuclideanSpace ℂ (Fin m) := fun j => ((σ j : ℂ)⁻¹) • w j
  have hwf : ∀ j, w j = (σ j : ℂ) • f j := by
    intro j
    by_cases h : σ j = 0
    · have : ‖w j‖ = 0 := by rw [hwn]; exact h
      rw [norm_eq_zero.mp this, h]; simp
    · simp only [f, smul_smul]
      rw [mul_inv_cancel₀ (by exact_mod_cast h), one_smul]
  have hfn : ∀ j, ‖f j‖ ≤ 1 := by
    intro j
    simp only [f]
    rw [norm_smul, norm_inv, Complex.norm_real, hwn, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases h : σ j = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hforth : ∀ i j, i ≠ j → inner ℂ (f i) (f j) = 0 := by
    intro i j hij
    simp only [f]
    rw [inner_smul_left, inner_smul_right, hww, b.orthonormal.2 hij]
    simp
  have hborth : ∀ i j, i ≠ j → inner ℂ (b i) (b j) = 0 := fun i j h => b.orthonormal.2 h
  have hbn : ∀ j, ‖b j‖ ≤ 1 := fun j => (b.orthonormal.1 j).le
  -- per-i bound
  let C : Fin k → Fin n → ℝ := fun i j =>
    (‖inner ℂ (b j) (v i)‖ ^ 2 + ‖inner ℂ (f j) (u i)‖ ^ 2) / 2
  have hstep : ∀ i, (RCLike.re : ℂ → ℝ) (inner ℂ (u i) (T (v i))) ≤ ∑ j, σ j * C i j := by
    intro i
    have hv' : T (v i) = ∑ j, (inner ℂ (b j) (v i) * (σ j : ℂ)) • f j := by
      conv_lhs => rw [← b.sum_repr' (v i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, mul_smul]
      show _ • w j = _
      rw [hwf]
    rw [hv', inner_sum, map_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [inner_smul_right]
    have hz := RCLike.re_le_norm (inner ℂ (b j) (v i) * ↑(σ j) * inner ℂ (u i) (f j))
    refine hz.trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_inner_symm (u i) (f j)]
    have hs : 0 ≤ σ j := Real.sqrt_nonneg _
    simp only [C]
    nlinarith [sq_nonneg (‖inner ℂ (b j) (v i)‖ - ‖inner ℂ (f j) (u i)‖)]
  have hsum1 : ∑ i, (RCLike.re : ℂ → ℝ) (inner ℂ (u i) (T (v i))) ≤ ∑ j, σ j * ∑ i, C i j := by
    refine (Finset.sum_le_sum fun i _ => hstep i).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have hC0 : ∀ j, 0 ≤ ∑ i, C i j := fun j => Finset.sum_nonneg fun i _ => by positivity
  have hC1 : ∀ j, ∑ i, C i j ≤ 1 := by
    intro j
    have h1 := x2606_19046_lemA_2_s1h1_s1h1_aux1 v hv hvn (b j)
    have h2 := x2606_19046_lemA_2_s1h1_s1h1_aux1 u hu hun (f j)
    have h3 : ‖b j‖ = 1 := b.orthonormal.1 j
    have h4 := hfn j
    have h5 : ‖f j‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (f j); nlinarith
    simp only [C]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp_rw [norm_inner_symm (b j), norm_inner_symm (f j)]
    rw [h3] at h1
    linarith
  have hCk : ∑ j, ∑ i, C i j ≤ k := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ j, C i j ≤ 1 := by
      intro i
      have h1 := x2606_19046_lemA_2_s1h1_s1h1_aux1 b hborth hbn (v i)
      have h2 := x2606_19046_lemA_2_s1h1_s1h1_aux1 f hforth hfn (u i)
      have h3 : ‖v i‖ ^ 2 ≤ 1 := by have := norm_nonneg (v i); nlinarith [hvn i]
      have h4 : ‖u i‖ ^ 2 ≤ 1 := by have := norm_nonneg (u i); nlinarith [hun i]
      simp only [C]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith
    calc ∑ i, ∑ j, C i j ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
      _ = k := by simp
  -- reindex
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hσe : ∀ t : Fin (Fintype.card (Fin n)), σ (e t) = x2606_19046_matSV M t.1 := by
    intro t
    simp only [σ, lam, x2606_19046_matSV, dif_pos t.2]
    congr 1
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hre : ∑ j, σ j * ∑ i, C i j
      = ∑ t : Fin (Fintype.card (Fin n)), x2606_19046_matSV M t.1 * ∑ i, C i (e t) := by
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun t _ => by rw [hσe]
  have hfin := x2606_19046_lemA_2_s1h1_s1h1_aux2 (x2606_19046_matSV M)
    (fun a b' h => x2606_19046_lemA_1_s1h2_aux3 M a b' h)
    (x2606_19046_lemA_1_s1h2_aux2 M) k (fun t => ∑ i, C i (e t))
    (fun t => hC0 _) (fun t => hC1 _) (by rw [e.sum_comp (fun j => ∑ i, C i j)]; exact hCk)
  rw [hre] at hsum1
  exact hsum1.trans hfin
end

-- forge:entry x2606_19046_lemA_2_s1h1 kind=proved origin=decomposition
section
/- x2606_19046_lemA_2 的证明骨架中第 1 个空洞 -/
theorem x2606_19046_lemA_2_s1h1 : ∀ (n1 n2 n3 : ℕ) (ℓ : ℝ) (r k m n k : ℕ) (A B : Matrix (Fin m) (Fin n) ℂ), ∑ j ∈ Finset.range k, x2606_19046_matSV (A + B) j ≤ ∑ j ∈ Finset.range k, x2606_19046_matSV A j + ∑ j ∈ Finset.range k, x2606_19046_matSV B j := by
  intro _ _ _ _ _ _ m n k A B
  have H : (∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) ℂ) (u : Fin k → EuclideanSpace ℂ (Fin m))
      (v : Fin k → EuclideanSpace ℂ (Fin n)),
      (∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0) → (∀ i, ‖u i‖ ≤ 1) →
      (∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) → (∀ i, ‖v i‖ ≤ 1) →
      ∑ i, RCLike.re (inner ℂ (u i) (Matrix.toEuclideanLin M (v i))) ≤
        ∑ j ∈ Finset.range k, x2606_19046_matSV M j) ∧
    (∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) ℂ), ∃ (u : Fin k → EuclideanSpace ℂ (Fin m))
      (v : Fin k → EuclideanSpace ℂ (Fin n)),
      (∀ i j, i ≠ j → inner ℂ (u i) (u j) = 0) ∧ (∀ i, ‖u i‖ ≤ 1) ∧
      (∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) ∧ (∀ i, ‖v i‖ ≤ 1) ∧
      ∑ j ∈ Finset.range k, x2606_19046_matSV M j =
        ∑ i, RCLike.re (inner ℂ (u i) (Matrix.toEuclideanLin M (v i)))) := by
    refine ⟨?_, ?_⟩ <;> (first | exact @Mathlib2.x2606_19046_lemA_2_s1h1_s1h1 _ _ _ _ _ _ m n k A B | exact Mathlib2.x2606_19046_lemA_2_s1h1_s1h1 | apply Mathlib2.x2606_19046_lemA_2_s1h1_s1h1 <;> assumption | simpa using Mathlib2.x2606_19046_lemA_2_s1h1_s1h1 | exact @Mathlib2.x2606_19046_lemA_2_s1h1_s1h2 _ _ _ _ _ _ m n k A B | exact Mathlib2.x2606_19046_lemA_2_s1h1_s1h2 | apply Mathlib2.x2606_19046_lemA_2_s1h1_s1h2 <;> assumption | simpa using Mathlib2.x2606_19046_lemA_2_s1h1_s1h2)
  obtain ⟨hup, hatt⟩ := H
  obtain ⟨u, v, hu1, hu2, hv1, hv2, heq⟩ := hatt m n k (A + B)
  rw [heq]
  have hsplit : ∀ i, RCLike.re (inner ℂ (u i) (Matrix.toEuclideanLin (A + B) (v i))) =
      RCLike.re (inner ℂ (u i) (Matrix.toEuclideanLin A (v i))) +
      RCLike.re (inner ℂ (u i) (Matrix.toEuclideanLin B (v i))) := by
    intro i
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  simp only [hsplit, Finset.sum_add_distrib]
  exact add_le_add (hup m n k A u v hu1 hu2 hv1 hv2) (hup m n k B u v hu1 hu2 hv1 hv2)
end

-- forge:entry x2606_19046_lemA_2 kind=proved origin=paper
section
/- Lemma A.2 -/
theorem x2606_19046_lemA_2 (n1 n2 n3 : ℕ) (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : Matrix.conjTranspose L * L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ) ∧ L * Matrix.conjTranspose L = (ℓ : ℂ) • (1 : Matrix (Fin n3) (Fin n3) ℂ)) (X : (Fin n1 → Fin n2 → Fin n3 → ℝ)) (hX : X ≠ 0) (r k : ℕ) (hr : x2606_19046_tubalRank L ℓ (x2606_19046_toC X) = r) (hk1 : 1 ≤ k) (hkr : k ≤ r) (hrn : r ≤ min n1 n2) : ∀ H : (Fin n1 → Fin n2 → Fin n3 → ℝ), x2606_19046_kyFan L ℓ k (x2606_19046_toC (X + H)) ≤ x2606_19046_kyFan L ℓ k (x2606_19046_toC X) + x2606_19046_kyFan L ℓ k (x2606_19046_toC H) := by
  have key : ∀ (m n k : ℕ) (A B : Matrix (Fin m) (Fin n) ℂ),
      ∑ j ∈ Finset.range k, x2606_19046_matSV (A + B) j ≤
        ∑ j ∈ Finset.range k, x2606_19046_matSV A j + ∑ j ∈ Finset.range k, x2606_19046_matSV B j := by
    clear hr hX hL hℓ hkr hk1 hrn X L
    (first | exact @Mathlib2.x2606_19046_lemA_2_s1h1 n1 n2 n3 ℓ r k | exact Mathlib2.x2606_19046_lemA_2_s1h1 | apply Mathlib2.x2606_19046_lemA_2_s1h1 <;> assumption | simpa using Mathlib2.x2606_19046_lemA_2_s1h1)
  intro H
  have hsl : ∀ i, x2606_19046_transSlice L (x2606_19046_toC (X + H)) i =
      x2606_19046_transSlice L (x2606_19046_toC X) i + x2606_19046_transSlice L (x2606_19046_toC H) i := by
    intro i
    ext a b
    simp [x2606_19046_transSlice, x2606_19046_toC, mul_add, Finset.sum_add_distrib]
  unfold x2606_19046_kyFan x2606_19046_tsv
  simp_rw [hsl]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => x2606_19046_matSV (x2606_19046_transSlice L (x2606_19046_toC X) i) j),
    Finset.sum_comm (f := fun j i => x2606_19046_matSV (x2606_19046_transSlice L (x2606_19046_toC H) i) j),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => key _ _ _ _ _
end

-- forge:entry x1909_06982_nuclearNorm kind=definition origin=definition
section
/-- Matrix nuclear norm `‖A‖_* = ∑ σ_i(A)`: the sum of the square roots of the eigenvalues of `Aᴴ A`
(i.e. the sum of the singular values of `A`). -/
noncomputable def x1909_06982_nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)
end

-- forge:entry x1909_06982_mode3Prod kind=definition origin=definition
section
/-- Mode-3 tensor-matrix product (Def. II.2, eq. (1)):
`(X ×₃ A)_{i,j,k} = ∑_n x_{i,j,n} a_{k,n}` for `X ∈ R^{n1×n2×n3}`, `A ∈ R^{m×n3}`. -/
def x1909_06982_mode3Prod {R : Type*} [CommSemiring R] {n1 n2 n3 m : ℕ}
    (X : Fin n1 → Fin n2 → Fin n3 → R) (A : Matrix (Fin m) (Fin n3) R) :
    Fin n1 → Fin n2 → Fin m → R :=
  fun i j k => ∑ n, X i j n * A k n
end

-- forge:entry x1909_06982_unfold3 kind=definition origin=definition
section
/-- Mode-3 unfolding (Def. II.1): `X_(3) ∈ R^{n3 × n1 n2}`, entry `(i,j,k)` goes to `(k,l)` with
`l = j * n1 + i` (0-indexed form of `l = (j-1) n1 + i`). -/
def x1909_06982_unfold3 {R : Type*} {n1 n2 n3 : ℕ} (X : Fin n1 → Fin n2 → Fin n3 → R) :
    Matrix (Fin n3) (Fin (n2 * n1)) R :=
  fun k l => X (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l).1 k
end

-- forge:entry x1909_06982_fold3 kind=definition origin=definition
section
/-- Mode-3 folding (Def. II.1): inverse of the mode-3 unfolding, `fold3 M (i,j,k) = M(k, j*n1+i)`. -/
def x1909_06982_fold3 {R : Type*} {n1 n2 n3 : ℕ} (M : Matrix (Fin n3) (Fin (n2 * n1)) R) :
    Fin n1 → Fin n2 → Fin n3 → R :=
  fun i j k => M k (finProdFinEquiv (j, i))
end

-- forge:entry x1909_06982_dftMatrix kind=definition origin=definition
section
/-- The `n × n` DFT matrix `F_n`, `(F_n)_{j,k} = exp(-2π i j k / n)` (0-indexed). -/
noncomputable def x1909_06982_dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => Complex.exp (-2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * ((k : ℕ) : ℂ) / (n : ℂ))
end

end Mathlib2
