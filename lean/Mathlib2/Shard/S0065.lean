/- Mathlib2 分片 65（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0063
import Mathlib2.Shard.S0064
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x1909_06982_thm2_1_tsvd_s1h2 kind=proved origin=decomposition
section
/- x1909_06982_thm2_1_tsvd 的证明骨架中第 2 个空洞 -/
theorem x1909_06982_thm2_1_tsvd_s1h2 : ∀ (n3 : ℕ) {a b : ℕ} (X : Fin b → Fin a → Fin n3 → ℝ) (k : Fin n3), ((Matrix.of : (Fin a → Fin b → ℂ) → Matrix (Fin a) (Fin b) ℂ) fun (i : Fin a) (j : Fin b) => x1909_06982_fourierTensor (x1909_06982_tconj X) i j k) = ((Matrix.of : (Fin b → Fin a → ℂ) → Matrix (Fin b) (Fin a) ℂ) fun (i : Fin b) (j : Fin a) => x1909_06982_fourierTensor X i j k).conjTranspose := by
  intro n3 a b X k
  ext i j
  have h := congrFun (congrFun (x1909_06982_blockdiag_conjTranspose a b n3 X) (i, k)) (j, k)
  rw [Matrix.conjTranspose_apply] at h
  erw [Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply] at h
  simp only [if_true] at h
  rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply]
  exact h
end

-- forge:entry x1909_06982_thm2_1_tsvd_s1h4 kind=proved origin=decomposition
section
/- x1909_06982_thm2_1_tsvd 的证明骨架中第 4 个空洞 -/
theorem x1909_06982_thm2_1_tsvd_s1h4 : ∀ (n3 : ℕ) {a b : ℕ} (X Y : Fin a → Fin b → Fin n3 → ℝ), (∀ (i : Fin a) (j : Fin b) (k : Fin n3), x1909_06982_fourierTensor X i j k = x1909_06982_fourierTensor Y i j k) → X = Y := by
  intro n3 a b X Y h
  exact x1909_06982_tprod_iff_blockdiag_mul_aux3 a b n3 X Y (funext fun i => funext fun j => funext fun k => h i j k)
end

-- forge:entry x1909_06982_svt_solves_V_subproblem_s1h1 kind=proved origin=decomposition
section
/- x1909_06982_svt_solves_V_subproblem 的证明骨架中第 1 个空洞 -/
theorem x1909_06982_svt_solves_V_subproblem_s1h1_aux1 {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (x : EuclideanSpace ℂ p) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A * B) x := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

theorem x1909_06982_svt_solves_V_subproblem_s1h1_aux2 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (hM : M.conjTranspose * M = 1) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin M x‖ = ‖x‖ := by
  have h : inner ℂ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M x) = inner ℂ x x := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      x1909_06982_svt_solves_V_subproblem_s1h1_aux1, hM]
    simp
  have h1 := @norm_sq_eq_re_inner ℂ _ _ _ _ (Matrix.toEuclideanLin M x)
  have h2 := @norm_sq_eq_re_inner ℂ _ _ _ _ x
  rw [h, ← h2] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

theorem x1909_06982_svt_solves_V_subproblem_s1h1_aux3 {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (hM : M.conjTranspose * M = 1) (x : EuclideanSpace ℂ m) :
    ‖Matrix.toEuclideanLin M.conjTranspose x‖ ≤ ‖x‖ := by
  set y := Matrix.toEuclideanLin M.conjTranspose x
  have h1 := @norm_sq_eq_re_inner ℂ _ _ _ _ y
  have h2 : inner ℂ y y = inner ℂ x (Matrix.toEuclideanLin M y) := by
    show inner ℂ (Matrix.toEuclideanLin M.conjTranspose x) y = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [h2] at h1
  have h3 : RCLike.re (inner ℂ x (Matrix.toEuclideanLin M y)) ≤ ‖x‖ * ‖Matrix.toEuclideanLin M y‖ :=
    re_inner_le_norm _ _
  rw [x1909_06982_svt_solves_V_subproblem_s1h1_aux2 M hM] at h3
  have hy := norm_nonneg y
  have hx := norm_nonneg x
  rcases hy.eq_or_lt with h | h
  · rw [← h]; exact hx
  · nlinarith

theorem x1909_06982_svt_solves_V_subproblem_s1h1_aux4 {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal d) x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp only [Matrix.toEuclideanLin, LinearEquiv.trans_apply]
  simp [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  have := hd i
  have h0 := norm_nonneg (d i)
  have : ‖d i‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖x i‖]

theorem x1909_06982_svt_solves_V_subproblem_s1h1_aux5 {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (j : n) :
    inner ℂ (EuclideanSpace.basisFun n ℂ j) (Matrix.toEuclideanLin M (EuclideanSpace.basisFun n ℂ j)) = M j j := by
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem x1909_06982_svt_solves_V_subproblem_s1h1 : ∀ (m n k : ℕ) (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (w : Fin k → ℝ), U.transpose * U = 1 → V.transpose * V = 1 → (∀ (i : Fin k), |w i| ≤ 1) → ∀ (Z : Matrix (Fin m) (Fin n) ℝ), ∑ i : Fin m, ∑ j : Fin n, (U * Matrix.diagonal w * V.transpose) i j * Z i j ≤ x1909_06982_nuclearNorm (Z.map fun (x : ℝ) => (↑x : ℂ)) := by
  intro m n k U V w hU hV hw Z
  set A : Matrix (Fin m) (Fin n) ℂ := Z.map fun (x : ℝ) => (↑x : ℂ) with hA
  set Uc : Matrix (Fin m) (Fin k) ℂ := U.map fun (x : ℝ) => (↑x : ℂ)
  set Vc : Matrix (Fin n) (Fin k) ℂ := V.map fun (x : ℝ) => (↑x : ℂ)
  set Yc : Matrix (Fin m) (Fin n) ℂ := Uc * Matrix.diagonal (fun i => (w i : ℂ)) * Vc.conjTranspose
  have hUc : Uc.conjTranspose * Uc = 1 := by
    ext i j
    have this : (∑ l, U l i * U l j) = if i = j then (1:ℝ) else 0 := by
      have := congrFun (congrFun hU i) j
      simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using this
    simp only [Uc, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
    calc _ = ((∑ l, U l i * U l j : ℝ) : ℂ) := by push_cast; rfl
      _ = _ := by rw [this]; split_ifs <;> simp
  have hVc : Vc.conjTranspose * Vc = 1 := by
    ext i j
    have this : (∑ l, V l i * V l j) = if i = j then (1:ℝ) else 0 := by
      have := congrFun (congrFun hV i) j
      simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using this
    simp only [Vc, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
    calc _ = ((∑ l, V l i * V l j : ℝ) : ℂ) := by push_cast; rfl
      _ = _ := by rw [this]; split_ifs <;> simp
  have hYent : ∀ i j, star (Yc i j) = (((U * Matrix.diagonal w * V.transpose) i j : ℝ) : ℂ) := by
    intro i j
    simp [Yc, Uc, Vc, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  have hYn : ∀ x, ‖Matrix.toEuclideanLin Yc x‖ ≤ ‖x‖ := by
    intro x
    simp only [Yc]
    rw [← x1909_06982_svt_solves_V_subproblem_s1h1_aux1, ← x1909_06982_svt_solves_V_subproblem_s1h1_aux1,
      x1909_06982_svt_solves_V_subproblem_s1h1_aux2 Uc hUc]
    refine (x1909_06982_svt_solves_V_subproblem_s1h1_aux4 _ ?_ _).trans
      (x1909_06982_svt_solves_V_subproblem_s1h1_aux3 Vc hVc x)
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hw i
  set hH := Matrix.isHermitian_conjTranspose_mul_self A
  set b := hH.eigenvectorBasis
  have hS : ∑ a, inner ℂ (Matrix.toEuclideanLin Yc (b a)) (Matrix.toEuclideanLin A (b a)) =
      ∑ i : Fin m, ∑ j : Fin n, star (Yc i j) * A i j := by
    have h1 : ∀ a, inner ℂ (Matrix.toEuclideanLin Yc (b a)) (Matrix.toEuclideanLin A (b a)) =
        inner ℂ (b a) (Matrix.toEuclideanLin (Yc.conjTranspose * A) (b a)) := by
      intro a
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        x1909_06982_svt_solves_V_subproblem_s1h1_aux1]
    simp_rw [h1]
    rw [← LinearMap.trace_eq_sum_inner, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℂ),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [x1909_06982_svt_solves_V_subproblem_s1h1_aux5]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hL : (∑ i : Fin m, ∑ j : Fin n, (U * Matrix.diagonal w * V.transpose) i j * Z i j) =
      RCLike.re (∑ a, inner ℂ (Matrix.toEuclideanLin Yc (b a)) (Matrix.toEuclideanLin A (b a))) := by
    rw [hS]
    simp only [hYent, A, Matrix.map_apply]
    simp
  rw [hL, map_sum]
  unfold x1909_06982_nuclearNorm
  refine Finset.sum_le_sum fun a _ => ?_
  refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [x2606_19046_lemA_2_s1h1_s1h2_aux3]
  have := hYn (b a)
  rw [b.orthonormal.1 a] at this
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) this
end

-- forge:entry x1909_06982_svt_solves_V_subproblem_s1h2 kind=proved origin=decomposition
section
/- x1909_06982_svt_solves_V_subproblem 的证明骨架中第 2 个空洞 -/
open scoped MatrixOrder ComplexOrder

theorem x1909_06982_svt_solves_V_subproblem_s1h2_aux1 {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (cfc f B).trace = ∑ i, ((f (hB.eigenvalues i) : ℝ) : ℂ) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  rw [show (star (hB.eigenvectorUnitary : Matrix n n ℂ)) * (hB.eigenvectorUnitary : Matrix n n ℂ) = 1 from
    Unitary.coe_star_mul_self _]
  simp [Matrix.trace_diagonal]

theorem x1909_06982_svt_solves_V_subproblem_s1h2_aux2 {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℂ) (hB : B.IsHermitian) (hC : C.PosSemidef) (hCC : C * C = B) :
    ∑ i, Real.sqrt (hB.eigenvalues i) = (C.trace).re := by
  have hB0 : 0 ≤ B := by
    rw [← hCC]; rw [Matrix.nonneg_iff_posSemidef]
    simpa [hC.1.eq] using (Matrix.PosSemidef.one (n := n) (R := ℂ)).mul_mul_conjTranspose_same C
  have h1 : CFC.sqrt B = C := (CFC.sqrt_eq_iff B C hB0 (Matrix.nonneg_iff_posSemidef.mpr hC)).mpr hCC
  have h2 : CFC.sqrt B = cfc Real.sqrt B := by
    rw [CFC.sqrt_eq_real_sqrt B hB0, cfcₙ_eq_cfc]
  rw [← h1, h2, x1909_06982_svt_solves_V_subproblem_s1h2_aux1 B hB]
  simp

theorem x1909_06982_svt_solves_V_subproblem_s1h2 : ∀ (m n k : ℕ) (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (d : Fin k → ℝ), U.transpose * U = 1 → V.transpose * V = 1 → (∀ (i : Fin k), 0 ≤ d i) → x1909_06982_nuclearNorm ((U * Matrix.diagonal d * V.transpose).map fun (x : ℝ) => (↑x : ℂ)) ≤ ∑ i : Fin k, d i := by
  intro m n k U V d hU hV hd
  set M := U * Matrix.diagonal d * V.transpose
  set Cr : Matrix (Fin n) (Fin n) ℝ := V * Matrix.diagonal d * V.transpose
  have hCr : Cr * Cr = M.transpose * M := by
    simp only [Cr, M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc V * Matrix.diagonal d * V.transpose * (V * Matrix.diagonal d * V.transpose)
        = V * Matrix.diagonal d * (V.transpose * V) * Matrix.diagonal d * V.transpose := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d * (U.transpose * U) * Matrix.diagonal d * V.transpose := by rw [hU, hV]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hmap : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (X * Y).map (Complex.ofRealHom) = X.map Complex.ofRealHom * Y.map Complex.ofRealHom :=
    fun X Y => Matrix.map_mul
  have hconj : (M.map fun x : ℝ => (x : ℂ)).conjTranspose = M.transpose.map fun x : ℝ => (x : ℂ) := by
    ext i j; simp [Matrix.conjTranspose_apply]
  set C : Matrix (Fin n) (Fin n) ℂ := Cr.map Complex.ofRealHom
  have hCC : C * C = (M.map fun x : ℝ => (x : ℂ)).conjTranspose * (M.map fun x : ℝ => (x : ℂ)) := by
    rw [hconj, ← hmap, hCr]
    ext i j; simp [Matrix.mul_apply]
  have hC : C.PosSemidef := by
    have hD : (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => by simpa using hd i)
    have := hD.mul_mul_conjTranspose_same (V.map fun x : ℝ => (x : ℂ))
    convert this using 1
    ext i j
    simp only [C, Cr, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.transpose_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_sum, Complex.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h : y = x <;> simp [Matrix.diagonal_apply, h]
  unfold x1909_06982_nuclearNorm
  rw [x1909_06982_svt_solves_V_subproblem_s1h2_aux2 _ C _ hC hCC]
  have htr : C.trace = ((Cr.trace : ℝ) : ℂ) := by
    simp [C, Matrix.trace]
  have htr2 : Cr.trace = ∑ i, d i := by
    simp only [Cr]
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.ofReal_re, htr2]
end

-- forge:entry x2603_04912_hasC4 kind=definition origin=definition
section
/- Classical C4-cycle (K_{2,2}) in an m x n bipartite graph -/
/- Classical C4-cycle (K_{2,2}) in an m x n bipartite graph -/
def x2603_04912_hasC4 {m n : ℕ} (E₁ : Finset (Fin m × Fin n)) : Prop :=
  ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
    i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    (i₁, j₁) ∈ E₁ ∧ (i₁, j₂) ∈ E₁ ∧ (i₂, j₁) ∈ E₁ ∧ (i₂, j₂) ∈ E₁
end

-- forge:entry x2603_04912_isAugGraph kind=definition origin=definition
section
/- Augmented bipartite graph G = (S, T, E1 u E2) with C4-free E1 and simplicity condition (S) (Sec. 2) -/
/- Augmented bipartite graph G = (S, T, E1 u E2) with C4-free E1 and simplicity condition (S) (Sec. 2) -/
def x2603_04912_isAugGraph {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  ¬ x2603_04912_hasC4 E₁ ∧
  (∀ e ∈ E₂, ¬ e.IsDiag) ∧
  (∀ e ∈ E₂, ∀ c ∈ e, c ∉ E₁) ∧
  (∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → ∀ c, c ∈ e₁ → c ∉ e₂)
end

-- forge:entry x2603_04912_hasGenC4 kind=definition origin=definition
section
/- Generalized C4-cycle in an augmented bipartite graph (Def. 2.1) -/
/- Generalized C4-cycle in an augmented bipartite graph (Def. 2.1) -/
def x2603_04912_hasGenC4 {m n : ℕ}
    (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))) : Prop :=
  let occupied : Fin m × Fin n → Prop := fun c => c ∈ E₁ ∨ ∃ e ∈ E₂, c ∈ e
  x2603_04912_hasC4 E₁ ∨
  (∃ (i k : Fin m) (j l : Fin n),
    i ≠ k ∧ j ≠ l ∧ s((i, j), (k, l)) ∈ E₂ ∧
    occupied (i, l) ∧ occupied (k, j)) ∨
  (∃ (i p k : Fin m) (j q l : Fin n),
    s((i, j), (p, q)) ∈ E₂ ∧
    k ≠ i ∧ k ≠ p ∧ l ≠ j ∧ l ≠ q ∧
    occupied (k, l) ∧ occupied (k, j) ∧ occupied (k, q) ∧
    occupied (i, l) ∧ occupied (p, l) ∧
    (i ≠ p ∧ j ≠ q →
      ([(k, l), (k, j), (k, q), (i, l), (p, l)] : List (Fin m × Fin n)).Nodup))
end

-- forge:entry x2603_04912_zL kind=definition origin=definition
section
/- Limited augmented Zarankiewicz number z_L(m, n) (Def. 2.1) -/
/- Limited augmented Zarankiewicz number z_L(m, n) (Def. 2.1) -/
noncomputable def x2603_04912_zL (m n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
    x2603_04912_isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 ∧
    ¬ x2603_04912_hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k }
end

-- forge:entry x2605_08603_tau kind=definition origin=definition
section
noncomputable def x2605_08603_tau (ℱ : Finset (Finset ℕ)) : ℕ :=
  sInf {m : ℕ | ∃ T : Finset ℕ, T.card = m ∧ ∀ F ∈ ℱ, (F ∩ T).Nonempty}
end

-- forge:entry x2605_08603_slice kind=definition origin=definition
section
def x2605_08603_slice (ℱ : Finset (Finset ℕ)) (S U : Finset ℕ) : Finset (Finset ℕ) :=
  (ℱ.filter (fun F => F ∩ U = S)).image (fun F => F \ U)
end

-- forge:entry x2410_20832_gammaGraph kind=definition origin=definition
section
def x2410_20832_gammaGraph (d : ℕ) : SimpleGraph (Fin (3 * d - 1)) where
  Adj i j := Nat.dist i.val j.val % 3 = 1
  symm := ⟨fun _ _ h => by rw [Nat.dist_comm]; exact h⟩
  loopless := ⟨fun _ h => by simp [Nat.dist_self] at h⟩
end

-- forge:entry x2410_20832_W kind=definition origin=definition
section
def x2410_20832_W (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if (j.val + m - i.val) % m = 0 ∨ (j.val + m - i.val) % m = 1 ∨
       (j.val + m - i.val) % m = m - 1 then 1 else 0
end

-- forge:entry x2107_11599_accf1 kind=definition origin=definition
section
/- 1-D aperiodic cross-correlation function (ACCF) -/
/- 1-D aperiodic cross-correlation function (ACCF) -/
noncomputable def x2107_11599_accf1 (L : ℕ) (A B : Fin L → ℂ) (u : ℤ) : ℂ :=
  if 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i : Fin L, if h : i.1 + u.toNat < L then A ⟨i.1 + u.toNat, h⟩ * starRingEnd ℂ (B i) else 0
  else if -(L : ℤ) < u ∧ u < 0 then
    ∑ i : Fin L, if h : i.1 + (-u).toNat < L then A i * starRingEnd ℂ (B ⟨i.1 + (-u).toNat, h⟩) else 0
  else 0
end

-- forge:entry x2210_12249_cDDT kind=definition origin=definition
section
def x2210_12249_cDDT {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => f (x + a) - c * f x = b)).card
end

-- forge:entry x2107_11599_accf2 kind=definition origin=definition
section
/- 2-D aperiodic cross-correlation function (ACCF) -/
/- 2-D aperiodic cross-correlation function (ACCF) -/
noncomputable def x2107_11599_accf2 (L₁ L₂ : ℕ) (C D : Fin L₁ → Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i : Fin L₁, ∑ g : Fin L₂,
      if hi : i.1 + u₁.toNat < L₁ then
        if hg : g.1 + u₂.toNat < L₂ then
          C ⟨i.1 + u₁.toNat, hi⟩ ⟨g.1 + u₂.toNat, hg⟩ * starRingEnd ℂ (D i g)
        else 0
      else 0
  else if 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i : Fin L₁, ∑ g : Fin L₂,
      if hi : i.1 + u₁.toNat < L₁ then
        if hg : g.1 + (-u₂).toNat < L₂ then
          C ⟨i.1 + u₁.toNat, hi⟩ g * starRingEnd ℂ (D i ⟨g.1 + (-u₂).toNat, hg⟩)
        else 0
      else 0
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
    ∑ i : Fin L₁, ∑ g : Fin L₂,
      if hi : i.1 + (-u₁).toNat < L₁ then
        if hg : g.1 + u₂.toNat < L₂ then
          C i ⟨g.1 + u₂.toNat, hg⟩ * starRingEnd ℂ (D ⟨i.1 + (-u₁).toNat, hi⟩ g)
        else 0
      else 0
  else if -(L₁ : ℤ) < u₁ ∧ u₁ < 0 ∧ -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
    ∑ i : Fin L₁, ∑ g : Fin L₂,
      if hi : i.1 + (-u₁).toNat < L₁ then
        if hg : g.1 + (-u₂).toNat < L₂ then
          C i g * starRingEnd ℂ (D ⟨i.1 + (-u₁).toNat, hi⟩ ⟨g.1 + (-u₂).toNat, hg⟩)
        else 0
      else 0
  else 0
end

-- forge:entry x2210_12249_ecTrace kind=definition origin=definition
section
def x2210_12249_ecTrace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : F) : ℤ :=
  (1 : ℤ) + ((Finset.univ.filter (fun xy : F × F =>
    xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))).card : ℤ) - ((Fintype.card F : ℤ) + 1)
end

-- forge:entry x2107_11599_bit kind=definition origin=definition
section
/- l-th binary digit (MSB-first) of natural number i in m bits -/
/- l-th binary digit (MSB-first) of natural number i in m bits -/
def x2107_11599_bit (m i : ℕ) (l : Fin m) : ℕ :=
  (i / 2 ^ (m - 1 - l.1)) % 2
end

-- forge:entry x2210_12249_cDiffUniformity kind=definition origin=definition
section
def x2210_12249_cDiffUniformity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) : ℕ :=
  (Finset.univ.filter (fun p : F × F => c ≠ 1 ∨ p.1 ≠ 0)).sup
    (fun p => x2210_12249_cDDT f c p.1 p.2)
end

-- forge:entry x2107_01717_bWeight kind=definition origin=definition
section
def x2107_01717_bWeight {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (b : ℕ)
    (x : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    ∃ j : Fin b, x ⟨(i.val + j.val) % n, Nat.mod_lt _ i.pos⟩ ≠ 0)).card
end

-- forge:entry x2107_11599_xiPow kind=definition origin=definition
section
/- q-th primitive root of unity raised to a in Z_q -/
/- q-th primitive root of unity raised to a in Z_q -/
noncomputable def x2107_11599_xiPow (q : ℕ) (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ))
end

end Mathlib2
