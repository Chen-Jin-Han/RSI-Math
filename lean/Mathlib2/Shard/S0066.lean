/- Mathlib2 分片 66（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0065
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x2210_12249_omega kind=definition origin=definition
section
def x2210_12249_omega {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => x2210_12249_cDDT f c 1 b = i)).card
end

-- forge:entry x2111_11901_dualCode kind=definition origin=definition
section
/- Euclidean dual code C^perp -/
/- Euclidean dual code C^perp -/
def x2111_11901_dualCode {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  { carrier := { c' : Fin n → F | ∀ c ∈ C, ∑ i : Fin n, c' i * c i = 0 }
    add_mem' := fun {x y} hx hy c hc => by
      simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hx c hc, hy c hc, add_zero]
    zero_mem' := fun c _ => by simp
    smul_mem' := fun a {x} hx c hc => by
      simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [hx c hc, mul_zero] }
end

-- forge:entry x2107_01717_isMDSCode kind=definition origin=definition
section
def x2107_01717_isMDSCode {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  0 < k ∧ k ≤ n ∧ Module.finrank F C = k ∧
  sInf { w : ℕ | ∃ c : Fin n → F, c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = w } = d ∧
  d = n - k + 1
end

-- forge:entry x2107_11599_isZCP kind=definition origin=definition
section
/- (L, Z)-Z-complementary pair (ZCP) -/
/- (L, Z)-Z-complementary pair (ZCP) -/
noncomputable def x2107_11599_isZCP (L Z : ℕ) (A B : Fin L → ℂ) : Prop :=
  Z ≤ L ∧
  x2107_11599_accf1 L A A 0 + x2107_11599_accf1 L B B 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 →
    x2107_11599_accf1 L A A u + x2107_11599_accf1 L B B u = 0
end

-- forge:entry x2107_11599_isZCAP kind=definition origin=definition
section
/- ((L1, L2), (Z1, Z2))-Z-complementary array pair (ZCAP) -/
/- ((L1, L2), (Z1, Z2))-Z-complementary array pair (ZCAP) -/
noncomputable def x2107_11599_isZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (C D : Fin L₁ → Fin L₂ → ℂ) : Prop :=
  Z₁ ≤ L₁ ∧ Z₂ ≤ L₂ ∧
  x2107_11599_accf2 L₁ L₂ C C 0 0 + x2107_11599_accf2 L₁ L₂ D D 0 0 = 2 * (L₁ : ℂ) * (L₂ : ℂ) ∧
  ∀ u₁ u₂ : ℤ, -(Z₁ : ℤ) < u₁ → u₁ < (Z₁ : ℤ) → -(Z₂ : ℤ) < u₂ → u₂ < (Z₂ : ℤ) →
    (u₁, u₂) ≠ (0, 0) →
    x2107_11599_accf2 L₁ L₂ C C u₁ u₂ + x2107_11599_accf2 L₁ L₂ D D u₁ u₂ = 0
end

-- forge:entry x2111_11901_tgrsCode kind=definition origin=definition
section
/- Twisted generalized Reed-Solomon code C_{k,n}(alpha, v, t, h, eta) -/
/- Twisted generalized Reed-Solomon code C_{k,n}(alpha, v, t, h, eta) -/
def x2111_11901_tgrsCode {F : Type} [Field F] {n : ℕ}
    (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F) : Submodule F (Fin n → F) :=
  LinearMap.range
    ({ toFun := fun a : Fin k → F => fun j : Fin n =>
         v j * (∑ i : Fin k, a i * α j ^ (i : ℕ) +
           (if hk : h < k then η * a ⟨h, hk⟩ * α j ^ (k - 1 + t) else 0))
       map_add' := fun a b => by
         funext j
         split_ifs with hk
         · simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
           ring
         · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero]
           ring
       map_smul' := fun c a => by
         funext j
         split_ifs with hk
         · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
           have hsum : ∑ i : Fin k, (c * a i) * α j ^ (i : ℕ) =
               c * ∑ i : Fin k, a i * α j ^ (i : ℕ) := by
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ => by ring
           rw [hsum]
           ring
         · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, add_zero]
           have hsum : ∑ i : Fin k, (c * a i) * α j ^ (i : ℕ) =
               c * ∑ i : Fin k, a i * α j ^ (i : ℕ) := by
             rw [Finset.mul_sum]
             refine Finset.sum_congr rfl fun i _ => by ring
           rw [hsum]
           ring } : (Fin k → F) →ₗ[F] (Fin n → F))
end

-- forge:entry x2107_01717_bWeightCount kind=definition origin=definition
section
noncomputable def x2107_01717_bWeightCount {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) (b w : ℕ) : ℕ :=
  (@Finset.filter (Fin n → F) (fun c => c ∈ C ∧ x2107_01717_bWeight b c = w)
    (Classical.decPred _) Finset.univ).card
end

-- forge:entry x2111_11901_u kind=definition origin=definition
section
/- Lagrange weights u_i = prod_{j != i} (alpha_i - alpha_j)^{-1} -/
/- Lagrange weights u_i = prod_{j != i} (alpha_i - alpha_j)^{-1} -/
noncomputable def x2111_11901_u {F : Type} [Field F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹
end

-- forge:entry x2111_11901_L kind=definition origin=definition
section
/- Power sums L_m = sum_l u_l alpha_l^{n-1+m} -/
/- Power sums L_m = sum_l u_l alpha_l^{n-1+m} -/
noncomputable def x2111_11901_L {F : Type} [Field F] {n : ℕ}
    (α : Fin n → F) (m : ℕ) : F :=
  ∑ l : Fin n, x2111_11901_u α l * α l ^ (n - 1 + m)
end

-- forge:entry x2107_01717_A kind=definition origin=definition
section
def x2107_01717_A (q m d : ℕ) : ℤ :=
  if m < d then 0
  else ∑ j ∈ Finset.range (m - d + 1),
    (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) * ((q : ℤ) ^ (m + 1 - d - j) - 1)
end

-- forge:entry x2111_11901_sigma kind=definition origin=definition
section
/- Elementary symmetric coefficients sigma_i of prod(x - alpha_j) -/
/- Elementary symmetric coefficients sigma_i of prod(x - alpha_j) -/
def x2111_11901_sigma {F : Type} [Field F] {n : ℕ}
    (α : Fin n → F) (i : ℕ) : F :=
  (-1 : F) ^ (n - i) *
    ∑ I ∈ Finset.powersetCard (n - i) (Finset.univ : Finset (Fin n)), ∏ l ∈ I, α l
end

-- forge:entry x2107_01717_p1_M1 kind=definition origin=definition
section
noncomputable def x2107_01717_p1_M1 (w b t d : ℕ) : ℝ :=
  min (((w : ℝ) - t - 1) / b) (((w : ℝ) - t - d) / ((b : ℝ) - 1))
end

-- forge:entry x2107_01717_p1_M2 kind=definition origin=definition
section
noncomputable def x2107_01717_p1_M2 (w b d : ℕ) : ℝ :=
  min (((w : ℝ) - b) / b) (((w : ℝ) - d) / ((b : ℝ) - 1) - 1)
end

-- forge:entry x2111_11901_p1_parityCheckMatrix kind=definition origin=definition
section
/- Explicit (n-k) x n parity-check matrix H_{n-k}(v) of the TGRS code C_{k,n}(alpha, v, t, h, eta) in Theorem 3.1 -/
/- Explicit (n-k) x n parity-check matrix H_{n-k}(v) of the TGRS code C_{k,n}(alpha, v, t, h, eta) in Theorem 3.1 -/
/- Parity-check matrix H_{n-k}(v) of the TGRS code C_{k,n}(alpha, v, t, h, eta) (Theorem 3.1) -/
noncomputable def x2111_11901_p1_parityCheckMatrix {F : Type} [Field F] {n : ℕ}
    (k : ℕ) (α v : Fin n → F) (t h : ℕ) (η : F) : Matrix (Fin (n - k)) (Fin n) F :=
  Matrix.of fun i j =>
    let r := n - (k + t)
    let Ltilde : F :=
      (∑ m ∈ Finset.Icc 1 (k - h - 1),
        x2111_11901_L α m * x2111_11901_L α (k + t - h - 1 - m)) -
      η⁻¹ * (1 + η * x2111_11901_L α (k + t - h - 1))
    (x2111_11901_u α j / v j) *
      if i.val < r then α j ^ i.val
      else if i.val = r then
        α j ^ (n - (h + 1)) -
          (∑ m ∈ Finset.Icc 1 (k - h - 1),
            x2111_11901_L α m * α j ^ (n - (h + 1) - m)) +
          Ltilde * α j ^ r
      else
        α j ^ (n - (k + t - (i.val - r))) -
          x2111_11901_L α (i.val - r) * α j ^ r
end

-- forge:entry x2108_09428_p0_griesmer kind=definition origin=definition
section
/- Griesmer bound function g(k, d) = sum_{i=0}^{k-1} ceil(d / q^i) over F_q. -/
/- Griesmer bound function g(k, d) = sum_{i=0}^{k-1} ceil(d / q^i) over F_q. -/
noncomputable def x2108_09428_p0_griesmer (q k d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, Nat.ceil ((d : ℚ) / (q : ℚ) ^ i)
end

-- forge:entry x2108_09428_p0_minDist kind=definition origin=definition
section
/- Minimum Hamming distance of a linear code C <= F^iota. -/
/- Minimum Hamming distance of a linear code C <= F^iota. -/
noncomputable def x2108_09428_p0_minDist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (C : Submodule F (ι → F)) : ℕ :=
  sInf { w : ℕ | ∃ c : ι → F, c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = w }
end

-- forge:entry x2108_09428_p0_isDistOptimal kind=definition origin=definition
section
/- Distance-optimality of a linear code C <= F^iota. -/
/- Distance-optimality of a linear code C <= F^iota. -/
def x2108_09428_p0_isDistOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ¬ ∃ C' : Submodule F (ι → F),
    Module.finrank F C' = Module.finrank F C ∧
    x2108_09428_p0_minDist C + 1 ≤ x2108_09428_p0_minDist C'
end

-- forge:entry x2108_09428_p0_isAlmostDistOptimal kind=definition origin=definition
section
/- Almost distance-optimality of a linear code C <= F^iota. -/
/- Almost distance-optimality of a linear code C <= F^iota. -/
def x2108_09428_p0_isAlmostDistOptimal {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (C : Submodule F (ι → F)) : Prop :=
  ∃ C' : Submodule F (ι → F),
    Module.finrank F C' = Module.finrank F C ∧
    x2108_09428_p0_minDist C' = x2108_09428_p0_minDist C + 1 ∧
    x2108_09428_p0_isDistOptimal C'
end

-- forge:entry x2210_12249_thm2_3_i kind=disproved origin=paper
section
/- Theorem 2.3 (i) -/
/- Theorem 2.3 (i) -/
-- counterexample: p = 13, n = 1, F = ULift (ZMod 13), c = 2
theorem x2210_12249_thm2_3_i_disproof :
    ¬ (∀ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n)
      (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = p ^ n)
      (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
      (heta : quadraticChar F (-1) = 1) (hc2 : quadraticChar F (1 - c ^ 2) = 1),
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) + 5) / 8 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - (x2210_12249_ecTrace c : ℚ) - 5) / 4 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) + 5) / 8 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 →
        x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) ∧
      x2210_12249_cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2) := by
  have h13_prime : Nat.Prime 13 := by decide
  have h2_ne_0 : (2 : ZMod 13) ≠ 0 := by decide
  have h2_ne_1 : (2 : ZMod 13) ≠ 1 := by decide
  have h2_ne_m1 : (2 : ZMod 13) ≠ -1 := by decide
  have hm1_ne_0 : (-1 : ZMod 13) ≠ 0 := by decide
  have hm1_sq : (-1 : ZMod 13) = 5 * 5 := by decide
  have hc2_ne_0 : (1 - 2 ^ 2 : ZMod 13) ≠ 0 := by decide
  have hc2_sq : (1 - 2 ^ 2 : ZMod 13) = 6 * 6 := by decide
  have h_omega_zmod :
      (Finset.univ.filter (fun b : ZMod 13 =>
        (Finset.univ.filter (fun x : ZMod 13 => (x + 1) ^ 7 - 2 * x ^ 7 = b)).card = 0)).card = 2 := by
    decide
  have h_ec_zmod :
      (Finset.univ.filter (fun xy : ZMod 13 × ZMod 13 =>
        xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - 2 ^ 2))).card = 15 := by
    decide
  intro h
  haveI : Fact (Nat.Prime 13) := ⟨h13_prime⟩
  have h13 := h 13 1 h13_prime (by decide) (by decide)
    (ULift (ZMod 13))
    (by simp [Fintype.card_ulift, ZMod.card])
    (2 : ULift (ZMod 13))
    (fun h0 => h2_ne_0 (by simpa using congrArg ULift.down h0))
    (fun h1 => h2_ne_1 (by simpa using congrArg ULift.down h1))
    (fun hm1 => h2_ne_m1 (by simpa using congrArg ULift.down hm1))
    ((quadraticChar_one_iff_isSquare
      (fun hz => hm1_ne_0 (by simpa using congrArg ULift.down hz))).mpr
      ⟨5, ULift.ext _ _ (by simpa using hm1_sq)⟩)
    ((quadraticChar_one_iff_isSquare
      (fun hz => hc2_ne_0 (by simpa using congrArg ULift.down hz))).mpr
      ⟨6, ULift.ext _ _ (by simpa using hc2_sq)⟩)
  have h0 := h13.1
  have hcd : ∀ b : ULift (ZMod 13),
      x2210_12249_cDDT (fun x : ULift (ZMod 13) => x ^ 7) 2 1 b =
      (Finset.univ.filter (fun x : ZMod 13 => (x + 1) ^ 7 - 2 * x ^ 7 = b.down)).card := by
    intro b
    unfold x2210_12249_cDDT
    refine Finset.card_bij (fun x _ => x.down) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa using congrArg ULift.down hx
    · intro x₁ _ x₂ _ heq
      exact ULift.ext _ _ heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨ULift.up x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ULift.ext _ _ (by simpa using hx)
  have h_omega :
      x2210_12249_omega (fun x : ULift (ZMod 13) => x ^ ((13 ^ 1 + 1) / 2)) 2 0 = 2 := by
    have hpow : (13 ^ 1 + 1) / 2 = 7 := by norm_num
    rw [hpow, ← h_omega_zmod]
    unfold x2210_12249_omega
    refine Finset.card_bij (fun b _ => b.down) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← hcd b]
      exact hb
    · intro b₁ _ b₂ _ heq
      exact ULift.ext _ _ heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨ULift.up b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcd (ULift.up b)]
      exact hb
  have h_trace : x2210_12249_ecTrace (2 : ULift (ZMod 13)) = 2 := by
    unfold x2210_12249_ecTrace
    have hcard_eq : Fintype.card (ULift (ZMod 13)) = 13 := by
      simp [Fintype.card_ulift, ZMod.card]
    have hpts :
        (Finset.univ.filter (fun xy : ULift (ZMod 13) × ULift (ZMod 13) =>
          xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (2 : ULift (ZMod 13)) ^ 2))).card = 15 := by
      rw [← h_ec_zmod]
      refine Finset.card_bij (fun p _ => (p.1.down, p.2.down)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa using congrArg ULift.down hp
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (ULift.ext _ _ (congrArg Prod.fst heq))
          (ULift.ext _ _ (congrArg Prod.snd heq))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(ULift.up p.1, ULift.up p.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ULift.ext _ _ (by simpa using hp)
    rw [hpts, hcard_eq]
    norm_num
  rw [h_omega, h_trace] at h0
  norm_num at h0
end

-- forge:entry x2410_20832_lem5_7 kind=disproved origin=paper
section
/- Lemma 5.7 -/
/- Lemma 5.7 -/
-- counterexample: d = 1
theorem x2410_20832_lem5_7_disproof :
    ¬ (∀ (d : ℕ) (hd : 1 ≤ d) [DecidableRel (x2410_20832_gammaGraph d).Adj],
      (SimpleGraph.adjMatrix ℝ (x2410_20832_gammaGraph d))⁻¹ =
        x2410_20832_W (3 * d - 1) - (1 / (d : ℝ)) • Matrix.of (fun (_ _ : Fin (3 * d - 1)) => (1 : ℝ))) := by
  intro h
  haveI : DecidableRel (x2410_20832_gammaGraph 1).Adj :=
    fun i j => inferInstanceAs (Decidable (Nat.dist i.val j.val % 3 = 1))
  have h1 := h 1 (le_refl 1)
  set A := SimpleGraph.adjMatrix ℝ (x2410_20832_gammaGraph 1)
  have hAA : A * A = 1 := by
    refine Matrix.ext (fun (i j : Fin 2) => ?_)
    rw [Matrix.mul_apply]
    change (∑ k : Fin 2, A i k * A k j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Fin.sum_univ_two, SimpleGraph.adjMatrix,
        x2410_20832_gammaGraph, Nat.dist, Matrix.one_apply]
  have hinv : A⁻¹ = A := Matrix.inv_eq_left_inv hAA
  have hL : A ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
    simp [A, SimpleGraph.adjMatrix, x2410_20832_gammaGraph, Nat.dist]
  have hR : (x2410_20832_W (3 * 1 - 1) -
      (1 / ((1 : ℕ) : ℝ)) • Matrix.of (fun (_ _ : Fin (3 * 1 - 1)) => (1 : ℝ)))
      ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    simp [x2410_20832_W]
  have h01 := congr_fun (congr_fun (hinv.symm.trans h1) ⟨0, by decide⟩) ⟨1, by decide⟩
  rw [hL, hR] at h01
  exact one_ne_zero h01
end

end Mathlib2
