/- Mathlib2 分片 62（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0052
import Mathlib2.Shard.S0053
import Mathlib2.Shard.S0059
import Mathlib2.Shard.S0061
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x2611_15210_thm1_2_s1h2 kind=proved origin=decomposition
section
/- x2611_15210_thm1_2 的证明骨架中第 2 个空洞 -/
theorem x2611_15210_thm1_2_s1h2 :
    ∀ (m : ℕ), 3 ≤ m → Odd m → x2611_15210_rho 3 ≤ x2611_15210_rho m := by
  intro m hm _
  exact x2611_15210_thm4_2_aux5 m hm
end

-- forge:entry x2611_16899_thm1_eq2_s1h1 kind=proved origin=decomposition
section
/- x2611_16899_thm1_eq2 的证明骨架中第 1 个空洞 -/
open scoped BigOperators

lemma x2611_16899_thm1_eq2_s1h1_aux1
    (n : ℕ) (b : Fin n → ℕ) (i j : Fin n)
    (hij : i < j) (hb : b i < b j) :
    (∑ k : Fin n, k.val * (b ∘ Equiv.swap i j) k) <
      ∑ k : Fin n, k.val * b k := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  let s := (Finset.univ.erase i).erase j
  have hsplit (f : Fin n → ℕ) :
      ∑ k, f k = (∑ k ∈ s, f k) + f j + f i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [hne.symm])]
  rw [hsplit, hsplit]
  have hs : (∑ k ∈ s, k.val * (b ∘ Equiv.swap i j) k) =
      ∑ k ∈ s, k.val * b k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := by simpa [s] using (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hs]
  simp only [Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hi : i.val < j.val := hij
  nlinarith

lemma x2611_16899_thm1_eq2_s1h1_aux2
    (n : ℕ) (Q : (Fin n → ℕ) → Prop)
    (hbase : ∀ b, Antitone b → Q b)
    (hstep : ∀ b i j, j.val = i.val + 1 → b i < b j →
      Q (b ∘ Equiv.swap i j) → Q b) : ∀ b, Q b := by
  classical
  intro b
  induction b using (measure (fun b : Fin n → ℕ => ∑ i, i.val * b i)).wf.induction with
  | h b ih =>
    by_cases hb : Antitone b
    · exact hbase b hb
    · obtain ⟨i, j, hij, hbij⟩ :
          ∃ i j : Fin n, j.val = i.val + 1 ∧ b i < b j := by
        cases n with
        | zero => exact False.elim (hb (by intro i; exact Fin.elim0 i))
        | succ n =>
          rw [Fin.antitone_iff_succ_le] at hb
          push Not at hb
          obtain ⟨i, hi⟩ := hb
          exact ⟨i.castSucc, i.succ, rfl, hi⟩
      apply hstep b i j hij hbij
      apply ih
      exact x2611_16899_thm1_eq2_s1h1_aux1 n b i j (by change i.val < j.val; omega) hbij

lemma x2611_16899_thm1_eq2_s1h1_aux3
    {σ R : Type*} [DecidableEq σ] [CommRing R] [IsDomain R]
    (τ : R) (i j : σ) (hij : i ≠ j) (f g : MvPolynomial σ R)
    (h : (MvPolynomial.X i - MvPolynomial.X j) * g =
      MvPolynomial.C (1 - τ) * MvPolynomial.X j *
        (f - MvPolynomial.rename (Equiv.swap i j) f) +
      MvPolynomial.C τ * (MvPolynomial.X i - MvPolynomial.X j) *
        MvPolynomial.rename (Equiv.swap i j) f) :
    g.totalDegree ≤ f.totalDegree := by
  classical
  have hne : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R) ≠ 0 := by
    simpa [sub_eq_zero, MvPolynomial.X_injective.eq_iff] using hij
  have hdle : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have hd : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).totalDegree = 1 := by
    apply le_antisymm hdle
    have hc : Finsupp.single i 1 ∈
        (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).support := by
      have hs : Finsupp.single j 1 ≠ (Finsupp.single i 1 : σ →₀ ℕ) := by
        intro he
        have he' := congrArg (fun a : σ →₀ ℕ => a i) he
        simp [hij] at he'
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, hs]
    simpa using MvPolynomial.le_totalDegree hc
  have hr : (MvPolynomial.rename (Equiv.swap i j) f).totalDegree ≤ f.totalDegree :=
    MvPolynomial.totalDegree_rename_le _ _
  have hsub : (f - MvPolynomial.rename (Equiv.swap i j) f).totalDegree ≤ f.totalDegree :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl hr)
  have hfirst : (MvPolynomial.C (1 - τ) * MvPolynomial.X j *
      (f - MvPolynomial.rename (Equiv.swap i j) f)).totalDegree ≤ 1 + f.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hcx := MvPolynomial.totalDegree_mul (MvPolynomial.C (1 - τ)) (MvPolynomial.X j)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] at hcx
    omega
  have hsecond : (MvPolynomial.C τ * (MvPolynomial.X i - MvPolynomial.X j) *
      MvPolynomial.rename (Equiv.swap i j) f).totalDegree ≤ 1 + f.totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hcx := MvPolynomial.totalDegree_mul (MvPolynomial.C τ)
      (MvPolynomial.X i - MvPolynomial.X j)
    simp only [MvPolynomial.totalDegree_C, zero_add, hd] at hcx
    omega
  have hall : ((MvPolynomial.X i - MvPolynomial.X j) * g).totalDegree ≤
      1 + f.totalDegree := by
    rw [h]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hfirst hsecond)
  by_cases hg : g = 0
  · simp [hg]
  rw [MvPolynomial.totalDegree_mul_of_isDomain hne hg, hd] at hall
  omega

lemma x2611_16899_thm1_eq2_s1h1_aux4
    (n : ℕ) (τ : RatFunc ℚ)
    (A : (Fin n → ℕ) → MvPolynomial (Fin n) (RatFunc ℚ))
    (hA : x2611_16899_atom_family n τ A) :
    ∀ b, (A b).totalDegree ≤ ∑ i, b i := by
  classical
  apply x2611_16899_thm1_eq2_s1h1_aux2 n
  · intro b hb
    rw [hA.1 b hb]
    simpa using MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) (RatFunc ℚ)) ^ b i)
  · intro b i j hij hb ih
    have hne : i ≠ j := by intro heq; subst j; omega
    have hsum : (∑ k, (b ∘ Equiv.swap i j) k) = ∑ k, b k := by
      exact Equiv.sum_comp (Equiv.swap i j) b
    rw [hsum] at ih
    exact (x2611_16899_thm1_eq2_s1h1_aux3 τ i j hne _ _
      (hA.2 b i j hij hb)).trans ih


lemma x2611_16899_thm1_eq2_s1h1_aux5
    (n : ℕ) (b : Fin (n + 1) → ℕ) (hb : Antitone b)
    (hs : ∑ i, b i = n + 1) (hne : b ≠ (fun _ => 1)) : 1 < b 0 := by
  by_contra h
  have hle : ∀ i, b i ≤ 1 := fun i => (hb (Fin.zero_le i)).trans (by omega)
  apply hne
  have he := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => hle i)).mp
    (show (∑ i, b i) = ∑ _ : Fin (n + 1), 1 by simpa using hs)
  funext i
  exact he i (Finset.mem_univ i)

lemma x2611_16899_thm1_eq2_s1h1_aux6
    {σ R : Type*} [Fintype σ] [CommSemiring R]
    (b : σ → ℕ) (m : σ →₀ ℕ) (P : MvPolynomial σ R)
    (h : ¬ Finsupp.equivFunOnFinite.symm b ≤ m) :
    MvPolynomial.coeff m ((∏ i, MvPolynomial.X i ^ b i) * P) = 0 := by
  classical
  rw [MvPolynomial.prod_X_pow]
  have he : Finsupp.indicator Finset.univ (fun i _ => b i) =
      Finsupp.equivFunOnFinite.symm b := by ext i; simp
  rw [he, MvPolynomial.coeff_monomial_mul', if_neg h]

theorem x2611_16899_thm1_eq2_s1h1 : ∀ (n : ℕ) (τ : RatFunc ℚ) (A : (Fin n → ℕ) → MvPolynomial (Fin n) (RatFunc ℚ)), x2611_16899_atom_family n τ A → ∀ (b : Fin n → ℕ), ∑ i : Fin n, b i = n → MvPolynomial.coeff ((Finsupp.equivFunOnFinite.symm : (Fin n → ℕ) → Fin n →₀ ℕ) fun (i : Fin n) => 1 + (n + 1) * (↑i : ℕ)) (A b * ∏ ij : Fin n × Fin n, if ij.1 < ij.2 then (MvPolynomial.X ij.2 - MvPolynomial.X ij.1) * ∑ k ∈ Finset.range (n + 1), (MvPolynomial.C : RatFunc ℚ → MvPolynomial (Fin n) (RatFunc ℚ)) (τ ^ k) * MvPolynomial.X ij.1 ^ k * MvPolynomial.X ij.2 ^ (n - k) else 1) = if b = fun (x : Fin n) => 1 then 1 else 0 := by
  classical
  have H :
      (∀ (n : ℕ) (τ : RatFunc ℚ),
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
          (fun i : Fin n => (n + 1) * i.val)) (∏ ij : Fin n × Fin n, if ij.1 < ij.2 then
          (MvPolynomial.X ij.2 - MvPolynomial.X ij.1) *
            ∑ k ∈ Finset.range (n + 1),
              MvPolynomial.C (τ ^ k) * MvPolynomial.X ij.1 ^ k *
                MvPolynomial.X ij.2 ^ (n - k)
        else 1) = 1) ∧
      (∀ (n : ℕ) (τ : RatFunc ℚ),
        ∀ (i j : Fin n) (f g : MvPolynomial (Fin n) (RatFunc ℚ)),
          j.val = i.val + 1 → f.totalDegree ≤ n →
          (MvPolynomial.X i - MvPolynomial.X j) * g =
            MvPolynomial.C (1 - τ) * MvPolynomial.X j *
              (f - MvPolynomial.rename (Equiv.swap i j) f) +
            MvPolynomial.C τ * (MvPolynomial.X i - MvPolynomial.X j) *
              MvPolynomial.rename (Equiv.swap i j) f →
          MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin n => 1 + (n + 1) * i.val)) (g * (∏ ij : Fin n × Fin n, if ij.1 < ij.2 then
          (MvPolynomial.X ij.2 - MvPolynomial.X ij.1) *
            ∑ k ∈ Finset.range (n + 1),
              MvPolynomial.C (τ ^ k) * MvPolynomial.X ij.1 ^ k *
                MvPolynomial.X ij.2 ^ (n - k)
        else 1)) = τ * MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin n => 1 + (n + 1) * i.val)) (f * (∏ ij : Fin n × Fin n, if ij.1 < ij.2 then
          (MvPolynomial.X ij.2 - MvPolynomial.X ij.1) *
            ∑ k ∈ Finset.range (n + 1),
              MvPolynomial.C (τ ^ k) * MvPolynomial.X ij.1 ^ k *
                MvPolynomial.X ij.2 ^ (n - k)
        else 1))) := by
    constructor
    · exact x2611_16899_thm1_eq2_s1h1_s1h1
    · intro n τ i j f g hij hf h
      exact x2611_16899_thm1_eq2_s1h1_s1h2 n τ i j f g hij hf h
  obtain ⟨hbase, hstep⟩ := H
  intro n τ A hA
  let W : MvPolynomial (Fin n) (RatFunc ℚ) := ∏ ij : Fin n × Fin n, if ij.1 < ij.2 then
          (MvPolynomial.X ij.2 - MvPolynomial.X ij.1) *
            ∑ k ∈ Finset.range (n + 1),
              MvPolynomial.C (τ ^ k) * MvPolynomial.X ij.1 ^ k *
                MvPolynomial.X ij.2 ^ (n - k)
        else 1
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n => 1 + (n + 1) * i.val)
  change ∀ b : Fin n → ℕ, (∑ i, b i) = n →
    MvPolynomial.coeff m (A b * W) = if b = (fun _ => 1) then 1 else 0
  apply x2611_16899_thm1_eq2_s1h1_aux2 n
  · intro b hb hs
    rw [hA.1 b hb]
    by_cases he : b = (fun _ => 1)
    · rw [if_pos he, he]
      let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
      let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i : Fin n => (n + 1) * i.val)
      have hm : m = a + d := by ext i; simp [m, d, a, Nat.add_comm]
      have hprod : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (RatFunc ℚ)) ^ (1 : ℕ)) =
          MvPolynomial.monomial a 1 := by
        have hexp : Finsupp.indicator Finset.univ (fun (_ : Fin n) _ => (1 : ℕ)) = a := by
          ext i
          simp [a]
        rw [MvPolynomial.prod_X_pow, hexp]
      rw [hm, hprod, MvPolynomial.coeff_monomial_mul, one_mul]
      exact hbase n τ
    · rw [if_neg he]
      apply x2611_16899_thm1_eq2_s1h1_aux6 b m W
      intro hle
      cases n with
      | zero =>
        apply he
        funext i
        exact Fin.elim0 i
      | succ n =>
        have hzero : b 0 ≤ 1 := by simpa [m] using hle 0
        have hgt := x2611_16899_thm1_eq2_s1h1_aux5 n b hb hs he
        omega
  · intro b i j hij hb ih hs
    have hsum : (∑ k, (b ∘ Equiv.swap i j) k) = n := by
      simpa only [Function.comp_apply, Equiv.sum_comp] using hs
    have hdegree : (A (b ∘ Equiv.swap i j)).totalDegree ≤ n := by
      exact (x2611_16899_thm1_eq2_s1h1_aux4 n τ A hA _).trans_eq hsum
    have hne : b ≠ (fun _ => 1) := by
      intro he
      have hi := congrFun he i
      have hj := congrFun he j
      omega
    have hneswap : (b ∘ Equiv.swap i j) ≠ (fun _ => 1) := by
      intro he
      have hi := congrFun he i
      have hj := congrFun he j
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hj
      omega
    rw [if_neg hne]
    calc
      MvPolynomial.coeff m (A b * W) =
          τ * MvPolynomial.coeff m (A (b ∘ Equiv.swap i j) * W) :=
        hstep n τ i j _ _ hij hdegree (hA.2 b i j hij hb)
      _ = 0 := by rw [ih hsum, if_neg hneswap, mul_zero]
end

-- forge:entry x2606_19046_matSV kind=definition origin=definition
section
noncomputable def x2606_19046_matSV {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (j : ℕ) : ℝ :=
  if h : j < Fintype.card (Fin n) then
    Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues₀ ⟨j, h⟩)
  else 0
end

-- forge:entry x2606_19046_transSlice kind=definition origin=definition
section
def x2606_19046_transSlice {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) (i : Fin n3) : Matrix (Fin n1) (Fin n2) ℂ :=
  Matrix.of fun a b => ∑ j, L i j * A a b j
end

-- forge:entry x2606_19046_tsv kind=definition origin=definition
section
noncomputable def x2606_19046_tsv {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) (j : ℕ) : ℝ :=
  (1 / ℓ) * ∑ i, x2606_19046_matSV (x2606_19046_transSlice L A i) j
end

-- forge:entry x2606_19046_toC kind=definition origin=definition
section
def x2606_19046_toC {n1 n2 n3 : ℕ} (A : Fin n1 → Fin n2 → Fin n3 → ℝ) :
    Fin n1 → Fin n2 → Fin n3 → ℂ :=
  fun a b c => (A a b c : ℂ)
end

-- forge:entry x2606_19046_tnn kind=definition origin=definition
section
noncomputable def x2606_19046_tnn {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  ∑ j ∈ Finset.range (min n1 n2), x2606_19046_tsv L ℓ A j
end

-- forge:entry x2606_19046_kyFanPK kind=definition origin=definition
section
noncomputable def x2606_19046_kyFanPK {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (p : ℝ) (k : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  (∑ j ∈ Finset.range k, x2606_19046_tsv L ℓ A j ^ p) ^ (1 / p)
end

-- forge:entry x2606_19046_kyFan kind=definition origin=definition
section
noncomputable def x2606_19046_kyFan {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (k : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  ∑ j ∈ Finset.range k, x2606_19046_tsv L ℓ A j
end

-- forge:entry x2606_19046_frob kind=definition origin=definition
section
noncomputable def x2606_19046_frob {n1 n2 n3 : ℕ} (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  Real.sqrt (∑ a, ∑ b, ∑ c, ‖A a b c‖ ^ 2)
end

-- forge:entry x2606_19046_tspec kind=definition origin=definition
section
noncomputable def x2606_19046_tspec {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  ⨆ i : Fin n3, x2606_19046_matSV (x2606_19046_transSlice L A i) 0
end

-- forge:entry x2606_19046_tnpk kind=definition origin=definition
section
noncomputable def x2606_19046_tnpk {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (p : ℝ) (k : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  x2606_19046_tnn L ℓ A / x2606_19046_kyFanPK L ℓ p k A
end

-- forge:entry x2606_19046_tnk kind=definition origin=definition
section
noncomputable def x2606_19046_tnk {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (k : ℕ) (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℝ :=
  x2606_19046_tnn L ℓ A / x2606_19046_kyFan L ℓ k A
end

-- forge:entry x2606_19046_tubalRank kind=definition origin=definition
section
noncomputable def x2606_19046_tubalRank {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : ℕ :=
  ((Finset.range (min n1 n2)).filter (fun j => x2606_19046_tsv L ℓ A j ≠ 0)).card
end

-- forge:entry x2606_19046_tprod kind=definition origin=definition
section
noncomputable def x2606_19046_tprod {n1 n n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (A : Fin n1 → Fin n → Fin n3 → ℂ) (B : Fin n → Fin n2 → Fin n3 → ℂ) :
    Fin n1 → Fin n2 → Fin n3 → ℂ :=
  fun a b c => ∑ i, L⁻¹ c i *
    (x2606_19046_transSlice L A i * x2606_19046_transSlice L B i) a b
end

-- forge:entry x2606_19046_isFDiag kind=definition origin=definition
section
def x2606_19046_isFDiag {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (S : Fin n1 → Fin n2 → Fin n3 → ℂ) : Prop :=
  ∀ (i : Fin n3) (a : Fin n1) (b : Fin n2), a.val ≠ b.val → x2606_19046_transSlice L S i a b = 0
end

-- forge:entry x2606_19046_nsp kind=definition origin=definition
section
def x2606_19046_nsp {n1 n2 n3 : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Matrix (Fin n3) (Fin n3) ℂ) (ℓ : ℝ)
    (F : (Fin n1 → Fin n2 → Fin n3 → ℝ) →ₗ[ℝ] V) (r : ℕ) (s : ℝ) : Prop :=
  ∀ W ∈ LinearMap.ker F, W ≠ 0 →
    ∑ j ∈ Finset.range r, x2606_19046_tsv L ℓ (x2606_19046_toC W) j ≤
      s * ∑ j ∈ Finset.Ico r (min n1 n2), x2606_19046_tsv L ℓ (x2606_19046_toC W) j
end

-- forge:entry x2606_19046_cbrt kind=definition origin=definition
section
noncomputable def x2606_19046_cbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))
end

-- forge:entry x2606_19046_ttranspose kind=definition origin=definition
section
noncomputable def x2606_19046_ttranspose {n1 n2 n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (A : Fin n1 → Fin n2 → Fin n3 → ℂ) : Fin n2 → Fin n1 → Fin n3 → ℂ :=
  fun a b c => ∑ i, L⁻¹ c i * Matrix.conjTranspose (x2606_19046_transSlice L A i) a b
end

-- forge:entry x2606_19046_isOrthTensor kind=definition origin=definition
section
def x2606_19046_isOrthTensor {n n3 : ℕ} (L : Matrix (Fin n3) (Fin n3) ℂ)
    (Q : Fin n → Fin n → Fin n3 → ℂ) : Prop :=
  ∀ i : Fin n3,
    Matrix.conjTranspose (x2606_19046_transSlice L Q i) * x2606_19046_transSlice L Q i = 1 ∧
    x2606_19046_transSlice L Q i * Matrix.conjTranspose (x2606_19046_transSlice L Q i) = 1
end

end Mathlib2
