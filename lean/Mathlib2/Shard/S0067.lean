/- Mathlib2 分片 67（forge 自动维护，追加式）。 -/
import Mathlib
import Mathlib2.Shard.S0065
import Mathlib2.Shard.S0066
set_option maxHeartbeats 400000
namespace Mathlib2

-- forge:entry x2111_11901_thm4_1 kind=disproved origin=paper
section
/- Theorem 4.1 -/
/- Theorem 4.1 -/
-- counterexample: F = ZMod 23, n = 8, k = 4, t = 3, h = 3, α = ![2, 4, 6, 10, 12, 16, 17, 22], v = ![2, 8, 5, 8, 8, 5, 11, 1], η = 4
theorem x2111_11901_thm4_1_disproof : ¬ (∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (hn : n = 2 * k) (hk : 4 ≤ k) (ht : 1 ≤ t) (hkt : k - 1 + t ≤ n) (hh : h < k) (α v : Fin n → F) (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) (η : F) (hη : η ≠ 0), ((h + t = k ∧ (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / x2111_11901_u α i = lam) ∧ ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → x2111_11901_sigma α (n - m) = 0) ∧ (2 : F) - η * x2111_11901_sigma α (n - (2 * t - 1)) = 0)) → x2111_11901_tgrsCode k α v t h η = x2111_11901_dualCode (x2111_11901_tgrsCode k α v t h η)) ∧ (t ≤ h → x2111_11901_tgrsCode k α v t h η = x2111_11901_dualCode (x2111_11901_tgrsCode k α v t h η) → h + t = k ∧ (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, v i ^ 2 / x2111_11901_u α i = lam) ∧ ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → x2111_11901_sigma α (n - m) = 0) ∧ (2 : F) - η * x2111_11901_sigma α (n - (2 * t - 1)) = 0))) := by
  intro H
  let α : Fin 8 → ZMod 23 := ![2, 4, 6, 10, 12, 16, 17, 22]
  let v : Fin 8 → ZMod 23 := ![2, 8, 5, 8, 8, 5, 11, 1]
  let η : ZMod 23 := 4
  let G : Fin 4 → Fin 8 → ZMod 23 :=
    ![![2, 8, 5, 8, 8, 5, 11, 1],
      ![4, 9, 7, 11, 4, 11, 3, 22],
      ![8, 13, 19, 18, 2, 15, 5, 1],
      ![22, 1, 9, 4, 13, 21, 15, 3]]
  let L : Fin 4 → Fin 8 → ZMod 23 :=
    ![![16, 12, 21, 17, 0, 0, 0, 0],
      ![4, 1, 7, 8, 0, 0, 0, 0],
      ![2, 20, 1, 22, 0, 0, 0, 0],
      ![17, 4, 9, 12, 0, 0, 0, 0]]
  let K : Fin 8 → Fin 4 → ZMod 23 :=
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![12, 14, 6, 14],
      ![15, 6, 22, 5],
      ![17, 19, 19, 2],
      ![11, 17, 1, 2]]
  have hα : Function.Injective α := by
    change ∀ i j : Fin 8, (![2, 4, 6, 10, 12, 16, 17, 22] : Fin 8 → ZMod 23) i =
      (![2, 4, 6, 10, 12, 16, 17, 22] : Fin 8 → ZMod 23) j → i = j
    decide
  have hv : ∀ i : Fin 8, v i ≠ 0 := by dsimp only [v]; decide
  have hη : η ≠ 0 := by dsimp only [η]; decide
  have hGGT : ∀ r s : Fin 4, ∑ j : Fin 8, G r j * G s j = 0 := by dsimp only [G]; decide
  have hID : ∀ j i : Fin 8,
      (if j = i then (1 : ZMod 23) else 0) =
        (∑ r : Fin 4, G r j * L r i) + (∑ r : Fin 4, K j r * G r i) := by
    dsimp only [G, L, K]; decide
  have hG0 : ∀ j : Fin 8, v j * α j ^ 0 = G 0 j := by dsimp only [α, v, G]; decide
  have hG1 : ∀ j : Fin 8, v j * α j ^ 1 = G 1 j := by dsimp only [α, v, G]; decide
  have hG2 : ∀ j : Fin 8, v j * α j ^ 2 = G 2 j := by dsimp only [α, v, G]; decide
  have hG3 : ∀ j : Fin 8, v j * (α j ^ 3 + η * α j ^ 6) = G 3 j := by
    dsimp only [α, v, η, G]; decide
  haveI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hT : ∀ (a : Fin 4 → ZMod 23) (j : Fin 8),
      v j * (∑ i : Fin 4, a i * α j ^ (i : ℕ) +
        (if hk : 3 < 4 then η * a ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0)) =
      ∑ r : Fin 4, a r * G r j := by
    intro a j
    simp only [show (3 : ℕ) < 4 by omega, dite_true, Fin.sum_univ_four]
    rw [← hG0 j, ← hG1 j, ← hG2 j, ← hG3 j]
    change v j * (a 0 * α j ^ 0 + a 1 * α j ^ 1 + a 2 * α j ^ 2 + a 3 * α j ^ 3 +
      η * a 3 * α j ^ 6) =
      a 0 * (v j * α j ^ 0) + a 1 * (v j * α j ^ 1) + a 2 * (v j * α j ^ 2) +
      a 3 * (v j * (α j ^ 3 + η * α j ^ 6))
    ring
  have hmem_G : ∀ r : Fin 4, G r ∈ x2111_11901_tgrsCode 4 α v 3 3 η := by
    intro r
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    funext j
    change v j * (∑ i : Fin 4, (if i = r then (1 : ZMod 23) else 0) * α j ^ (i : ℕ) +
      (if hk : 3 < 4 then η * (if (⟨3, hk⟩ : Fin 4) = r then (1 : ZMod 23) else 0) *
        α j ^ (4 - 1 + 3) else 0)) = G r j
    rw [hT]
    simp
  have hSD : x2111_11901_tgrsCode 4 α v 3 3 η =
      x2111_11901_dualCode (x2111_11901_tgrsCode 4 α v 3 3 η) := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩ c' ⟨b, rfl⟩
      have h1 : ∀ j : Fin 8,
          (v j * (∑ i : Fin 4, a i * α j ^ (i : ℕ) +
            (if hk : 3 < 4 then η * a ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) *
          (v j * (∑ i : Fin 4, b i * α j ^ (i : ℕ) +
            (if hk : 3 < 4 then η * b ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) =
          (∑ r : Fin 4, a r * G r j) * (∑ s : Fin 4, b s * G s j) := by
        intro j; rw [hT a j, hT b j]
      change ∑ j : Fin 8,
        (v j * (∑ i : Fin 4, a i * α j ^ (i : ℕ) +
          (if hk : 3 < 4 then η * a ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) *
        (v j * (∑ i : Fin 4, b i * α j ^ (i : ℕ) +
          (if hk : 3 < 4 then η * b ⟨3, hk⟩ * α j ^ (4 - 1 + 3) else 0))) = 0
      simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hfac : ∑ j : Fin 8, a r * G r j * (b s * G s j) =
          a r * b s * ∑ j : Fin 8, G r j * G s j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hGGT r s, mul_zero]
    · intro hc
      refine ⟨fun r => ∑ i : Fin 8, L r i * c i, ?_⟩
      funext j
      change v j * (∑ i : Fin 4, (∑ l : Fin 8, L i l * c l) * α j ^ (i : ℕ) +
        (if hk : 3 < 4 then η * (∑ l : Fin 8, L ⟨3, hk⟩ l * c l) *
          α j ^ (4 - 1 + 3) else 0)) = c j
      rw [hT]
      have h_orth : ∀ r : Fin 4, ∑ i : Fin 8, G r i * c i = 0 := by
        intro r
        have := hc (G r) (hmem_G r)
        simpa [mul_comm] using this
      have h_second : ∑ i : Fin 8, ∑ r : Fin 4, K j r * G r i * c i = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ => ?_
        have : ∑ i : Fin 8, K j r * G r i * c i = K j r * ∑ i : Fin 8, G r i * c i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, h_orth r, mul_zero]
      calc ∑ r : Fin 4, (∑ i : Fin 8, L r i * c i) * G r j
          = ∑ i : Fin 8, ∑ r : Fin 4, G r j * L r i * c i := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ i : Fin 8, ∑ r : Fin 4, G r j * L r i * c i) +
            (∑ i : Fin 8, ∑ r : Fin 4, K j r * G r i * c i) := by
            rw [h_second, add_zero]
        _ = ∑ i : Fin 8, ((∑ r : Fin 4, G r j * L r i) + (∑ r : Fin 4, K j r * G r i)) * c i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [add_mul, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i : Fin 8, (if j = i then (1 : ZMod 23) else 0) * c i := by
            refine Finset.sum_congr rfl fun i _ => by rw [← hID j i]
        _ = c j := by simp
  have hspec := (H (ZMod 23) 8 4 3 3 rfl (by omega) (by omega) (by omega) (by omega)
    α v hα hv η hη).2 (by omega) hSD
  exact absurd hspec.1 (by omega)
end

-- forge:entry x2111_11901_thm3_1 kind=disproved origin=paper
section
/- Theorem 3.1 -/
/- Theorem 3.1 -/
-- counterexample: F = ZMod 5, n = 4, k = 3, t = 1, h = 0, α = fun i => (i.val : ZMod 5), v = fun _ => 1, η = 1, c = fun j => (j.val : ZMod 5) ^ 2
theorem x2111_11901_thm3_1_disproof :
    ¬ (∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ) (ht : 0 < t) (hk0 : 0 < k) (hh : h < k)
      (hkt : k + t ≤ n) (α v : Fin n → F) (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0)
      (η : F) (hη : η ≠ 0),
      ∀ c : Fin n → F,
        c ∈ x2111_11901_tgrsCode k α v t h η ↔
          Matrix.mulVec (x2111_11901_p1_parityCheckMatrix k α v t h η) c = 0) := by
  intro H
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let α : Fin 4 → ZMod 5 := fun i => (i.val : ZMod 5)
  let v : Fin 4 → ZMod 5 := fun _ => 1
  let c : Fin 4 → ZMod 5 := fun j => α j ^ 2
  have hα : Function.Injective α := by
    intro i j hij
    have hmod : i.val % 5 = j.val % 5 := (ZMod.natCast_eq_natCast_iff' i.val j.val 5).mp hij
    have hi : i.val < 5 := Nat.lt_trans i.isLt (by omega)
    have hj : j.val < 5 := Nat.lt_trans j.isLt (by omega)
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact Fin.ext hmod
  have hv : ∀ i : Fin 4, v i ≠ 0 := fun _ => one_ne_zero
  have hspec := H (ZMod 5) 4 3 1 0 (by omega) (by omega) (by omega) (by omega)
    α v hα hv 1 one_ne_zero c
  have hc : c ∈ x2111_11901_tgrsCode 3 α v 1 0 1 := by
    refine ⟨fun i => if i = 2 then 1 else 0, ?_⟩
    funext j
    simp [c, v, Fin.sum_univ_three, Fin.ext_iff]
  have hzero : Matrix.mulVec (x2111_11901_p1_parityCheckMatrix 3 α v 1 0 1) c = 0 :=
    hspec.mp hc
  have h0 : Matrix.mulVec (x2111_11901_p1_parityCheckMatrix 3 α v 1 0 1) c 0 = 0 :=
    congr_fun hzero 0
  have hinv1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
  have hinv2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right rfl
  have hinv3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right rfl
  have hinv4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right rfl
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by ext x; fin_cases x <;> simp
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by ext x; fin_cases x <;> simp
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by ext x; fin_cases x <;> simp
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by ext x; fin_cases x <;> simp
  have hu0 : x2111_11901_u α 0 = 4 := by
    rw [x2111_11901_u, he0,
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (0 - 1 : ZMod 5)⁻¹ * ((0 - 2 : ZMod 5)⁻¹ * (0 - 3 : ZMod 5)⁻¹) = 4
    rw [show (0 - 1 : ZMod 5) = 4 from rfl, show (0 - 2 : ZMod 5) = 3 from rfl,
        show (0 - 3 : ZMod 5) = 2 from rfl, hinv4, hinv3, hinv2]
    rfl
  have hu1 : x2111_11901_u α 1 = 3 := by
    rw [x2111_11901_u, he1,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (1 - 0 : ZMod 5)⁻¹ * ((1 - 2 : ZMod 5)⁻¹ * (1 - 3 : ZMod 5)⁻¹) = 3
    rw [show (1 - 0 : ZMod 5) = 1 from rfl, show (1 - 2 : ZMod 5) = 4 from rfl,
        show (1 - 3 : ZMod 5) = 3 from rfl, hinv1, hinv4, hinv3]
    rfl
  have hu2 : x2111_11901_u α 2 = 2 := by
    rw [x2111_11901_u, he2,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (2 - 0 : ZMod 5)⁻¹ * ((2 - 1 : ZMod 5)⁻¹ * (2 - 3 : ZMod 5)⁻¹) = 2
    rw [show (2 - 0 : ZMod 5) = 2 from rfl, show (2 - 1 : ZMod 5) = 1 from rfl,
        show (2 - 3 : ZMod 5) = 4 from rfl, hinv2, hinv1, hinv4]
    rfl
  have hu3 : x2111_11901_u α 3 = 1 := by
    rw [x2111_11901_u, he3,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
      Finset.prod_singleton]
    change (3 - 0 : ZMod 5)⁻¹ * ((3 - 1 : ZMod 5)⁻¹ * (3 - 2 : ZMod 5)⁻¹) = 1
    rw [show (3 - 0 : ZMod 5) = 3 from rfl, show (3 - 1 : ZMod 5) = 2 from rfl,
        show (3 - 2 : ZMod 5) = 1 from rfl, hinv3, hinv2, hinv1]
    rfl
  have hL1 : x2111_11901_L α 1 = 1 := by
    rw [x2111_11901_L, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    change (4 : ZMod 5) * 0 ^ 4 + 3 * 1 ^ 4 + 2 * 2 ^ 4 + 1 * 3 ^ 4 = 1
    reduce_mod_char
  have hL2 : x2111_11901_L α 2 = 0 := by
    rw [x2111_11901_L, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    change (4 : ZMod 5) * 0 ^ 5 + 3 * 1 ^ 5 + 2 * 2 ^ 5 + 1 * 3 ^ 5 = 0
    reduce_mod_char
  have hL3 : x2111_11901_L α 3 = 0 := by
    rw [x2111_11901_L, Fin.sum_univ_four, hu0, hu1, hu2, hu3]
    change (4 : ZMod 5) * 0 ^ 6 + 3 * 1 ^ 6 + 2 * 2 ^ 6 + 1 * 3 ^ 6 = 0
    reduce_mod_char
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hH : ∀ j : Fin 4,
      x2111_11901_p1_parityCheckMatrix 3 α v 1 0 1 0 j =
        x2111_11901_u α j * (α j ^ 3 - α j ^ 2 + 4) := by
    intro j
    dsimp only [x2111_11901_p1_parityCheckMatrix, Matrix.of_apply, v]
    rw [if_neg (by decide : ¬ ((0 : Fin (4 - 3)).val < 4 - (3 + 1))),
        if_pos (by decide : (0 : Fin (4 - 3)).val = 4 - (3 + 1)),
        div_one, inv_one]
    change x2111_11901_u α j *
      (α j ^ 3 - ∑ m ∈ Finset.Icc 1 2, x2111_11901_L α m * α j ^ (3 - m) +
        ((∑ m ∈ Finset.Icc 1 2, x2111_11901_L α m * x2111_11901_L α (3 - m)) -
          1 * (1 + 1 * x2111_11901_L α 3)) * α j ^ 0) = _
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.reduceSub, hL1, hL2, hL3, pow_zero, mul_one, one_mul, zero_mul, mul_zero,
      add_zero, zero_add]
    rw [show (0 - 1 : ZMod 5) = 4 from rfl]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
  simp only [hH, hu0, hu1, hu2, hu3] at h0
  have hval :
      (4 : ZMod 5) * (0 ^ 3 - 0 ^ 2 + 4) * 0 ^ 2 +
      3 * (1 ^ 3 - 1 ^ 2 + 4) * 1 ^ 2 +
      2 * (2 ^ 3 - 2 ^ 2 + 4) * 2 ^ 2 +
      1 * (3 ^ 3 - 3 ^ 2 + 4) * 3 ^ 2 = 4 := by reduce_mod_char
  change (4 : ZMod 5) * (0 ^ 3 - 0 ^ 2 + 4) * 0 ^ 2 +
      3 * (1 ^ 3 - 1 ^ 2 + 4) * 1 ^ 2 +
      2 * (2 ^ 3 - 2 ^ 2 + 4) * 2 ^ 2 +
      1 * (3 ^ 3 - 3 ^ 2 + 4) * 3 ^ 2 = 0 at h0
  rw [hval] at h0
  have h40 : (4 : ℕ) = 0 := congr_arg ZMod.val h0
  omega

end

-- forge:entry x2603_04912_thm3_1 kind=proved origin=paper
section
/- Theorem 3.1 -/
/- Theorem 3.1 -/
open Finset

lemma x2603_04912_thm3_1_aux1 {m n : ℕ} (x : ℕ) :
    SimpleGraph.zarankiewicz m n 2 2 ≤ x ↔
      ∀ E₁ : Finset (Fin m × Fin n), ¬ x2603_04912_hasC4 E₁ → E₁.card ≤ x := by
  classical
  rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
    (Fintype.card_fin 2) (Fintype.card_fin 2) x]
  constructor
  · intro h E₁ hnotC4
    let G : SimpleGraph (Fin m ⊕ Fin n) :=
      { Adj := fun u v => match u, v with
          | Sum.inl i, Sum.inr j => (i, j) ∈ E₁
          | Sum.inr j, Sum.inl i => (i, j) ∈ E₁
          | _, _ => False
        symm := ⟨fun u v huv => by
          cases u <;> cases v <;> exact huv⟩
        loopless := ⟨fun u hu => by
          cases u <;> exact hu⟩ }
    have hle : G ≤ completeBipartiteGraph (Fin m) (Fin n) := by
      intro u v huv
      cases u <;> cases v
      · exact False.elim huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim huv
    have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G := by
      rintro ⟨f⟩
      have h00 : G.Adj (f (Sum.inl 0)) (f (Sum.inr 0)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h01 : G.Adj (f (Sum.inl 0)) (f (Sum.inr 1)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h10 : G.Adj (f (Sum.inl 1)) (f (Sum.inr 0)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      have h11 : G.Adj (f (Sum.inl 1)) (f (Sum.inr 1)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      cases hf00 : f (Sum.inl 0) with
      | inl i₁ =>
        cases hfr0 : f (Sum.inr 0) with
        | inl _ => rw [hf00, hfr0] at h00; exact False.elim h00
        | inr j₁ =>
          cases hfr1 : f (Sum.inr 1) with
          | inl _ => rw [hf00, hfr1] at h01; exact False.elim h01
          | inr j₂ =>
            cases hfl1 : f (Sum.inl 1) with
            | inr _ => rw [hfl1, hfr0] at h10; exact False.elim h10
            | inl i₂ =>
              rw [hf00, hfr0] at h00
              rw [hf00, hfr1] at h01
              rw [hfl1, hfr0] at h10
              rw [hfl1, hfr1] at h11
              have hi : i₁ ≠ i₂ := by
                intro heq
                have := f.injective' (hf00.trans ((congrArg Sum.inl heq).trans hfl1.symm))
                exact absurd this (by decide)
              have hj : j₁ ≠ j₂ := by
                intro heq
                have := f.injective' (hfr0.trans ((congrArg Sum.inr heq).trans hfr1.symm))
                exact absurd this (by decide)
              exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h00, h01, h10, h11⟩
      | inr j₁ =>
        cases hfr0 : f (Sum.inr 0) with
        | inr _ => rw [hf00, hfr0] at h00; exact False.elim h00
        | inl i₁ =>
          cases hfr1 : f (Sum.inr 1) with
          | inr _ => rw [hf00, hfr1] at h01; exact False.elim h01
          | inl i₂ =>
            cases hfl1 : f (Sum.inl 1) with
            | inl _ => rw [hfl1, hfr0] at h10; exact False.elim h10
            | inr j₂ =>
              rw [hf00, hfr0] at h00
              rw [hf00, hfr1] at h01
              rw [hfl1, hfr0] at h10
              rw [hfl1, hfr1] at h11
              have hi : i₁ ≠ i₂ := by
                intro heq
                have := f.injective' (hfr0.trans ((congrArg Sum.inl heq).trans hfr1.symm))
                exact absurd this (by decide)
              have hj : j₁ ≠ j₂ := by
                intro heq
                have := f.injective' (hf00.trans ((congrArg Sum.inr heq).trans hfl1.symm))
                exact absurd this (by decide)
              exact hnotC4 ⟨i₁, i₂, j₁, j₂, hi, hj, h00, h10, h01, h11⟩
    have hcard : E₁.card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hp
      · intro p₁ _ p₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          cases u with
          | inl i =>
            cases v with
            | inl _ => exact False.elim he
            | inr j => exact ⟨(i, j), he, rfl⟩
          | inr j =>
            cases v with
            | inl i => exact ⟨(i, j), he, Sym2.eq_swap⟩
            | inr _ => exact False.elim he
    rw [hcard]
    exact h hle hfree
  · intro h G _ hle hfree
    let E₁ : Finset (Fin m × Fin n) :=
      Finset.univ.filter (fun p => G.Adj (Sum.inl p.1) (Sum.inr p.2))
    have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
      rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h12 h21 h22
      let ffun : Fin 2 ⊕ Fin 2 → Fin m ⊕ Fin n :=
        Sum.map (fun a : Fin 2 => if a = 0 then i₁ else i₂)
                (fun b : Fin 2 => if b = 0 then j₁ else j₂)
      have hinj : Function.Injective ffun := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            simp only [ffun, Sum.map_inl, Sum.inl.injEq] at huv
            fin_cases a <;> fin_cases b <;> simp_all
          | inr b => simp [ffun] at huv
        | inr a =>
          cases v with
          | inl b => simp [ffun] at huv
          | inr b =>
            simp only [ffun, Sum.map_inr, Sum.inr.injEq] at huv
            fin_cases a <;> fin_cases b <;> simp_all
      have hrel : ∀ {u v}, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v →
          G.Adj (ffun u) (ffun v) := by
        intro u v huv
        cases u with
        | inl a =>
          cases v with
          | inl b => simp [completeBipartiteGraph] at huv
          | inr b =>
            simp only [ffun, Sum.map_inl, Sum.map_inr]
            fin_cases a <;> fin_cases b <;> simp_all
        | inr a =>
          cases v with
          | inl b =>
            simp only [ffun, Sum.map_inl, Sum.map_inr]
            fin_cases a <;> fin_cases b <;> exact G.symm.symm _ _ (by simp_all)
          | inr b => simp [completeBipartiteGraph] at huv
      exact hfree ⟨⟨⟨ffun, hrel⟩, hinj⟩⟩
    have hcard : G.edgeFinset.card = E₁.card := by
      symm
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hp
      · intro p₁ _ p₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · exact absurd h1 (by simp)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have hbip := hle he
          cases u with
          | inl i =>
            cases v with
            | inl _ => simp [completeBipartiteGraph] at hbip
            | inr j =>
              refine ⟨(i, j), ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          | inr j =>
            cases v with
            | inl i =>
              refine ⟨(i, j), ?_, Sym2.eq_swap⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.symm.symm _ _ he⟩
            | inr _ => simp [completeBipartiteGraph] at hbip
    rw [hcard]
    exact h E₁ hnotC4

lemma x2603_04912_thm3_1_aux2 {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (h : ¬ x2603_04912_hasC4 E₁) :
    ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card.choose 2 ≤ n.choose 2 := by
  let row : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => (i, j) ∈ E₁)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun i => (row i).powersetCard 2) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    rcases Finset.card_eq_two.mp hs₁.2 with ⟨j₁, j₂, hjne, rfl⟩
    have h11 : (i₁, j₁) ∈ E₁ := (Finset.mem_filter.mp (hs₁.1 (by simp))).2
    have h12 : (i₁, j₂) ∈ E₁ := (Finset.mem_filter.mp (hs₁.1 (by simp))).2
    have h21 : (i₂, j₁) ∈ E₁ := (Finset.mem_filter.mp (hs₂.1 (by simp))).2
    have h22 : (i₂, j₂) ∈ E₁ := (Finset.mem_filter.mp (hs₂.1 (by simp))).2
    exact h ⟨i₁, i₂, j₁, j₂, hne, hjne, h11, h12, h21, h22⟩
  calc ∑ i : Fin m, (row i).card.choose 2
      = ∑ i : Fin m, ((row i).powersetCard 2).card := by
          simp_rw [Finset.card_powersetCard]
    _ = (Finset.univ.biUnion (fun i : Fin m => (row i).powersetCard 2)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
          apply Finset.card_le_card
          intro s hs
          rw [Finset.mem_biUnion] at hs
          rcases hs with ⟨i, _, hi⟩
          rw [Finset.mem_powersetCard] at hi ⊢
          exact ⟨Finset.subset_univ _, hi.2⟩
    _ = n.choose 2 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma x2603_04912_thm3_1_aux3 {m n : ℕ} (E₁ : Finset (Fin m × Fin n))
    (h : ¬ x2603_04912_hasC4 E₁) :
    E₁.card = ∑ i : Fin m, (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card ∧
    E₁.card ≤ n.choose 2 + m ∧
    (E₁.card = n.choose 2 + m →
      ∀ i : Fin m,
        (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card = 1 ∨
        (Finset.univ.filter fun j : Fin n => (i, j) ∈ E₁).card = 2) := by
  let row : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j : Fin n => (i, j) ∈ E₁)
  have hcard : E₁.card = ∑ i : Fin m, (row i).card := by
    have h1 : E₁ = Finset.univ.biUnion (fun i : Fin m => (row i).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp [row]
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, rfl⟩
      rcases hp₂ with ⟨j₂, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hterm : ∀ d : ℕ, d ≤ d.choose 2 + 1 := by
    intro d
    rcases d with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have hch : (k + 3).choose 2 = (k + 3) * (k + 2) / 2 := by
        rw [Nat.choose_two_right]
        rfl
      have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
      change k + 3 ≤ (k + 3).choose 2 + 1
      omega
  have hterm_eq : ∀ d : ℕ, d = d.choose 2 + 1 → d = 1 ∨ d = 2 := by
    intro d hd
    rcases d with _ | _ | _ | k
    · simp at hd
    · left; rfl
    · right; rfl
    · have hch : (k + 3).choose 2 = (k + 3) * (k + 2) / 2 := by
        rw [Nat.choose_two_right]
        rfl
      have hmul : 2 * (k + 3) ≤ (k + 3) * (k + 2) := by nlinarith
      change k + 3 = (k + 3).choose 2 + 1 at hd
      omega
  have hchoose : ∑ i : Fin m, (row i).card.choose 2 ≤ n.choose 2 :=
    x2603_04912_thm3_1_aux2 E₁ h
  have hsum_le : ∑ i : Fin m, (row i).card ≤ ∑ i : Fin m, ((row i).card.choose 2 + 1) :=
    Finset.sum_le_sum (fun i _ => hterm (row i).card)
  have hsum_rhs : ∑ i : Fin m, ((row i).card.choose 2 + 1) =
      (∑ i : Fin m, (row i).card.choose 2) + m := by
    rw [Finset.sum_add_distrib]
    simp
  refine ⟨hcard, by omega, ?_⟩
  intro heq i
  have hsum_eq : ∑ j : Fin m, (row j).card = ∑ j : Fin m, ((row j).card.choose 2 + 1) := by omega
  have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hterm (row j).card)).mp hsum_eq
  exact hterm_eq (row i).card (hall i (Finset.mem_univ i))

lemma x2603_04912_thm3_1_aux4 :
    (∀ m : ℕ, 1 ≤ m → SimpleGraph.zarankiewicz m 2 2 2 = m + 1) ∧
    SimpleGraph.zarankiewicz 3 3 2 2 = 6 ∧
    SimpleGraph.zarankiewicz 4 3 2 2 = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    apply le_antisymm
    · rw [x2603_04912_thm3_1_aux1]
      intro E₁ h
      have := (x2603_04912_thm3_1_aux3 E₁ h).2.1
      norm_num at this
      omega
    · let z0 : Fin m := ⟨0, by omega⟩
      let E₁ : Finset (Fin m × Fin 2) :=
        insert (z0, 1) (Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))))
      have hnotmem : (z0, (1 : Fin 2)) ∉ Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))) := by
        simp
      have hcard : E₁.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact (Prod.mk.inj hab).1
      have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
        rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
        fin_cases j₁ <;> fin_cases j₂
        · exact hj rfl
        · simp [E₁] at h12 h22
          exact hi (h12.trans h22.symm)
        · simp [E₁] at h11 h21
          exact hi (h11.trans h21.symm)
        · exact hj rfl
      rw [← hcard]
      exact (x2603_04912_thm3_1_aux1 _).mp le_rfl E₁ hnotC4
  · apply le_antisymm
    · rw [x2603_04912_thm3_1_aux1]
      intro E₁ h
      have := (x2603_04912_thm3_1_aux3 E₁ h).2.1
      norm_num at this
      exact this
    · let E₁ : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hcard : E₁.card = 6 := by dsimp only [E₁]; decide
      have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
        dsimp only [E₁, x2603_04912_hasC4]
        decide
      rw [← hcard]
      exact (x2603_04912_thm3_1_aux1 _).mp le_rfl E₁ hnotC4
  · apply le_antisymm
    · rw [x2603_04912_thm3_1_aux1]
      intro E₁ h
      have := (x2603_04912_thm3_1_aux3 E₁ h).2.1
      norm_num at this
      exact this
    · let E₁ : Finset (Fin 4 × Fin 3) :=
        {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 2)}
      have hcard : E₁.card = 7 := by dsimp only [E₁]; decide
      have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
        dsimp only [E₁, x2603_04912_hasC4]
        decide
      rw [← hcard]
      exact (x2603_04912_thm3_1_aux1 _).mp le_rfl E₁ hnotC4

lemma x2603_04912_thm3_1_aux5 (m n : ℕ) :
    BddAbove { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin n)) (E₂ : Finset (Sym2 (Fin m × Fin n))),
      x2603_04912_isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m n 2 2 ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
  refine ⟨Fintype.card (Fin m × Fin n) + Fintype.card (Sym2 (Fin m × Fin n)), ?_⟩
  rintro k ⟨E₁, E₂, _, _, _, rfl⟩
  exact Nat.add_le_add (Finset.card_le_univ E₁) (Finset.card_le_univ E₂)

lemma x2603_04912_thm3_1_aux6 (m : ℕ) (hm : 2 ≤ m) :
    x2603_04912_zL m 2 = m + 1 := by
  unfold x2603_04912_zL
  have hzar : SimpleGraph.zarankiewicz m 2 2 2 = m + 1 :=
    x2603_04912_thm3_1_aux4.1 m (by omega)
  have hmem : m + 1 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin m × Fin 2)) (E₂ : Finset (Sym2 (Fin m × Fin 2))),
      x2603_04912_isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz m 2 2 2 ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    let z0 : Fin m := ⟨0, by omega⟩
    let E₁ : Finset (Fin m × Fin 2) :=
      insert (z0, 1) (Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))))
    have hnotmem : (z0, (1 : Fin 2)) ∉ Finset.univ.image (fun i : Fin m => (i, (0 : Fin 2))) := by
      simp
    have hcard : E₁.card = m + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact (Prod.mk.inj hab).1
    have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
      rintro ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22⟩
      fin_cases j₁ <;> fin_cases j₂
      · exact hj rfl
      · simp [E₁] at h12 h22
        exact hi (h12.trans h22.symm)
      · simp [E₁] at h11 h21
        exact hi (h11.trans h21.symm)
      · exact hj rfl
    refine ⟨E₁, ∅, ?_, by omega, ?_, by simp [hcard]⟩
    · refine ⟨hnotC4, by simp, by simp, by simp⟩
    · rintro (hc4 | ⟨i, k, j, l, _, _, h2, _⟩ | ⟨i, p, k, j, q, l, h2, _⟩)
      · exact hnotC4 hc4
      · simp at h2
      · simp at h2
  apply le_antisymm
  · refine csSup_le ⟨m + 1, hmem⟩ ?_
    rintro k ⟨E₁, E₂, haug, hE1, hnoGen, rfl⟩
    have hE1' : E₁.card = m + 1 := by omega
    let row : Fin m → Finset (Fin 2) := fun i => Finset.univ.filter (fun j : Fin 2 => (i, j) ∈ E₁)
    have hcard : E₁.card = ∑ i : Fin m, (row i).card :=
      (x2603_04912_thm3_1_aux3 E₁ haug.1).1
    have hdeg : ∀ i : Fin m, (row i).card = 1 ∨ (row i).card = 2 :=
      (x2603_04912_thm3_1_aux3 E₁ haug.1).2.2 (by norm_num; omega)
    have hexr : ∃ r : Fin m, (row r).card = 2 := by
      by_contra hall
      push Not at hall
      have hle1 : ∀ i : Fin m, (row i).card ≤ 1 := fun i => by
        rcases hdeg i with h1 | h2
        · omega
        · exact absurd h2 (hall i)
      have hsum : ∑ i : Fin m, (row i).card ≤ m := by
        calc ∑ i : Fin m, (row i).card ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => hle1 i)
          _ = m := by simp
      omega
    rcases hexr with ⟨r, hr⟩
    have hr_all : ∀ j : Fin 2, (r, j) ∈ E₁ := by
      have hru : row r = Finset.univ := Finset.eq_univ_of_card (row r) (by simpa using hr)
      intro j
      have hj : j ∈ row r := by rw [hru]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    have hother : ∀ i : Fin m, i ≠ r → (row i).card = 1 := by
      intro i hir
      rcases hdeg i with h1 | h2
      · exact h1
      · exfalso
        have hiu : row i = Finset.univ := Finset.eq_univ_of_card (row i) (by simpa using h2)
        have hi_all : ∀ j : Fin 2, (i, j) ∈ E₁ := fun j => by
          have hj : j ∈ row i := by rw [hiu]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2
        exact haug.1 ⟨i, r, 0, 1, hir, by decide, hi_all 0, hi_all 1, hr_all 0, hr_all 1⟩
    have hother_mem : ∀ (i : Fin m) (j l : Fin 2), i ≠ r → (i, j) ∉ E₁ → l ≠ j → (i, l) ∈ E₁ := by
      intro i j l hir hij hlj
      have h1 : (row i).card = 1 := hother i hir
      rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
      have hcmem : c ∈ row i := by rw [hc]; exact Finset.mem_singleton_self c
      have hcE : (i, c) ∈ E₁ := (Finset.mem_filter.mp hcmem).2
      have hcj : c ≠ j := fun h => hij (h ▸ hcE)
      have hcl : c = l := by fin_cases c <;> fin_cases j <;> fin_cases l <;> simp_all
      exact hcl ▸ hcE
    have hE2_empty : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨i, j⟩
        rcases b with ⟨p, q⟩
        have hnd : (i, j) ≠ (p, q) := by
          intro heq
          exact haug.2.1 _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_left _ _)
        have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_right _ _)
        have hir : i ≠ r := fun h => hij (h ▸ hr_all j)
        have hpr : p ≠ r := fun h => hpq (h ▸ hr_all q)
        have hip : i ≠ p := by
          intro h
          subst h
          have hjq : j ≠ q := fun h => hnd (by rw [h])
          exact hpq (hother_mem i j q hir hij hjq.symm)
        by_cases hjq : j = q
        · subst hjq
          let l : Fin 2 := if j = 0 then 1 else 0
          have hlj : l ≠ j := by fin_cases j <;> decide
          apply hnoGen
          right; right
          refine ⟨i, p, r, j, j, l, he, hir.symm, hpr.symm, hlj, hlj,
            Or.inl (hr_all l), Or.inl (hr_all j), Or.inl (hr_all j),
            Or.inl (hother_mem i j l hir hij hlj),
            Or.inl (hother_mem p j l hpr hpq hlj), ?_⟩
          rintro ⟨_, hne⟩
          exact absurd rfl hne
        · apply hnoGen
          right; left
          refine ⟨i, p, j, q, hip, hjq, he,
            Or.inl (hother_mem i j q hir hij (Ne.symm hjq)),
            Or.inl (hother_mem p q j hpr hpq hjq)⟩
    simp [hE1', hE2_empty]
  · exact le_csSup (x2603_04912_thm3_1_aux5 m 2) hmem

lemma x2603_04912_thm3_1_aux7 : x2603_04912_zL 3 3 = 6 := by
  unfold x2603_04912_zL
  have hzar : SimpleGraph.zarankiewicz 3 3 2 2 = 6 := x2603_04912_thm3_1_aux4.2.1
  have hmem : 6 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin 3 × Fin 3)) (E₂ : Finset (Sym2 (Fin 3 × Fin 3))),
      x2603_04912_isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 3 3 2 2 ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    let E₁ : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hcard : E₁.card = 6 := by dsimp only [E₁]; decide
    have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by dsimp only [E₁, x2603_04912_hasC4]; decide
    refine ⟨E₁, ∅, ⟨hnotC4, by simp, by simp, by simp⟩, by omega, ?_, by simp [hcard]⟩
    rintro (hc4 | ⟨i, k, j, l, _, _, h2, _⟩ | ⟨i, p, k, j, q, l, h2, _⟩)
    · exact hnotC4 hc4
    · simp at h2
    · simp at h2
  apply le_antisymm
  · refine csSup_le ⟨6, hmem⟩ ?_
    rintro k ⟨E₁, E₂, haug, hE1, hnoGen, rfl⟩
    have hE1' : E₁.card = 6 := by omega
    let row : Fin 3 → Finset (Fin 3) := fun i => Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ E₁)
    have hcard : E₁.card = ∑ i : Fin 3, (row i).card :=
      (x2603_04912_thm3_1_aux3 E₁ haug.1).1
    have hdeg : ∀ i : Fin 3, (row i).card = 1 ∨ (row i).card = 2 :=
      (x2603_04912_thm3_1_aux3 E₁ haug.1).2.2 (by norm_num; omega)
    have hdeg2 : ∀ i : Fin 3, (row i).card = 2 := by
      have hle2 : ∀ i : Fin 3, (row i).card ≤ 2 := fun i => by
        rcases hdeg i with h1 | h2 <;> omega
      have hsum : ∑ i : Fin 3, (row i).card = ∑ _i : Fin 3, 2 := by
        rw [← hcard, hE1']; simp
      intro i
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle2 j)).mp hsum i (Finset.mem_univ i)
    have hmiss : ∀ (i : Fin 3) (j j' : Fin 3), (i, j) ∉ E₁ → j' ≠ j → (i, j') ∈ E₁ := by
      intro i j j' hij hne
      by_contra hij'
      have hsub : row i ⊆ (Finset.univ : Finset (Fin 3)) \ {j, j'} := by
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact hij (Finset.mem_filter.mp hc).2
        · exact hij' (Finset.mem_filter.mp hc).2
      have hle := Finset.card_le_card hsub
      have hpair : ({j, j'} : Finset (Fin 3)).card = 2 := Finset.card_pair hne.symm
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hpair, hdeg2 i] at hle
      omega
    have hE2_empty : E₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨i, j⟩
        rcases b with ⟨p, q⟩
        have hnd : (i, j) ≠ (p, q) := fun heq =>
          haug.2.1 _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_left _ _)
        have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_right _ _)
        have hip : i ≠ p := by
          intro h
          subst h
          have hjq : j ≠ q := fun h => hnd (by rw [h])
          exact hpq (hmiss i j q hij hjq.symm)
        have hjq : j ≠ q := by
          intro h
          subst h
          let c₁ : Fin 3 := if j = 0 then 1 else 0
          let c₂ : Fin 3 := if j = 2 then 1 else 2
          have hc12 : c₁ ≠ c₂ := by fin_cases j <;> decide
          have hc1j : c₁ ≠ j := by fin_cases j <;> decide
          have hc2j : c₂ ≠ j := by fin_cases j <;> decide
          exact haug.1 ⟨i, p, c₁, c₂, hip, hc12,
            hmiss i j c₁ hij hc1j, hmiss i j c₂ hij hc2j,
            hmiss p j c₁ hpq hc1j, hmiss p j c₂ hpq hc2j⟩
        apply hnoGen
        right; left
        exact ⟨i, p, j, q, hip, hjq, he,
          Or.inl (hmiss i j q hij hjq.symm), Or.inl (hmiss p q j hpq hjq)⟩
    simp [hE1', hE2_empty]
  · exact le_csSup (x2603_04912_thm3_1_aux5 3 3) hmem

lemma x2603_04912_thm3_1_aux8 : x2603_04912_zL 4 3 = 8 := by
  unfold x2603_04912_zL
  have hzar : SimpleGraph.zarankiewicz 4 3 2 2 = 7 := x2603_04912_thm3_1_aux4.2.2
  have hmem : 8 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin 4 × Fin 3)) (E₂ : Finset (Sym2 (Fin 4 × Fin 3))),
      x2603_04912_isAugGraph E₁ E₂ ∧ E₁.card = SimpleGraph.zarankiewicz 4 3 2 2 ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧ E₁.card + E₂.card = k } := by
    let E₁ : Finset (Fin 4 × Fin 3) :=
      {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 2)}
    let E₂ : Finset (Sym2 (Fin 4 × Fin 3)) :=
      {s(((0 : Fin 4), (1 : Fin 3)), ((0 : Fin 4), (2 : Fin 3)))}
    have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
      dsimp only [E₁, x2603_04912_hasC4]
      decide
    have hcard1 : E₁.card = 7 := by dsimp only [E₁]; decide
    refine ⟨E₁, E₂, ?_, by omega, ?_, ?_⟩
    · refine ⟨hnotC4, ?_, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_singleton] at he
        subst he
        rw [Sym2.mk_isDiag_iff]
        decide
      · intro e he c hc
        rw [Finset.mem_singleton] at he
        subst he
        rw [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl <;> dsimp only [E₁] <;> decide
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.mem_singleton] at he₁ he₂
        exact absurd (he₁.trans he₂.symm) hne
    · rintro (hc4 | ⟨i, k, j, l, hik, hjl, he, _⟩ |
        ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, _, _, _⟩)
      · exact hnotC4 hc4
      · rw [Finset.mem_singleton, Sym2.eq_iff] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hik ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
        · exact hik ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
      · rw [Finset.mem_singleton, Sym2.eq_iff] at he
        have hnz : ∀ (x : Fin 4) (y : Fin 3), x ≠ 0 →
            ((x, y) ∈ E₁ ∨ ∃ e ∈ E₂, (x, y) ∈ e) → (x, y) ∈ E₁ := by
          intro x y hx hocc
          rcases hocc with h1 | ⟨e, he', hxy⟩
          · exact h1
          · rw [Finset.mem_singleton] at he'
            subst he'
            rw [Sym2.mem_iff] at hxy
            rcases hxy with hxy | hxy
            · exact absurd (Prod.mk.inj hxy).1 hx
            · exact absurd (Prod.mk.inj hxy).1 hx
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hl0 : l = 0 := by fin_cases l <;> simp_all
          subst hl0
          have hk0 : (k, (0 : Fin 3)) ∈ E₁ := hnz k 0 hki hkl
          have hk1 : (k, (1 : Fin 3)) ∈ E₁ := hnz k 1 hki hkj
          have hk2 : (k, (2 : Fin 3)) ∈ E₁ := hnz k 2 hki hkq
          fin_cases k
          · exact hki rfl
          · exact absurd hk2 (by dsimp only [E₁]; decide)
          · exact absurd hk1 (by dsimp only [E₁]; decide)
          · exact absurd hk0 (by dsimp only [E₁]; decide)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          have hl0 : l = 0 := by fin_cases l <;> simp_all
          subst hl0
          have hk0 : (k, (0 : Fin 3)) ∈ E₁ := hnz k 0 hki hkl
          have hk2 : (k, (2 : Fin 3)) ∈ E₁ := hnz k 2 hki hkj
          have hk1 : (k, (1 : Fin 3)) ∈ E₁ := hnz k 1 hki hkq
          fin_cases k
          · exact hki rfl
          · exact absurd hk2 (by dsimp only [E₁]; decide)
          · exact absurd hk1 (by dsimp only [E₁]; decide)
          · exact absurd hk0 (by dsimp only [E₁]; decide)
    · rw [hcard1]; simp [E₂]
  apply le_antisymm
  · refine csSup_le ⟨8, hmem⟩ ?_
    rintro k ⟨E₁, E₂, haug, hE1, hnoGen, rfl⟩
    have hE1' : E₁.card = 7 := by omega
    let row : Fin 4 → Finset (Fin 3) := fun i => Finset.univ.filter (fun j : Fin 3 => (i, j) ∈ E₁)
    have hcard : E₁.card = ∑ i : Fin 4, (row i).card :=
      (x2603_04912_thm3_1_aux3 E₁ haug.1).1
    have hdeg : ∀ i : Fin 4, (row i).card = 1 ∨ (row i).card = 2 :=
      (x2603_04912_thm3_1_aux3 E₁ haug.1).2.2 (by norm_num; omega)
    have hexr0 : ∃ r₀ : Fin 4, (row r₀).card = 1 := by
      by_contra hall
      push Not at hall
      have h2 : ∀ i : Fin 4, (row i).card = 2 := fun i => by
        rcases hdeg i with h1 | h2
        · exact absurd h1 (hall i)
        · exact h2
      have hsum : ∑ i : Fin 4, (row i).card = 8 := by
        simp [h2]
      omega
    rcases hexr0 with ⟨r₀, hr0⟩
    have hother2 : ∀ i : Fin 4, i ≠ r₀ → (row i).card = 2 := by
      intro i hir0
      rcases hdeg i with h1 | h2
      · exfalso
        have hle2 : ∀ x : Fin 4, (row x).card ≤ 2 := fun x => by
          rcases hdeg x with hx | hx <;> omega
        have hsum : ∑ x : Fin 4, (row x).card ≤ 6 := by
          have hsub : ∑ x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, (row x).card ≤ 4 := by
            calc ∑ x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, (row x).card
                ≤ ∑ _x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, 2 :=
                  Finset.sum_le_sum (fun x _ => hle2 x)
              _ = 4 := by
                  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                    Finset.card_univ, Fintype.card_fin, Finset.card_pair hir0.symm]
                  rfl
          have hsplit : ∑ x : Fin 4, (row x).card =
              (row r₀).card + (row i).card +
              ∑ x ∈ (Finset.univ : Finset (Fin 4)) \ {r₀, i}, (row x).card := by
            rw [← Finset.sum_sdiff (Finset.subset_univ ({r₀, i} : Finset (Fin 4)))]
            rw [Finset.sum_pair hir0.symm]
            omega
          omega
        omega
      · exact h2
    have hmiss : ∀ (i : Fin 4) (j j' : Fin 3), i ≠ r₀ → (i, j) ∉ E₁ → j' ≠ j → (i, j') ∈ E₁ := by
      intro i j j' hir0 hij hne
      by_contra hij'
      have hsub : row i ⊆ (Finset.univ : Finset (Fin 3)) \ {j, j'} := by
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact hij (Finset.mem_filter.mp hc).2
        · exact hij' (Finset.mem_filter.mp hc).2
      have hle := Finset.card_le_card hsub
      have hpair : ({j, j'} : Finset (Fin 3)).card = 2 := Finset.card_pair hne.symm
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hpair, hother2 i hir0] at hle
      omega
    have hdiff_miss : ∀ (i p : Fin 4) (j q : Fin 3),
        i ≠ r₀ → p ≠ r₀ → i ≠ p → (i, j) ∉ E₁ → (p, q) ∉ E₁ → j ≠ q := by
      intro i p j q hir0 hpr0 hip hij hpq h
      subst h
      let c₁ : Fin 3 := if j = 0 then 1 else 0
      let c₂ : Fin 3 := if j = 2 then 1 else 2
      have hc12 : c₁ ≠ c₂ := by fin_cases j <;> decide
      have hc1j : c₁ ≠ j := by fin_cases j <;> decide
      have hc2j : c₂ ≠ j := by fin_cases j <;> decide
      exact haug.1 ⟨i, p, c₁, c₂, hip, hc12,
        hmiss i j c₁ hir0 hij hc1j, hmiss i j c₂ hir0 hij hc2j,
        hmiss p j c₁ hpr0 hpq hc1j, hmiss p j c₂ hpr0 hpq hc2j⟩
    rcases Finset.card_eq_one.mp hr0 with ⟨c₀, hc0⟩
    have hc0_mem : c₀ ∈ row r₀ := by rw [hc0]; exact Finset.mem_singleton_self c₀
    have hc0_in : (r₀, c₀) ∈ E₁ := (Finset.mem_filter.mp hc0_mem).2
    let c₁ : Fin 3 := if c₀ = 0 then 1 else 0
    let c₂ : Fin 3 := if c₀ = 2 then 1 else 2
    have hc10 : c₁ ≠ c₀ := by fin_cases c₀ <;> decide
    have hc20 : c₂ ≠ c₀ := by fin_cases c₀ <;> decide
    have hc12 : c₁ ≠ c₂ := by fin_cases c₀ <;> decide
    have hc_cases : ∀ c : Fin 3, c = c₀ ∨ c = c₁ ∨ c = c₂ := by
      intro c; fin_cases c₀ <;> fin_cases c <;> decide
    have hhit_r0 : ∀ e ∈ E₂, (r₀, c₁) ∈ e ∨ (r₀, c₂) ∈ e := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with ⟨i, j⟩
        rcases b with ⟨p, q⟩
        have hnd : (i, j) ≠ (p, q) := fun heq =>
          haug.2.1 _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_left _ _)
        have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he _ (Sym2.mem_mk_right _ _)
        by_cases hir0 : i = r₀
        · subst hir0
          have hj0 : j ≠ c₀ := fun h => hij (h ▸ hc0_in)
          rcases hc_cases j with rfl | rfl | rfl
          · exact absurd rfl hj0
          · exact Or.inl (Sym2.mem_mk_left _ _)
          · exact Or.inr (Sym2.mem_mk_left _ _)
        · by_cases hpr0 : p = r₀
          · subst hpr0
            have hq0 : q ≠ c₀ := fun h => hpq (h ▸ hc0_in)
            rcases hc_cases q with rfl | rfl | rfl
            · exact absurd rfl hq0
            · exact Or.inl (Sym2.mem_mk_right _ _)
            · exact Or.inr (Sym2.mem_mk_right _ _)
          · exfalso
            have hip : i ≠ p := by
              intro h; subst h
              have hjq : j ≠ q := fun h => hnd (by rw [h])
              exact hpq (hmiss i j q hir0 hij hjq.symm)
            have hjq : j ≠ q := hdiff_miss i p j q hir0 hpr0 hip hij hpq
            apply hnoGen
            right; left
            exact ⟨i, p, j, q, hip, hjq, he,
              Or.inl (hmiss i j q hir0 hij hjq.symm), Or.inl (hmiss p q j hpr0 hpq hjq)⟩
    have hE2_le : E₂.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rcases Finset.one_lt_card.mp hgt with ⟨e₁, he₁, e₂, he₂, hne12⟩
      have hdisj12 : ∀ x, x ∈ e₁ → x ∉ e₂ := haug.2.2.2 e₁ he₁ e₂ he₂ hne12
      have hocc_r0 : ∀ c : Fin 3, (r₀, c) ∈ E₁ ∨ ∃ e ∈ E₂, (r₀, c) ∈ e := by
        intro c
        rcases hc_cases c with rfl | rfl | rfl
        · exact Or.inl hc0_in
        · rcases hhit_r0 e₁ he₁ with h1 | h1
          · exact Or.inr ⟨e₁, he₁, h1⟩
          · rcases hhit_r0 e₂ he₂ with h2 | h2
            · exact Or.inr ⟨e₂, he₂, h2⟩
            · exact absurd h2 (hdisj12 _ h1)
        · rcases hhit_r0 e₁ he₁ with h1 | h1
          · rcases hhit_r0 e₂ he₂ with h2 | h2
            · exact absurd h2 (hdisj12 _ h1)
            · exact Or.inr ⟨e₂, he₂, h2⟩
          · exact Or.inr ⟨e₁, he₁, h1⟩
      have hnot_both : ¬ ((r₀, c₁) ∈ e₁ ∧ (r₀, c₂) ∈ e₁) := by
        rintro ⟨h1, h2⟩
        rcases hhit_r0 e₂ he₂ with h3 | h3
        · exact hdisj12 _ h1 h3
        · exact hdisj12 _ h2 h3
      have hex_form : ∃ (j : Fin 3) (p : Fin 4) (q : Fin 3),
          j ≠ c₀ ∧ p ≠ r₀ ∧ e₁ = s((r₀, j), (p, q)) := by
        induction e₁ using Sym2.ind with
        | _ a b =>
          rcases a with ⟨i, j⟩
          rcases b with ⟨p, q⟩
          have hnd : (i, j) ≠ (p, q) := fun heq =>
            haug.2.1 _ he₁ (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
          have hij : (i, j) ∉ E₁ := haug.2.2.1 _ he₁ _ (Sym2.mem_mk_left _ _)
          have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he₁ _ (Sym2.mem_mk_right _ _)
          rcases hhit_r0 _ he₁ with hmem1 | hmem2
          · rw [Sym2.mem_iff] at hmem1
            rcases hmem1 with h1 | h1
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              refine ⟨c₁, p, q, hc10, ?_, rfl⟩
              intro hp; subst hp
              have hq0 : q ≠ c₀ := fun h => hpq (h ▸ hc0_in)
              rcases hc_cases q with rfl | rfl | rfl
              · exact hq0 rfl
              · exact hnd rfl
              · exact hnot_both ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              refine ⟨c₁, i, j, hc10, ?_, Sym2.eq_swap⟩
              intro hi; subst hi
              have hj0 : j ≠ c₀ := fun h => hij (h ▸ hc0_in)
              rcases hc_cases j with rfl | rfl | rfl
              · exact hj0 rfl
              · exact hnd rfl
              · exact hnot_both ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          · rw [Sym2.mem_iff] at hmem2
            rcases hmem2 with h2 | h2
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              refine ⟨c₂, p, q, hc20, ?_, rfl⟩
              intro hp; subst hp
              have hq0 : q ≠ c₀ := fun h => hpq (h ▸ hc0_in)
              rcases hc_cases q with rfl | rfl | rfl
              · exact hq0 rfl
              · exact hnot_both ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
              · exact hnd rfl
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              refine ⟨c₂, i, j, hc20, ?_, Sym2.eq_swap⟩
              intro hi; subst hi
              have hj0 : j ≠ c₀ := fun h => hij (h ▸ hc0_in)
              rcases hc_cases j with rfl | rfl | rfl
              · exact hj0 rfl
              · exact hnot_both ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
              · exact hnd rfl
      rcases hex_form with ⟨j, p, q, hj0, hpr0, he1_eq⟩
      rw [he1_eq] at he₁
      have hpq : (p, q) ∉ E₁ := haug.2.2.1 _ he₁ _ (Sym2.mem_mk_right _ _)
      by_cases hjq : j = q
      · subst hjq
        have hex_c' : ∃ c' : Fin 3, c' ≠ c₀ ∧ c' ≠ j := by
          rcases hc_cases j with rfl | rfl | rfl
          · exact absurd rfl hj0
          · exact ⟨c₂, hc20, hc12.symm⟩
          · exact ⟨c₁, hc10, hc12⟩
        rcases hex_c' with ⟨c', hc'0, hc'j⟩
        have hex_miss : ∀ i : Fin 4, i ≠ r₀ → ∃ c : Fin 3, (i, c) ∉ E₁ := by
          intro i hir0
          by_contra hall
          push Not at hall
          have hru : row i = Finset.univ := by
            ext c; simp [row, hall c]
          have h3 : (row i).card = 3 := by rw [hru]; simp
          have h2 := hother2 i hir0
          omega
        classical
        let f : Fin 4 → Fin 3 := fun i =>
          if hi : i ≠ r₀ then Classical.choose (hex_miss i hi) else 0
        have hf_miss : ∀ i : Fin 4, (hi : i ≠ r₀) → (i, f i) ∉ E₁ := by
          intro i hi
          simp only [f, dif_pos hi]
          exact Classical.choose_spec (hex_miss i hi)
        have hf_inj : Set.InjOn f (↑((Finset.univ : Finset (Fin 4)).erase r₀)) := by
          intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and] at hi₁ hi₂
          by_contra hne
          exact hdiff_miss i₁ i₂ (f i₁) (f i₂) hi₁ hi₂ hne (hf_miss i₁ hi₁) (hf_miss i₂ hi₂) heq
        have himg : ((Finset.univ : Finset (Fin 4)).erase r₀).image f = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        have hc'_mem : c' ∈ ((Finset.univ : Finset (Fin 4)).erase r₀).image f := by
          rw [himg]; exact Finset.mem_univ c'
        rcases Finset.mem_image.mp hc'_mem with ⟨k, hk_er, hfk⟩
        have hkr0 : k ≠ r₀ := (Finset.mem_erase.mp hk_er).1
        have hkc' : (k, c') ∉ E₁ := hfk ▸ hf_miss k hkr0
        have hkp : k ≠ p := by
          intro h; subst h
          exact hpq (hmiss k c' j hkr0 hkc' hc'j.symm)
        apply hnoGen
        right; right
        refine ⟨r₀, p, k, j, j, c₀, he₁, hkr0, hkp, hj0.symm, hj0.symm,
          Or.inl (hmiss k c' c₀ hkr0 hkc' hc'0.symm),
          Or.inl (hmiss k c' j hkr0 hkc' hc'j.symm),
          Or.inl (hmiss k c' j hkr0 hkc' hc'j.symm),
          Or.inl hc0_in,
          Or.inl (hmiss p j c₀ hpr0 hpq hj0.symm), ?_⟩
        rintro ⟨_, hne⟩
        exact absurd rfl hne
      · apply hnoGen
        right; left
        exact ⟨r₀, p, j, q, hpr0.symm, hjq, he₁,
          hocc_r0 q, Or.inl (hmiss p q j hpr0 hpq hjq)⟩
    omega
  · exact le_csSup (x2603_04912_thm3_1_aux5 4 3) hmem

theorem x2603_04912_thm3_1 :
    (∀ m : ℕ, 2 ≤ m → x2603_04912_zL m 2 = m + 1) ∧
    x2603_04912_zL 3 3 = 6 ∧
    x2603_04912_zL 4 3 = 8 :=
  ⟨x2603_04912_thm3_1_aux6, x2603_04912_thm3_1_aux7, x2603_04912_thm3_1_aux8⟩
end

-- forge:entry x2107_01717_cor3_1 kind=disproved origin=paper
section
/- Corollary 3.1 -/
/- Corollary 3.1 -/
-- counterexample: F = ZMod 3, n = 4, k = 2, d = 3, C = LinearMap.range (fun v => ![v 0, v 1, v 0 + v 1, v 0 + 2 * v 1]) (the [4, 2, 3]_3 tetracode), w = 4
theorem x2107_01717_cor3_1_disproof :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k d : ℕ)
      (C : Submodule F (Fin n → F)) (hC : x2107_01717_isMDSCode C k d),
      x2107_01717_bWeightCount C 2 0 = 1 ∧
      (∀ w : ℕ, 1 ≤ w → w ≤ d → x2107_01717_bWeightCount C 2 w = 0) ∧
      (∀ w : ℕ, d + 1 ≤ w → w ≤ n →
        (x2107_01717_bWeightCount C 2 w : ℤ) =
          (if w = n then 1 else 0) * x2107_01717_A (Fintype.card F) n d +
          (∑ i ∈ Finset.Icc 1 (Int.floor (x2107_01717_p1_M1 w 0 2 d)).toNat,
            (Nat.choose (n - w + i - 1) (i - 1) : ℤ) * (Nat.choose (w - i - 1) i : ℤ) *
            x2107_01717_A (Fintype.card F) (w - i) d) +
          (∑ i ∈ Finset.Icc 1 ((Int.floor (x2107_01717_p1_M2 w 2 d) + 1).toNat),
            (2 * (Nat.choose (n - w + i - 1) (i - 1) : ℤ) + (Nat.choose (n - w + i) i : ℤ)) *
            (Nat.choose (w - i - 1) (i - 1) : ℤ) * x2107_01717_A (Fintype.card F) (w - i) d))) := by
  intro h
  let f : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
    { toFun := fun v => ![v 0, v 1, v 0 + v 1, v 0 + 2 * v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by
        ext i
        fin_cases i <;> simp <;> ring }
  have hf_inj : Function.Injective f := by
    intro u v huv
    ext i
    fin_cases i
    · simpa [f] using congr_fun huv 0
    · simpa [f] using congr_fun huv 1
  let C : Submodule (ZMod 3) (Fin 4 → ZMod 3) := LinearMap.range f
  have hfinrank : Module.finrank (ZMod 3) C = 2 := by
    rw [← (LinearEquiv.ofInjective f hf_inj).finrank_eq]
    simp
  have hham : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → hammingNorm (f v) = 3 := by
    have hdec : ∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
        hammingNorm (![a, b, a + b, a + 2 * b] : Fin 4 → ZMod 3) = 3 := by decide
    intro v hv
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push_neg at h0
      apply hv
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    exact hdec (v 0) (v 1) hv'
  have hset : { w : ℕ | ∃ c : Fin 4 → ZMod 3, c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = w } = {3} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, ⟨v, rfl⟩, hne, rfl⟩
      have hv : v ≠ 0 := by
        intro hv0
        apply hne
        simp [hv0]
      exact hham v hv
    · rintro rfl
      refine ⟨f ![1, 0], ⟨![1, 0], rfl⟩, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 0
        simp [f] at this
      · exact hham ![1, 0] (by decide)
  have hMDS : x2107_01717_isMDSCode C 2 3 := by
    refine ⟨by norm_num, by norm_num, hfinrank, ?_, by norm_num⟩
    rw [hset, csInf_singleton]
  have hcor := (h (ZMod 3) 4 2 3 C hMDS).2.2 4 (by norm_num) (by norm_num)
  have hbw_nonzero : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → x2107_01717_bWeight 2 (f v) = 4 := by
    have hdec : ∀ a b : ZMod 3, (a ≠ 0 ∨ b ≠ 0) →
        x2107_01717_bWeight 2 (![a, b, a + b, a + 2 * b] : Fin 4 → ZMod 3) = 4 := by decide
    intro v hv
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push_neg at h0
      apply hv
      ext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    exact hdec (v 0) (v 1) hv'
  have hbw_zero : x2107_01717_bWeight 2 (0 : Fin 4 → ZMod 3) = 0 := by decide
  have hcount : x2107_01717_bWeightCount C 2 4 = 8 := by
    unfold x2107_01717_bWeightCount
    have hfilt :
        (@Finset.filter (Fin 4 → ZMod 3) (fun c => c ∈ C ∧ x2107_01717_bWeight 2 c = 4)
          (Classical.decPred _) Finset.univ) =
        (Finset.univ.filter (fun v : Fin 2 → ZMod 3 => v ≠ 0)).image f := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, rfl⟩, hbw⟩
        refine ⟨v, ?_, rfl⟩
        intro hv0
        rw [hv0, map_zero, hbw_zero] at hbw
        omega
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, rfl⟩, hbw_nonzero v hv⟩
    rw [hfilt, Finset.card_image_of_injective _ hf_inj]
    decide
  have hM1 : Int.floor (x2107_01717_p1_M1 4 0 2 3) = 0 := by
    unfold x2107_01717_p1_M1
    norm_num
  have hM2 : Int.floor (x2107_01717_p1_M2 4 2 3) = 0 := by
    unfold x2107_01717_p1_M2
    norm_num
  have hA4 : x2107_01717_A 3 4 3 = 0 := by decide
  have hA3 : x2107_01717_A 3 3 3 = 2 := by decide
  rw [hcount, ZMod.card, hM1, hM2, hA4] at hcor
  simp [hA3] at hcor
end

-- forge:entry x2108_09428_lem2 kind=disproved origin=paper
section
/- Lemma 2 -/
/- Lemma 2 -/
-- counterexample: F = ZMod 3, n = 5, k = 3, d = 2, C = { ![a, b, c, a + b + c, 0] | a, b, c : ZMod 3 }
theorem x2108_09428_lem2_disproof :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k d : ℕ)
      (C : Submodule F (Fin n → F)) (hk : 1 < k) (hdim : Module.finrank F C = k)
      (hd : x2108_09428_p0_minDist C = d)
      (hng : n - 1 = x2108_09428_p0_griesmer (Fintype.card F) k d),
      (Fintype.card F ∣ d → x2108_09428_p0_isDistOptimal C) ∧
      (¬ Fintype.card F ∣ d → x2108_09428_p0_isAlmostDistOptimal C)) := by
  intro h
  have hnorm5 : ∀ v : Fin 5 → ZMod 3,
      hammingNorm v =
        (if v 0 = 0 then 0 else 1) + (if v 1 = 0 then 0 else 1) +
        (if v 2 = 0 then 0 else 1) + (if v 3 = 0 then 0 else 1) +
        (if v 4 = 0 then 0 else 1) := by
    intro v
    rw [hammingNorm, Finset.card_filter, Fin.sum_univ_five]
    simp [ite_not]
  let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 5 → ZMod 3) :=
    { toFun := fun x => ![x 0, x 1, x 2, x 0 + x 1 + x 2, 0]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring }
  let C : Submodule (ZMod 3) (Fin 5 → ZMod 3) := LinearMap.range φ
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    ext i
    fin_cases i
    · simpa [φ] using congrFun hxy 0
    · simpa [φ] using congrFun hxy 1
    · simpa [φ] using congrFun hxy 2
  have hdim : Module.finrank (ZMod 3) C = 3 := by
    rw [← (LinearEquiv.ofInjective φ hφ_inj).finrank_eq, Module.finrank_fin_fun]
  have h2_mem : 2 ∈ { w : ℕ | ∃ c : Fin 5 → ZMod 3, c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = w } := by
    refine ⟨φ ![1, 0, 0], ⟨![1, 0, 0], rfl⟩, ?_, ?_⟩
    · intro h0
      have h00 := congrFun h0 0
      simp [φ] at h00
    · rw [hnorm5]
      simp [φ]
  have hd : x2108_09428_p0_minDist C = 2 := by
    unfold x2108_09428_p0_minDist
    apply le_antisymm
    · exact Nat.sInf_le h2_mem
    · apply le_csInf ⟨2, h2_mem⟩
      rintro w ⟨c, ⟨x, rfl⟩, hcne, rfl⟩
      rw [hnorm5]
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, ↓reduceIte, add_zero]
      have hxne : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
        rintro ⟨h0, h1, h2⟩
        apply hcne
        ext i
        fin_cases i <;> simp [φ, h0, h1, h2]
      by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0 <;>
        simp [h0, h1, h2] at hxne ⊢ <;> split_ifs <;> omega
  have hng : 5 - 1 = x2108_09428_p0_griesmer (Fintype.card (ZMod 3)) 3 2 := by
    unfold x2108_09428_p0_griesmer
    rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    have hc0 : Nat.ceil ((2 : ℚ) / (3 : ℚ) ^ 0) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have hc1 : Nat.ceil ((2 : ℚ) / (3 : ℚ) ^ 1) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have hc2 : Nat.ceil ((2 : ℚ) / (3 : ℚ) ^ 2) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    simp only [Nat.cast_ofNat]
    rw [hc0, hc1, hc2]
  have hndvd : ¬ Fintype.card (ZMod 3) ∣ 2 := by
    rw [ZMod.card]
    decide
  have halm : x2108_09428_p0_isAlmostDistOptimal C :=
    (h (ZMod 3) 5 3 2 C (by omega) hdim hd hng).2 hndvd
  rcases halm with ⟨C', hdim', hd', _⟩
  rw [hdim] at hdim'
  rw [hd] at hd'
  norm_num at hd'
  have hmin : ∀ v : Fin 5 → ZMod 3, v ∈ C' → v ≠ 0 → 3 ≤ hammingNorm v := by
    intro v hv hne
    have hle : x2108_09428_p0_minDist C' ≤ hammingNorm v :=
      Nat.sInf_le ⟨v, hv, hne, rfl⟩
    omega
  let proj : C' →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
    { toFun := fun v i => v.1 ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_inj : Function.Injective proj := by
    intro v w hvw
    ext i
    by_contra hne
    have hdiff_ne : (v - w).1 ≠ 0 := by
      intro h0
      exact hne (sub_eq_zero.mp (congrFun h0 i))
    have hge := hmin (v - w).1 (v - w).2 hdiff_ne
    have h0 : (v - w).1 0 = 0 := sub_eq_zero.mpr (congrFun hvw 0)
    have h1 : (v - w).1 1 = 0 := sub_eq_zero.mpr (congrFun hvw 1)
    have h2 : (v - w).1 2 = 0 := sub_eq_zero.mpr (congrFun hvw 2)
    rw [hnorm5, h0, h1, h2] at hge
    simp only [↓reduceIte, zero_add] at hge
    split_ifs at hge <;> omega
  have hproj_surj : Function.Surjective proj := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hproj_inj
    · rw [hdim', Module.finrank_fin_fun]
  obtain ⟨v0, hv0⟩ := hproj_surj ![1, 0, 0]
  obtain ⟨v1, hv1⟩ := hproj_surj ![0, 1, 0]
  obtain ⟨v2, hv2⟩ := hproj_surj ![0, 0, 1]
  have hv0_0 : v0.1 0 = 1 := congrFun hv0 0
  have hv0_1 : v0.1 1 = 0 := congrFun hv0 1
  have hv0_2 : v0.1 2 = 0 := congrFun hv0 2
  have hv1_0 : v1.1 0 = 0 := congrFun hv1 0
  have hv1_1 : v1.1 1 = 1 := congrFun hv1 1
  have hv1_2 : v1.1 2 = 0 := congrFun hv1 2
  have hv2_0 : v2.1 0 = 0 := congrFun hv2 0
  have hv2_1 : v2.1 1 = 0 := congrFun hv2 1
  have hv2_2 : v2.1 2 = 1 := congrFun hv2 2
  have hv0_34 : v0.1 3 ≠ 0 ∧ v0.1 4 ≠ 0 := by
    have hne : v0.1 ≠ 0 := fun h0 => by simpa [hv0_0] using congrFun h0 0
    have hge := hmin v0.1 v0.2 hne
    rw [hnorm5, hv0_0, hv0_1, hv0_2] at hge
    simp only [one_ne_zero, ↓reduceIte, add_zero] at hge
    constructor <;> intro hz <;> simp [hz] at hge <;> split_ifs at hge <;> omega
  have hv1_34 : v1.1 3 ≠ 0 ∧ v1.1 4 ≠ 0 := by
    have hne : v1.1 ≠ 0 := fun h0 => by simpa [hv1_1] using congrFun h0 1
    have hge := hmin v1.1 v1.2 hne
    rw [hnorm5, hv1_0, hv1_1, hv1_2] at hge
    simp only [one_ne_zero, ↓reduceIte, zero_add, add_zero] at hge
    constructor <;> intro hz <;> simp [hz] at hge <;> split_ifs at hge <;> omega
  have hv2_34 : v2.1 3 ≠ 0 ∧ v2.1 4 ≠ 0 := by
    have hne : v2.1 ≠ 0 := fun h0 => by simpa [hv2_2] using congrFun h0 2
    have hge := hmin v2.1 v2.2 hne
    rw [hnorm5, hv2_0, hv2_1, hv2_2] at hge
    simp only [one_ne_zero, ↓reduceIte, zero_add] at hge
    constructor <;> intro hz <;> simp [hz] at hge <;> split_ifs at hge <;> omega
  have hnz : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by
    intro x hx
    fin_cases x
    · exact absurd rfl hx
    · left; rfl
    · right; rfl
  have hpair : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → b = a ∨ b = -a := by
    intro a b ha hb
    rcases hnz a ha with rfl | rfl <;> rcases hnz b hb with rfl | rfl
    · left; rfl
    · right; rfl
    · right; ring
    · left; rfl
  have hrel : ∀ a c : ZMod 3, a ≠ 0 → c ≠ 0 → a - c = 0 ∨ a + c = 0 := by
    intro a c ha hc
    rcases hnz a ha with rfl | rfl <;> rcases hnz c hc with rfl | rfl
    · left; ring
    · right; ring
    · right; ring
    · left; ring
  have hpigeon : ∀ a0 b0 a1 b1 a2 b2 : ZMod 3,
      a0 ≠ 0 → b0 ≠ 0 → a1 ≠ 0 → b1 ≠ 0 → a2 ≠ 0 → b2 ≠ 0 →
      (a0 - a1 = 0 ∧ b0 - b1 = 0) ∨ (a0 + a1 = 0 ∧ b0 + b1 = 0) ∨
      (a0 - a2 = 0 ∧ b0 - b2 = 0) ∨ (a0 + a2 = 0 ∧ b0 + b2 = 0) ∨
      (a1 - a2 = 0 ∧ b1 - b2 = 0) ∨ (a1 + a2 = 0 ∧ b1 + b2 = 0) := by
    intro a0 b0 a1 b1 a2 b2 ha0 hb0 ha1 hb1 ha2 hb2
    rcases hpair a0 b0 ha0 hb0 with h0 | h0 <;>
    rcases hpair a1 b1 ha1 hb1 with h1 | h1 <;>
    rcases hpair a2 b2 ha2 hb2 with h2 | h2
    · rcases hrel a0 a1 ha0 ha1 with h | h <;> [exact Or.inl ⟨h, by rw [h0, h1]; exact h⟩; exact Or.inr (Or.inl ⟨h, by rw [h0, h1]; exact h⟩)]
    · rcases hrel a0 a1 ha0 ha1 with h | h <;> [exact Or.inl ⟨h, by rw [h0, h1]; exact h⟩; exact Or.inr (Or.inl ⟨h, by rw [h0, h1]; exact h⟩)]
    · rcases hrel a0 a2 ha0 ha2 with h | h <;> [exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h0, h2]; exact h⟩)); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by rw [h0, h2]; exact h⟩)))]
    · rcases hrel a1 a2 ha1 ha2 with h | h <;> [exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by rw [h1, h2]; linear_combination -h⟩)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by rw [h1, h2]; linear_combination -h⟩))))]
    · rcases hrel a1 a2 ha1 ha2 with h | h <;> [exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by rw [h1, h2]; exact h⟩)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by rw [h1, h2]; exact h⟩))))]
    · rcases hrel a0 a2 ha0 ha2 with h | h <;> [exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h0, h2]; linear_combination -h⟩)); exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by rw [h0, h2]; linear_combination -h⟩)))]
    · rcases hrel a0 a1 ha0 ha1 with h | h <;> [exact Or.inl ⟨h, by rw [h0, h1]; linear_combination -h⟩; exact Or.inr (Or.inl ⟨h, by rw [h0, h1]; linear_combination -h⟩)]
    · rcases hrel a0 a1 ha0 ha1 with h | h <;> [exact Or.inl ⟨h, by rw [h0, h1]; linear_combination -h⟩; exact Or.inr (Or.inl ⟨h, by rw [h0, h1]; linear_combination -h⟩)]
  rcases hpigeon (v0.1 3) (v0.1 4) (v1.1 3) (v1.1 4) (v2.1 3) (v2.1 4)
      hv0_34.1 hv0_34.2 hv1_34.1 hv1_34.2 hv2_34.1 hv2_34.2 with
      ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hge := hmin (v0.1 - v1.1) (C'.sub_mem v0.2 v1.2) (fun h0 => by
      have := congrFun h0 0; simp [hv0_0, hv1_0] at this)
    rw [hnorm5] at hge
    simp [hv0_0, hv0_1, hv0_2, hv1_0, hv1_1, hv1_2, h3, h4] at hge
  · have hge := hmin (v0.1 + v1.1) (C'.add_mem v0.2 v1.2) (fun h0 => by
      have := congrFun h0 0; simp [hv0_0, hv1_0] at this)
    rw [hnorm5] at hge
    simp [hv0_0, hv0_1, hv0_2, hv1_0, hv1_1, hv1_2, h3, h4] at hge
  · have hge := hmin (v0.1 - v2.1) (C'.sub_mem v0.2 v2.2) (fun h0 => by
      have := congrFun h0 0; simp [hv0_0, hv2_0] at this)
    rw [hnorm5] at hge
    simp [hv0_0, hv0_1, hv0_2, hv2_0, hv2_1, hv2_2, h3, h4] at hge
  · have hge := hmin (v0.1 + v2.1) (C'.add_mem v0.2 v2.2) (fun h0 => by
      have := congrFun h0 0; simp [hv0_0, hv2_0] at this)
    rw [hnorm5] at hge
    simp [hv0_0, hv0_1, hv0_2, hv2_0, hv2_1, hv2_2, h3, h4] at hge
  · have hge := hmin (v1.1 - v2.1) (C'.sub_mem v1.2 v2.2) (fun h0 => by
      have := congrFun h0 1; simp [hv1_1, hv2_1] at this)
    rw [hnorm5] at hge
    simp [hv1_0, hv1_1, hv1_2, hv2_0, hv2_1, hv2_2, h3, h4] at hge
  · have hge := hmin (v1.1 + v2.1) (C'.add_mem v1.2 v2.2) (fun h0 => by
      have := congrFun h0 1; simp [hv1_1, hv2_1] at this)
    rw [hnorm5] at hge
    simp [hv1_0, hv1_1, hv1_2, hv2_0, hv2_1, hv2_2, h3, h4] at hge
end

-- forge:entry x2210_12249_thm2_3_ii kind=disproved origin=paper
section
/- Theorem 2.3 (ii) -/
/- Theorem 2.3 (ii) -/
-- counterexample: p = 5, n = 1, F = ZMod 5 (lifted via ULift), c = 2
theorem x2210_12249_thm2_3_ii_disproof :
    ¬ (∀ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n)
      (F : Type*) [Field F] [Fintype F] [DecidableEq F]
      (hcard : Fintype.card F = p ^ n) (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
      (heta : quadraticChar F (-1) = 1) (h1mc : quadraticChar F (1 - c) = 1)
      (h1pc : quadraticChar F (1 + c) = -1),
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) + 1) / 4 +
          (if quadraticChar F 2 = 1 ∧ quadraticChar F c = 1 then 2
           else if quadraticChar F c = -1 then 1 else 0) ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n - (x2210_12249_ecTrace c : ℚ) - 7) / 4 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) =
        (if quadraticChar F c = -1 then 1 else 0) ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ) =
        ((p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) - 3 -
          4 * (quadraticChar F 2 : ℚ) * (1 + (quadraticChar F c : ℚ))) / 16 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (p : ℚ) ^ n -
          ((x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) +
           (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) +
           (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) +
           (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ)) ∧
      ∀ i : ℕ, 4 < i → x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) := by
  intro h
  have hp : Nat.Prime 5 := by decide
  have hp_odd : (5 : ℕ) ≠ 2 := by decide
  have hn : 1 ≤ 1 := le_rfl
  have h2_ne_0 : (2 : ZMod 5) ≠ 0 := by decide
  have h2_ne_1 : (2 : ZMod 5) ≠ 1 := by decide
  have h2_ne_m1 : (2 : ZMod 5) ≠ -1 := by decide
  have hm1_ne_0 : (-1 : ZMod 5) ≠ 0 := by decide
  have hm1_sq : (-1 : ZMod 5) = (2 : ZMod 5) * (2 : ZMod 5) := by decide
  have h1m2_ne_0 : (1 - 2 : ZMod 5) ≠ 0 := by decide
  have h1m2_sq : (1 - 2 : ZMod 5) = (2 : ZMod 5) * (2 : ZMod 5) := by decide
  have h1p2_nsq : ∀ x : ZMod 5, (1 + 2 : ZMod 5) ≠ x * x := by decide
  have h7 : (Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 =>
      xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (2 : ZMod 5) ^ 2))).card = 7 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨hp⟩
  let F := ULift (ZMod 5)
  let e : F ≃+* ZMod 5 := ULift.ringEquiv
  have he2 : e (2 : F) = (2 : ZMod 5) := rfl
  have hcard : Fintype.card F = 5 ^ 1 := by
    simp [F, Fintype.card_ulift, ZMod.card]
  have hc0 : (2 : F) ≠ 0 := fun h0 => h2_ne_0 (by simpa [he2] using congrArg e h0)
  have hc1 : (2 : F) ≠ 1 := fun h1 => h2_ne_1 (by simpa [he2] using congrArg e h1)
  have hcm1 : (2 : F) ≠ -1 := fun hm1 => h2_ne_m1 (by simpa [he2] using congrArg e hm1)
  have heta : quadraticChar F (-1) = 1 := by
    have hne : (-1 : F) ≠ 0 := fun h0 => hm1_ne_0 (by simpa using congrArg e h0)
    exact (quadraticChar_one_iff_isSquare hne).mpr ⟨2, e.injective (by simpa [he2] using hm1_sq)⟩
  have h1mc : quadraticChar F (1 - 2) = 1 := by
    have hne : (1 - 2 : F) ≠ 0 := fun h0 => h1m2_ne_0 (by simpa [he2] using congrArg e h0)
    exact (quadraticChar_one_iff_isSquare hne).mpr ⟨2, e.injective (by simpa [he2] using h1m2_sq)⟩
  have h1pc : quadraticChar F (1 + 2) = -1 := by
    refine quadraticChar_neg_one_iff_not_isSquare.mpr ?_
    rintro ⟨r, hr⟩
    exact h1p2_nsq (e r) (by simpa [he2] using congrArg e hr)
  have hres := h 5 1 hp hp_odd hn F hcard 2 hc0 hc1 hcm1 heta h1mc h1pc
  have hw2 := hres.2.1
  have htrace : x2210_12249_ecTrace (2 : F) = 2 := by
    unfold x2210_12249_ecTrace
    have hcard_ec :
        (Finset.univ.filter (fun xy : F × F =>
          xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (2 : F) ^ 2))).card =
        (Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 =>
          xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (2 : ZMod 5) ^ 2))).card := by
      refine Finset.card_bij (fun xy _ => (e xy.1, e xy.2)) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        simpa [he2] using congrArg e hxy
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext (e.injective hab.1) (e.injective hab.2)
      · intro xy hxy
        refine ⟨(e.symm xy.1, e.symm xy.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        apply e.injective
        simpa [he2] using hxy
    rw [hcard_ec, h7, hcard]
    norm_num
  rw [htrace] at hw2
  norm_num at hw2
  have hnonneg : (0 : ℚ) ≤ (x2210_12249_omega (fun x : F => x ^ ((5 ^ 1 + 1) / 2)) (2 : F) 2 : ℚ) :=
    Nat.cast_nonneg _
  linarith
end

-- forge:entry x2210_12249_thm2_4_ii_1 kind=disproved origin=paper
section
/- Theorem 2.4 (ii)(1) -/
/- Theorem 2.4 (ii)(1) -/
lemma x2210_12249_thm2_4_ii_1_aux1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (c : F) (i : ℕ) :
    x2210_12249_omega (fun x : ULift F => x ^ k) (ULift.up c) i =
      (Finset.univ.filter (fun b : F =>
        (Finset.univ.filter (fun x : F => (x + 1) ^ k - c * x ^ k = b)).card = i)).card := by
  have ext_ulift : ∀ {a b : ULift F}, a.down = b.down → a = b := by
    intro a b h
    cases a; cases b
    exact congrArg ULift.up h
  have hpow : ∀ (x : ULift F) (m : ℕ), (x ^ m).down = x.down ^ m := by
    intro x m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact congrArg (· * x.down) ih
  have heq : ∀ (x b : ULift F),
      ((x + 1) ^ k - ULift.up c * x ^ k = b) ↔ ((x.down + 1) ^ k - c * x.down ^ k = b.down) := by
    intro x b
    constructor
    · intro h
      have hd := congrArg ULift.down h
      change ((x + 1) ^ k).down - c * (x ^ k).down = b.down at hd
      rw [hpow, hpow] at hd
      exact hd
    · intro h
      apply ext_ulift
      change ((x + 1) ^ k).down - c * (x ^ k).down = b.down
      rw [hpow, hpow]
      exact h
  have hinner : ∀ (b : ULift F),
      x2210_12249_cDDT (fun x : ULift F => x ^ k) (ULift.up c) 1 b =
        (Finset.univ.filter (fun x : F => (x + 1) ^ k - c * x ^ k = b.down)).card := by
    intro b
    unfold x2210_12249_cDDT
    refine Finset.card_bij (fun x _ => x.down) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (heq x b).mp hx
    · intro x₁ _ x₂ _ h
      exact ext_ulift h
    · intro x hx
      refine ⟨ULift.up x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (heq (ULift.up x) b).mpr hx
  unfold x2210_12249_omega
  refine Finset.card_bij (fun b _ => b.down) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rwa [← hinner b]
  · intro b₁ _ b₂ _ h
    exact ext_ulift h
  · intro b hb
    refine ⟨ULift.up b, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [hinner]
    exact hb

-- counterexample: p = 17, n = 1, F = ULift (ZMod 17), c = ULift.up 4, a = 1, b = 4
theorem x2210_12249_thm2_4_ii_1_disproof : ¬ (∀ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = p ^ n) (c : F) (hc : c ^ 2 = -1) (hp1 : p % 4 = 1) (a b : ℤ) (hpab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : Even b) (hab : (a + b) ≡ 1 [ZMOD 4]) (hcase : p % 8 = 1 ∨ (p % 8 = 5 ∧ Even n)), (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) = ((p : ℚ) ^ n + (((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ)) : ℚ) + 5) / 8 ∧ (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) = (3 * (p : ℚ) ^ n - (((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ)) : ℚ) - 5) / 4 ∧ (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) = ((p : ℚ) ^ n + (((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ)) : ℚ) + 5) / 8 ∧ (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) ∧ x2210_12249_cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2) := by
  intro h
  have hsq : (4 : ZMod 17) * 4 = -1 := by decide
  have hcard : (Finset.univ.filter (fun b : ZMod 17 =>
      (Finset.univ.filter (fun x : ZMod 17 =>
        (x + 1) ^ ((17 ^ 1 + 1) / 2) - (4 : ZMod 17) * x ^ ((17 ^ 1 + 1) / 2) = b)).card = 0)).card = 2 := by
    decide
  have hre : ((⟨1, 4⟩ : GaussianInt) ^ 1 + (⟨1, -4⟩ : GaussianInt) ^ 1).re = 2 := by
    rw [pow_one, pow_one]
    simp
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h1 := (h 17 1 (by decide) (by decide) (by decide) (ULift (ZMod 17))
    (by simp) (ULift.up (4 : ZMod 17))
    (by rw [pow_two]; exact congrArg ULift.up hsq)
    (by decide) 1 4
    (by decide) ⟨2, by decide⟩ (by decide) (Or.inl (by decide))).1
  rw [x2210_12249_thm2_4_ii_1_aux1] at h1
  rw [hcard, hre] at h1
  norm_num at h1
end

-- forge:entry x2605_08603_prop3_4 kind=disproved origin=paper
section
/- Proposition 3.4 -/
/- Proposition 3.4 -/
-- counterexample: n = 9, ℱ = {{3, 4, 6, 7}, {3, 4, 6, 8}, {3, 4, 6, 9}, {3, 4, 7, 8}, {3, 4, 7, 9}, {1, 5, 6, 7}, {2, 5, 6, 7}, {1, 2, 4, 8}, {1, 2, 3, 9}}, P = {1, 2}, P' = {3, 4}
theorem x2605_08603_prop3_4_disproof :
    ¬ (∀ (n : ℕ) (hn : 9 ≤ n) (ℱ : Finset (Finset ℕ))
      (hℱ : ℱ ⊆ Finset.powersetCard 4 (Finset.Icc 1 n))
      (hint : Set.Intersecting (ℱ : Set (Finset ℕ)))
      (htau : 3 ≤ x2605_08603_tau ℱ)
      (h5 : ∀ F ∈ ℱ, 2 ≤ (F ∩ Finset.Icc 1 5).card)
      (P P' : Finset ℕ)
      (hP : P ∈ Finset.powersetCard 2 (Finset.Icc 1 5))
      (hP' : P' ∈ Finset.powersetCard 2 (Finset.Icc 1 5))
      (hdisj : P ∩ P' = ∅),
      (x2605_08603_slice ℱ P (Finset.Icc 1 5)).card +
      (x2605_08603_slice ℱ P' (Finset.Icc 1 5)).card +
      (x2605_08603_slice ℱ (Finset.Icc 1 5 \ P) (Finset.Icc 1 5)).card +
      (x2605_08603_slice ℱ (Finset.Icc 1 5 \ P') (Finset.Icc 1 5)).card ≤ 3 * (n - 6) ∧
      ((x2605_08603_slice ℱ P (Finset.Icc 1 5)).card +
       (x2605_08603_slice ℱ P' (Finset.Icc 1 5)).card +
       (x2605_08603_slice ℱ (Finset.Icc 1 5 \ P) (Finset.Icc 1 5)).card +
       (x2605_08603_slice ℱ (Finset.Icc 1 5 \ P') (Finset.Icc 1 5)).card = 3 * (n - 6) ↔
       ((x2605_08603_slice ℱ P (Finset.Icc 1 5)).card = 0 ∧
        (x2605_08603_slice ℱ P' (Finset.Icc 1 5)).card = 2 * n - 13) ∨
       ((x2605_08603_slice ℱ P' (Finset.Icc 1 5)).card = 0 ∧
        (x2605_08603_slice ℱ P (Finset.Icc 1 5)).card = 2 * n - 13))) := by
  intro h
  let ℱ : Finset (Finset ℕ) :=
    {{3, 4, 6, 7}, {3, 4, 6, 8}, {3, 4, 6, 9}, {3, 4, 7, 8}, {3, 4, 7, 9},
     {1, 5, 6, 7}, {2, 5, 6, 7}, {1, 2, 4, 8}, {1, 2, 3, 9}}
  let P : Finset ℕ := {1, 2}
  let P' : Finset ℕ := {3, 4}
  have hℱ_sub : ∀ F ∈ ℱ, F ⊆ Finset.Icc 1 9 ∧ F.card = 4 := by decide
  have hℱ : ℱ ⊆ Finset.powersetCard 4 (Finset.Icc 1 9) := by
    intro F hF
    rw [Finset.mem_powersetCard]
    exact hℱ_sub F hF
  have hint : Set.Intersecting (ℱ : Set (Finset ℕ)) := by
    have hdec : ∀ F ∈ ℱ, ∀ G ∈ ℱ, ¬ Disjoint F G := by decide
    intro F hF G hG
    exact hdec F hF G hG
  have htau : 3 ≤ x2605_08603_tau ℱ := by
    unfold x2605_08603_tau
    apply le_csInf
    · refine ⟨3, {1, 3, 5}, ?_, ?_⟩ <;> decide
    · rintro m ⟨T, rfl, hT⟩
      by_contra hlt
      have hcard : T.card ≤ 2 := by omega
      let T' : Finset ℕ := T ∩ Finset.Icc 1 9
      have hT'_card : T'.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hcard
      have hT'_sub : T' ⊆ Finset.Icc 1 9 := Finset.inter_subset_right
      have hT'_cov : ∀ F ∈ ℱ, (F ∩ T').Nonempty := by
        intro F hF
        obtain ⟨x, hx⟩ := hT F hF
        rw [Finset.mem_inter] at hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_inter.mpr ⟨hx.2, (hℱ_sub F hF).1 hx.1⟩⟩⟩
      have hno2 : ∀ a ∈ Finset.Icc 1 9, ∀ b ∈ Finset.Icc 1 9, ∃ F ∈ ℱ, a ∉ F ∧ b ∉ F := by
        decide
      interval_cases htc : T'.card
      · have hTe : T' = ∅ := Finset.card_eq_zero.mp htc
        have hmem : ({3, 4, 6, 7} : Finset ℕ) ∈ ℱ := by decide
        obtain ⟨x, hx⟩ := hT'_cov _ hmem
        simp [hTe] at hx
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp htc
        have ha_mem : a ∈ Finset.Icc 1 9 := hT'_sub (by simp [ha])
        obtain ⟨F, hF, haF, _⟩ := hno2 a ha_mem a ha_mem
        obtain ⟨x, hx⟩ := hT'_cov F hF
        rw [ha, Finset.mem_inter, Finset.mem_singleton] at hx
        exact haF (hx.2 ▸ hx.1)
      · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp htc
        have ha_mem : a ∈ Finset.Icc 1 9 := hT'_sub (by simp [hab])
        have hb_mem : b ∈ Finset.Icc 1 9 := hT'_sub (by simp [hab])
        obtain ⟨F, hF, haF, hbF⟩ := hno2 a ha_mem b hb_mem
        obtain ⟨x, hx⟩ := hT'_cov F hF
        rw [hab, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl
        · exact haF hx.1
        · exact hbF hx.1
  have h5 : ∀ F ∈ ℱ, 2 ≤ (F ∩ Finset.Icc 1 5).card := by decide
  have hP : P ∈ Finset.powersetCard 2 (Finset.Icc 1 5) := by
    rw [Finset.mem_powersetCard]; decide
  have hP' : P' ∈ Finset.powersetCard 2 (Finset.Icc 1 5) := by
    rw [Finset.mem_powersetCard]; decide
  have hdisj : P ∩ P' = ∅ := by decide
  have hspec := h 9 (by omega) ℱ hℱ hint htau h5 P P' hP hP' hdisj
  have hs1 : (x2605_08603_slice ℱ P (Finset.Icc 1 5)).card = 0 := by decide
  have hs2 : (x2605_08603_slice ℱ P' (Finset.Icc 1 5)).card = 5 := by decide
  have hs3 : (x2605_08603_slice ℱ (Finset.Icc 1 5 \ P) (Finset.Icc 1 5)).card = 0 := by decide
  have hs4 : (x2605_08603_slice ℱ (Finset.Icc 1 5 \ P') (Finset.Icc 1 5)).card = 0 := by decide
  have hiff := hspec.2
  rw [hs1, hs2, hs3, hs4] at hiff
  simp at hiff
end

-- forge:entry x2210_12249_thm2_5_ii kind=disproved origin=paper
section
/- Theorem 2.5 (ii) -/
/- Theorem 2.5 (ii) -/
-- counterexample: p = 7, n = 1, F = ULift (ZMod 7), c = 4
theorem x2210_12249_thm2_5_ii_disproof :
    ¬ (∀ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n)
      (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = p ^ n)
      (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
      (heta : quadraticChar F (-1) = -1) (h1mc : quadraticChar F (1 - c) = 1)
      (h1pc : quadraticChar F (1 + c) = -1),
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (3 * (p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) - 21) / 8 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n - (x2210_12249_ecTrace c : ℚ) + 1) / 4 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        (3 * (p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) + 19) / 8 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 →
        x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) := by
  have h7_prime : Nat.Prime 7 := by decide
  have h4_ne_0 : (4 : ZMod 7) ≠ 0 := by decide
  have h4_ne_1 : (4 : ZMod 7) ≠ 1 := by decide
  have h4_ne_m1 : (4 : ZMod 7) ≠ -1 := by decide
  have hm1_ne_0 : (-1 : ZMod 7) ≠ 0 := by decide
  have hm1_nsq : ∀ x : ZMod 7, (-1 : ZMod 7) ≠ x * x := by decide
  have h1mc_ne_0 : (1 - 4 : ZMod 7) ≠ 0 := by decide
  have h1mc_sq : (1 - 4 : ZMod 7) = 2 * 2 := by decide
  have h1pc_ne_0 : (1 + 4 : ZMod 7) ≠ 0 := by decide
  have h1pc_nsq : ∀ x : ZMod 7, (1 + 4 : ZMod 7) ≠ x * x := by decide
  have h_omega0_zmod :
      (Finset.univ.filter (fun b : ZMod 7 =>
        (Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - 4 * x ^ 4 = b)).card = 0)).card = 2 := by
    decide
  have h_omega2_zmod :
      (Finset.univ.filter (fun b : ZMod 7 =>
        (Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - 4 * x ^ 4 = b)).card = 2)).card = 2 := by
    decide
  intro h
  haveI : Fact (Nat.Prime 7) := ⟨h7_prime⟩
  have hm1_ne_0_u : (-1 : ULift (ZMod 7)) ≠ 0 :=
    fun hz => hm1_ne_0 (by simpa using congrArg ULift.down hz)
  have h1pc_ne_0_u : (1 + 4 : ULift (ZMod 7)) ≠ 0 :=
    fun hz => h1pc_ne_0 (by simpa using congrArg ULift.down hz)
  have h7 := h 7 1 h7_prime (by decide) (by decide)
    (ULift (ZMod 7))
    (by simp [Fintype.card_ulift, ZMod.card])
    (4 : ULift (ZMod 7))
    (fun h0 => h4_ne_0 (by simpa using congrArg ULift.down h0))
    (fun h1 => h4_ne_1 (by simpa using congrArg ULift.down h1))
    (fun hm1 => h4_ne_m1 (by simpa using congrArg ULift.down hm1))
    ((quadraticChar_dichotomy hm1_ne_0_u).resolve_left (fun h1 => by
      rcases (quadraticChar_one_iff_isSquare hm1_ne_0_u).mp h1 with ⟨r, hr⟩
      exact hm1_nsq r.down (by simpa using congrArg ULift.down hr)))
    ((quadraticChar_one_iff_isSquare
      (fun hz => h1mc_ne_0 (by simpa using congrArg ULift.down hz))).mpr
      ⟨2, ULift.ext (by simpa using h1mc_sq)⟩)
    ((quadraticChar_dichotomy h1pc_ne_0_u).resolve_left (fun h1 => by
      rcases (quadraticChar_one_iff_isSquare h1pc_ne_0_u).mp h1 with ⟨r, hr⟩
      exact h1pc_nsq r.down (by simpa using congrArg ULift.down hr)))
  have h0 := h7.1
  have h2 := h7.2.2.1
  have hcd : ∀ b : ULift (ZMod 7),
      x2210_12249_cDDT (fun x : ULift (ZMod 7) => x ^ 4) 4 1 b =
      (Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - 4 * x ^ 4 = b.down)).card := by
    intro b
    unfold x2210_12249_cDDT
    refine Finset.card_bij (fun x _ => x.down) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa using congrArg ULift.down hx
    · intro x₁ _ x₂ _ heq
      exact ULift.ext heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨ULift.up x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ULift.ext (by simpa using hx)
  have h_omega0 :
      x2210_12249_omega (fun x : ULift (ZMod 7) => x ^ ((7 ^ 1 + 1) / 2)) 4 0 = 2 := by
    have hpow : (7 ^ 1 + 1) / 2 = 4 := by norm_num
    rw [hpow]
    refine Eq.trans ?_ h_omega0_zmod
    unfold x2210_12249_omega
    refine Finset.card_bij (fun b _ => b.down) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← hcd b]
      exact hb
    · intro b₁ _ b₂ _ heq
      exact ULift.ext heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨ULift.up b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcd (ULift.up b)]
      exact hb
  have h_omega2 :
      x2210_12249_omega (fun x : ULift (ZMod 7) => x ^ ((7 ^ 1 + 1) / 2)) 4 2 = 2 := by
    have hpow : (7 ^ 1 + 1) / 2 = 4 := by norm_num
    rw [hpow]
    refine Eq.trans ?_ h_omega2_zmod
    unfold x2210_12249_omega
    refine Finset.card_bij (fun b _ => b.down) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← hcd b]
      exact hb
    · intro b₁ _ b₂ _ heq
      exact ULift.ext heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨ULift.up b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcd (ULift.up b)]
      exact hb
  rw [h_omega0] at h0
  rw [h_omega2] at h2
  linarith

end

-- forge:entry x2210_12249_thm2_5_iii kind=disproved origin=paper
section
/- Theorem 2.5 (iii) -/
/- Theorem 2.5 (iii) -/
-- counterexample: p = 7, n = 1, F = ULift (ZMod 7), c = 3
theorem x2210_12249_thm2_5_iii_disproof :
    ¬ (∀ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n)
      (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = p ^ n)
      (c : F) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
      (heta : quadraticChar F (-1) = -1)
      (h1mc : quadraticChar F (1 - c) = -1)
      (h1pc : quadraticChar F (1 + c) = 1),
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (3 * (p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) + 3 + 4 * (quadraticChar F 2 : ℚ)) / 8 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n - (x2210_12249_ecTrace c : ℚ) + 1) / 4 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        (3 * (p : ℚ) ^ n + (x2210_12249_ecTrace c : ℚ) - 5 - 4 * (quadraticChar F 2 : ℚ)) / 8 ∧
      ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 →
        x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) := by
  have h7_prime : Nat.Prime 7 := by decide
  have h3_ne_0 : (3 : ZMod 7) ≠ 0 := by decide
  have h3_ne_1 : (3 : ZMod 7) ≠ 1 := by decide
  have h3_ne_m1 : (3 : ZMod 7) ≠ -1 := by decide
  have hm1_nsq : ∀ x : ZMod 7, (-1 : ZMod 7) ≠ x * x := by decide
  have h1mc_nsq : ∀ x : ZMod 7, (1 - 3 : ZMod 7) ≠ x * x := by decide
  have h1pc_ne_0 : (1 + 3 : ZMod 7) ≠ 0 := by decide
  have h1pc_sq : (1 + 3 : ZMod 7) = 2 * 2 := by decide
  have h_omega_zmod :
      (Finset.univ.filter (fun b : ZMod 7 =>
        (Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - 3 * x ^ 4 = b)).card = 1)).card = 3 := by
    decide
  have h_ec_zmod :
      (Finset.univ.filter (fun xy : ZMod 7 × ZMod 7 =>
        xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - 3 ^ 2))).card = 7 := by
    decide
  intro h
  haveI : Fact (Nat.Prime 7) := ⟨h7_prime⟩
  have h7 := h 7 1 h7_prime (by decide) (by decide)
    (ULift (ZMod 7))
    (by simp [Fintype.card_ulift, ZMod.card])
    (3 : ULift (ZMod 7))
    (fun h0 => h3_ne_0 (by simpa using congrArg ULift.down h0))
    (fun h1 => h3_ne_1 (by simpa using congrArg ULift.down h1))
    (fun hm1 => h3_ne_m1 (by simpa using congrArg ULift.down hm1))
    (quadraticChar_neg_one_iff_not_isSquare.mpr fun ⟨r, hr⟩ =>
      hm1_nsq r.down (by simpa using congrArg ULift.down hr))
    (quadraticChar_neg_one_iff_not_isSquare.mpr fun ⟨r, hr⟩ =>
      h1mc_nsq r.down (by simpa using congrArg ULift.down hr))
    ((quadraticChar_one_iff_isSquare
      (fun hz => h1pc_ne_0 (by simpa using congrArg ULift.down hz))).mpr
      ⟨2, ULift.ext (by simpa using h1pc_sq)⟩)
  have h1 := h7.2.1
  have hcd : ∀ b : ULift (ZMod 7),
      x2210_12249_cDDT (fun x : ULift (ZMod 7) => x ^ 4) 3 1 b =
      (Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - 3 * x ^ 4 = b.down)).card := by
    intro b
    unfold x2210_12249_cDDT
    refine Finset.card_bij (fun x _ => x.down) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simpa using congrArg ULift.down hx
    · intro x₁ _ x₂ _ heq
      exact ULift.ext heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨ULift.up x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ULift.ext (by simpa using hx)
  have h_omega :
      x2210_12249_omega (fun x : ULift (ZMod 7) => x ^ ((7 ^ 1 + 1) / 2)) 3 1 = 3 := by
    have hpow : (7 ^ 1 + 1) / 2 = 4 := by norm_num
    rw [hpow, ← h_omega_zmod]
    unfold x2210_12249_omega
    refine Finset.card_bij (fun b _ => b.down) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← hcd b]
      exact hb
    · intro b₁ _ b₂ _ heq
      exact ULift.ext heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨ULift.up b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcd (ULift.up b)]
      exact hb
  have h_trace : x2210_12249_ecTrace (3 : ULift (ZMod 7)) = 0 := by
    unfold x2210_12249_ecTrace
    have hcard_eq : Fintype.card (ULift (ZMod 7)) = 7 := by
      simp [Fintype.card_ulift, ZMod.card]
    have hpts :
        (Finset.univ.filter (fun xy : ULift (ZMod 7) × ULift (ZMod 7) =>
          xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (3 : ULift (ZMod 7)) ^ 2))).card = 7 := by
      refine Eq.trans ?_ h_ec_zmod
      refine Finset.card_bij (fun p _ => (p.1.down, p.2.down)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa using congrArg ULift.down hp
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (ULift.ext (congrArg Prod.fst heq))
          (ULift.ext (congrArg Prod.snd heq))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(ULift.up p.1, ULift.up p.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ULift.ext (by simpa using hp)
    rw [hpts, hcard_eq]
    norm_num
  rw [h_omega, h_trace] at h1
  norm_num at h1

end

-- forge:entry x2111_11901_thm4_6 kind=disproved origin=paper
section
/- Theorem 4.6 -/
/- Theorem 4.6 -/
-- counterexample: p = 3, t = 1, s = 1, m = 4, F = GaloisField 3 4, K = ⊥, β = (g ^ 20 : F) where g generates Fˣ (so β^2 = -1), η = -2 * β⁻¹ = -β, α = ![β + 1, β - 1], v_i^2 = (α_i)⁻¹
theorem x2111_11901_thm4_6_disproof :
    ¬ (∀ (p t s m : ℕ) (hp : Nat.Prime p) (hp_odd : Odd p) (ht : 0 < t) (hs : 0 < s)
      (hm : 0 < m) (hm_even : 2 ∣ m) (hsm : s ∣ m / 2)
      (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = p ^ m)
      (K : Subfield F) (hK : Nat.card K = p ^ s)
      (β : F) (hβ0 : β ≠ 0) (hβK : β ∉ K)
      (η : F) (hη : η = -2 * β⁻¹)
      (α : Fin (p ^ s - 1) → F) (hα_inj : Function.Injective α)
      (hα_range : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a })
      (v : Fin (p ^ s - 1) → F) (hv : ∀ i : Fin (p ^ s - 1), v i ^ 2 = (α i)⁻¹),
      x2111_11901_tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η =
        x2111_11901_dualCode
          (x2111_11901_tgrsCode ((p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) η)) := by
  intro H
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 4
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hF : Fintype.card F = 3 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 4 (by omega)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) = -1 := by
    have : (2 : F) + 1 = 0 := by norm_num; exact h3
    exact eq_neg_of_add_eq_zero_left this
  have hneg2 : (-2 : F) = 1 := by rw [h2, neg_neg]
  have h1neneg1 : (1 : F) ≠ -1 := by
    intro h
    have h20 : (2 : F) = 0 := by
      calc (2 : F) = 1 + 1 := by norm_num
        _ = 1 + -1 := by rw [← h]
        _ = 0 := add_neg_cancel 1
    have h10 : (1 : F) = 0 := by
      calc (1 : F) = 3 - 2 := by norm_num
        _ = 0 - 0 := by rw [h3, h20]
        _ = 0 := sub_self 0
    exact one_ne_zero h10
  let K : Subfield F := ⊥
  let f : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  have hK_eq : f.fieldRange = K := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      fin_cases a
      · change f 0 ∈ K; rw [map_zero]; exact zero_mem K
      · change f 1 ∈ K; rw [map_one]; exact one_mem K
      · change f (1 + 1) ∈ K
        rw [map_add, map_one]
        exact add_mem (one_mem K) (one_mem K)
    · exact bot_le
  have hK_mem : ∀ x : F, x ∈ K ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x
    rw [← hK_eq]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · left; change f 0 = 0; exact map_zero f
      · right; left; change f 1 = 1; exact map_one f
      · right; right
        change f (1 + 1) = -1
        rw [map_add, map_one]
        calc (1 : F) + 1 = 2 := by norm_num
          _ = -1 := h2
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, map_zero f⟩
      · exact ⟨1, map_one f⟩
      · refine ⟨2, ?_⟩
        change f (1 + 1) = -1
        rw [map_add, map_one]
        calc (1 : F) + 1 = 2 := by norm_num
          _ = -1 := h2
  have hK : Nat.card K = 3 ^ 1 := by
    have hcard_range : Nat.card (Set.range f) = Nat.card (ZMod 3) :=
      Nat.card_congr (Equiv.ofInjective f f.injective).symm
    have hset : (K : Set F) = Set.range f := by
      rw [← hK_eq]; rfl
    rw [show Nat.card K = Nat.card (K : Set F) from rfl, hset, hcard_range, Nat.card_zmod]
    norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 80 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hF] at h1
    omega
  let β : F := ((g ^ 20 : Fˣ) : F)
  have hβ0 : β ≠ 0 := Units.ne_zero _
  have hβ2 : β ^ 2 = -1 := by
    have hsq : ((g ^ 40 : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, show 40 * 2 = 80 by omega, ← hord,
        pow_orderOf_eq_one, Units.val_one]
    have hne1 : ((g ^ 40 : Fˣ) : F) ≠ 1 := by
      intro h
      have h1 : (g ^ 40 : Fˣ) = 1 := Units.ext h
      have hdvd : orderOf g ∣ 40 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      omega
    have hval : ((g ^ 40 : Fˣ) : F) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hpow : β ^ 2 = ((g ^ 40 : Fˣ) : F) := by
      dsimp only [β]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    rw [hpow, hval]
  have hβK : β ∉ K := by
    rw [hK_mem]
    rintro (h | h | h)
    · exact hβ0 h
    · have : (-1 : F) = 1 := by rw [← hβ2, h, one_pow]
      exact h1neneg1 this.symm
    · have : (-1 : F) = 1 := by rw [← hβ2, h]; ring
      exact h1neneg1 this.symm
  have hsq_of_pow8 : ∀ u : Fˣ, u ^ 8 = 1 → ∃ w : F, w ^ 2 = (u : F)⁻¹ := by
    intro u hu8
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    have hk8 : g ^ (k * 8) = 1 := by
      rw [zpow_mul, hk, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, hu8]
    have hdvd : (orderOf g : ℤ) ∣ k * 8 := orderOf_dvd_iff_zpow_eq_one.mpr hk8
    rw [hord] at hdvd
    obtain ⟨r, hr⟩ := hdvd
    have hk_eq : k = 5 * r + 5 * r := by omega
    refine ⟨((g ^ (-(5 * r)) : Fˣ) : F), ?_⟩
    have hu_inv : u⁻¹ = g ^ (-(5 * r)) * g ^ (-(5 * r)) := by
      rw [← zpow_add, ← hk, hk_eq, ← zpow_neg]
      congr 1; omega
    have : ((g ^ (-(5 * r)) : Fˣ) : F) ^ 2 = ((u⁻¹ : Fˣ) : F) := by
      rw [sq, ← Units.val_mul, ← hu_inv]
    simpa [Units.val_inv_eq_inv_val] using this
  have hβp1_ne : β + 1 ≠ 0 := by
    intro h
    have : β = -1 := eq_neg_of_add_eq_zero_left h
    exact hβK ((hK_mem β).mpr (Or.inr (Or.inr this)))
  have hβm1_ne : β - 1 ≠ 0 := by
    intro h
    have : β = 1 := sub_eq_zero.mp h
    exact hβK ((hK_mem β).mpr (Or.inr (Or.inl this)))
  have hβp1_pow8 : (Units.mk0 (β + 1) hβp1_ne) ^ 8 = 1 := by
    apply Units.ext
    push_cast
    have hsq1 : (β + 1) ^ 2 = 2 * β := by
      linear_combination hβ2
    have h4 : (β + 1) ^ 4 = -1 := by
      calc (β + 1) ^ 4 = ((β + 1) ^ 2) ^ 2 := by ring
        _ = (2 * β) ^ 2 := by rw [hsq1]
        _ = (-1 * β) ^ 2 := by rw [h2]
        _ = β ^ 2 := by ring
        _ = -1 := hβ2
    calc (β + 1) ^ 8 = ((β + 1) ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  have hβm1_pow8 : (Units.mk0 (β - 1) hβm1_ne) ^ 8 = 1 := by
    apply Units.ext
    push_cast
    have hsq1 : (β - 1) ^ 2 = -2 * β := by
      linear_combination hβ2
    have h4 : (β - 1) ^ 4 = -1 := by
      calc (β - 1) ^ 4 = ((β - 1) ^ 2) ^ 2 := by ring
        _ = (-2 * β) ^ 2 := by rw [hsq1]
        _ = (1 * β) ^ 2 := by rw [hneg2]
        _ = β ^ 2 := by ring
        _ = -1 := hβ2
    calc (β - 1) ^ 8 = ((β - 1) ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h4]
      _ = 1 := by ring
  obtain ⟨v0, hv0⟩ := hsq_of_pow8 (Units.mk0 (β + 1) hβp1_ne) hβp1_pow8
  obtain ⟨v1, hv1⟩ := hsq_of_pow8 (Units.mk0 (β - 1) hβm1_ne) hβm1_pow8
  let α : Fin 2 → F := ![β + 1, β - 1]
  let v : Fin 2 → F := ![v0, v1]
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      change β + 1 = β - 1 at hij
      have : (1 : F) = -1 := by linear_combination hij
      exact h1neneg1 this
    · exfalso
      change β - 1 = β + 1 at hij
      have : (1 : F) = -1 := by linear_combination -hij
      exact h1neneg1 this
    · rfl
  have hα_range : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a } := by
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq, hK_mem]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, Or.inr (Or.inl rfl), one_ne_zero, rfl⟩
      · exact ⟨-1, Or.inr (Or.inr rfl), neg_ne_zero.mpr one_ne_zero, by
          change β - 1 = β + -1; ring⟩
    · rintro ⟨a, ha, ha0, rfl⟩
      rcases ha with rfl | rfl | rfl
      · exact absurd rfl ha0
      · exact ⟨0, rfl⟩
      · exact ⟨1, by change β - 1 = β + -1; ring⟩
  have hv : ∀ i : Fin 2, v i ^ 2 = (α i)⁻¹ := by
    intro i
    fin_cases i
    · exact hv0
    · exact hv1
  let η : F := -2 * β⁻¹
  have hη_val : η = -β := by
    have hβinv : β⁻¹ = -β := by
      apply inv_eq_of_mul_eq_one_right
      calc β * -β = -(β ^ 2) := by ring
        _ = -(-1) := by rw [hβ2]
        _ = 1 := neg_neg 1
    dsimp only [η]
    rw [hneg2, one_mul, hβinv]
  have hSD : x2111_11901_tgrsCode 1 α v 1 0 η =
      x2111_11901_dualCode (x2111_11901_tgrsCode 1 α v 1 0 η) :=
    H 3 1 1 4 (by decide) ⟨1, by omega⟩ (by omega) (by omega) (by omega)
      ⟨2, by omega⟩ ⟨2, by omega⟩ F hF K hK β hβ0 hβK η rfl α hα_inj hα_range v hv
  let c : Fin 2 → F :=
    fun j => v j * (∑ i : Fin 1, (1 : F) * α j ^ (i : ℕ) +
      (if hk : 0 < 1 then η * (1 : F) * α j ^ (1 - 1 + 1) else 0))
  have hc_mem : c ∈ x2111_11901_tgrsCode 1 α v 1 0 η :=
    ⟨fun _ => 1, rfl⟩
  have hc_dual : c ∈ x2111_11901_dualCode (x2111_11901_tgrsCode 1 α v 1 0 η) := by
    rw [← hSD]; exact hc_mem
  have hsum0 : ∑ j : Fin 2, c j * c j = 0 := hc_dual c hc_mem
  have hc0 : c 0 = v0 * -(β + 1) := by
    dsimp only [c]
    simp only [show (0 : ℕ) < 1 by omega, dite_true, Fin.sum_univ_one, Fin.val_zero, pow_zero,
      pow_one, one_mul, mul_one, Nat.sub_self, zero_add]
    change v0 * (1 + η * (β + 1)) = v0 * -(β + 1)
    rw [hη_val]
    congr 1
    linear_combination -hβ2 + h2
  have hc1 : c 1 = v1 * (β - 1) := by
    dsimp only [c]
    simp only [show (0 : ℕ) < 1 by omega, dite_true, Fin.sum_univ_one, Fin.val_zero, pow_zero,
      pow_one, one_mul, mul_one, Nat.sub_self, zero_add]
    change v1 * (1 + η * (β - 1)) = v1 * (β - 1)
    rw [hη_val]
    congr 1
    linear_combination -hβ2 + h2
  have hpair : ∑ j : Fin 2, c j * c j = c 0 * c 0 + c 1 * c 1 :=
    Fin.sum_univ_two _
  rw [hpair, hc0, hc1] at hsum0
  have hterm0 : v0 * -(β + 1) * (v0 * -(β + 1)) = β + 1 := by
    calc v0 * -(β + 1) * (v0 * -(β + 1)) = v0 ^ 2 * (β + 1) * (β + 1) := by ring
      _ = (β + 1)⁻¹ * (β + 1) * (β + 1) := by rw [hv0]; rfl
      _ = 1 * (β + 1) := by rw [inv_mul_cancel₀ hβp1_ne]
      _ = β + 1 := one_mul _
  have hterm1 : v1 * (β - 1) * (v1 * (β - 1)) = β - 1 := by
    calc v1 * (β - 1) * (v1 * (β - 1)) = v1 ^ 2 * (β - 1) * (β - 1) := by ring
      _ = (β - 1)⁻¹ * (β - 1) * (β - 1) := by rw [hv1]; rfl
      _ = 1 * (β - 1) := by rw [inv_mul_cancel₀ hβm1_ne]
      _ = β - 1 := one_mul _
  rw [hterm0, hterm1] at hsum0
  have h2β : (2 : F) * β = 0 := by linear_combination hsum0
  rw [h2, neg_one_mul, neg_eq_zero] at h2β
  exact hβ0 h2β
end

-- forge:entry x2603_04912_rem6_1_nondeg kind=disproved origin=paper
section
/- Remark after Theorem 6.1 -/
/- Remark after Theorem 6.1 -/
open Finset

-- counterexample: E₁ = {(0, 1), (0, 3), (1, 0), (1, 3), (2, 1), (2, 2), (3, 0), (3, 2), (4, 0), (4, 1)}, E₂ = {s((0, 0), (1, 2)), s((2, 3), (3, 1))} (gives E₁.card = 10 = zarankiewicz 5 4 2 2, E₂.card = 2, k = 12)
theorem x2603_04912_rem6_1_nondeg_disproof :
    ¬ (sSup { k : ℕ | ∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      x2603_04912_isAugGraph E₁ E₂ ∧
      E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧
      E₁.card + E₂.card = k } = 11) := by
  let E₁ : Finset (Fin 5 × Fin 4) :=
    {(0, 1), (0, 3), (1, 0), (1, 3), (2, 1), (2, 2), (3, 0), (3, 2), (4, 0), (4, 1)}
  let E₂ : Finset (Sym2 (Fin 5 × Fin 4)) :=
    {s((0, 0), (1, 2)), s((2, 3), (3, 1))}
  have hcard₁ : E₁.card = 10 := by dsimp only [E₁]; decide
  have hcard₂ : E₂.card = 2 := by dsimp only [E₂]; decide
  have hnotC4 : ¬ x2603_04912_hasC4 E₁ := by
    dsimp only [E₁, x2603_04912_hasC4]
    decide
  have hzar : SimpleGraph.zarankiewicz 5 4 2 2 = 10 := by
    apply le_antisymm
    · rw [x2603_04912_thm3_1_aux1]
      intro F hF
      have hsum_ch := x2603_04912_thm3_1_aux2 F hF
      have hcard_eq := (x2603_04912_thm3_1_aux3 F hF).1
      have hterm : ∀ d : ℕ, 2 * d ≤ d.choose 2 + 3 := by
        intro d
        rcases d with _ | _ | _ | _ | k
        · decide
        · decide
        · decide
        · decide
        · change 2 * (k + 4) ≤ (k + 4).choose 2 + 3
          rw [Nat.choose_two_right]
          have hmul : 2 * (2 * k + 5) ≤ (k + 4) * (k + 3) := by nlinarith
          have hsub : k + 4 - 1 = k + 3 := by omega
          rw [hsub]
          omega
      have hle : ∑ i : Fin 5, 2 * (Finset.univ.filter fun j : Fin 4 => (i, j) ∈ F).card ≤
          ∑ i : Fin 5, ((Finset.univ.filter fun j : Fin 4 => (i, j) ∈ F).card.choose 2 + 3) :=
        Finset.sum_le_sum (fun i _ => hterm _)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at hle
      have h42 : (4 : ℕ).choose 2 = 6 := by decide
      rw [h42] at hsum_ch
      omega
    · rw [← hcard₁]
      exact (x2603_04912_thm3_1_aux1 _).mp le_rfl E₁ hnotC4
  have haug : x2603_04912_isAugGraph E₁ E₂ := by
    refine ⟨hnotC4, ?_, ?_, ?_⟩
    · intro e he
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro e he c hc
      dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
      · simp only [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl <;> (dsimp only [E₁]; decide)
    · intro e₁ he₁ e₂ he₂ hne c hc₁ hc₂
      dsimp only [E₂] at he₁ he₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · simp only [Sym2.mem_iff] at hc₁ hc₂
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with h | h <;> exact absurd h (by decide)
      · exact hne rfl
  have hnondeg : ∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q := by
    intro i p j q h
    dsimp only [E₂] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
      (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;> decide
  have hnoGenC4 : ¬ x2603_04912_hasGenC4 E₁ E₂ := by
    rintro (h1 | ⟨i, k, j, l, _, _, he, hil, hkj⟩ |
      ⟨i, p, k, j, q, l, he, hki, hkp, hlj, hlq, hkl, hkj, hkq, hil, hpl, _⟩)
    · exact hnotC4 h1
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
      · exact absurd hil (by dsimp only [E₁, E₂]; decide)
      · exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · exact absurd hkj (by dsimp only [E₁, E₂]; decide)
      · exact absurd hil (by dsimp only [E₁, E₂]; decide)
    · dsimp only [E₂] at he
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq] at he
      rcases he with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) |
        (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
      · fin_cases l <;> fin_cases k <;>
        · first
          | exact hki rfl
          | exact hkp rfl
          | exact hlj rfl
          | exact hlq rfl
          | exact absurd hil (by dsimp only [E₁, E₂]; decide)
          | exact absurd hpl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkl (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkj (by dsimp only [E₁, E₂]; decide)
          | exact absurd hkq (by dsimp only [E₁, E₂]; decide)
  have hmem : 12 ∈ { k : ℕ | ∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      x2603_04912_isAugGraph E₁ E₂ ∧
      E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧
      E₁.card + E₂.card = k } :=
    ⟨E₁, E₂, haug, hcard₁.trans hzar.symm, hnondeg, hnoGenC4, by omega⟩
  have hbdd : BddAbove { k : ℕ | ∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      x2603_04912_isAugGraph E₁ E₂ ∧
      E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧
      E₁.card + E₂.card = k } := by
    refine ⟨Fintype.card (Fin 5 × Fin 4) + Fintype.card (Sym2 (Fin 5 × Fin 4)), ?_⟩
    rintro k ⟨F₁, F₂, _, _, _, _, rfl⟩
    exact Nat.add_le_add (Finset.card_le_univ F₁) (Finset.card_le_univ F₂)
  have h12 : 12 ≤ sSup { k : ℕ | ∃ (E₁ : Finset (Fin 5 × Fin 4)) (E₂ : Finset (Sym2 (Fin 5 × Fin 4))),
      x2603_04912_isAugGraph E₁ E₂ ∧
      E₁.card = SimpleGraph.zarankiewicz 5 4 2 2 ∧
      (∀ (i p : Fin 5) (j q : Fin 4), s((i, j), (p, q)) ∈ E₂ → i ≠ p ∧ j ≠ q) ∧
      ¬ x2603_04912_hasGenC4 E₁ E₂ ∧
      E₁.card + E₂.card = k } :=
    le_csSup hbdd hmem
  intro heq
  omega
end

-- forge:entry x2210_12249_thm2_4_i kind=disproved origin=paper
section
/- Theorem 2.4 (i) -/
/- Theorem 2.4 (i) -/
-- counterexample: p = 3, n = 2, F = ULift (QuadraticAlgebra (ZMod 3) (-1) 0), c = ULift.up ⟨0, 1⟩
theorem x2210_12249_thm2_4_i_disproof :
    ¬ (∀ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n)
      (hp_mod : p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n))
      (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hcard : Fintype.card F = p ^ n)
      (c : F) (hc : c ^ 2 = -1) (hn_even : Even n) (hp37 : p % 8 = 3 ∨ p % 8 = 7),
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) / 4 ∧
      (x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 →
        x2210_12249_omega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i = 0) ∧
      x2210_12249_cDiffUniformity (fun x : F => x ^ ((p ^ n + 1) / 2)) c = 2) := by
  have h3_prime : Nat.Prime 3 := by decide
  have h_irred : ∀ r : ZMod 3, r ^ 2 ≠ (-1 : ZMod 3) + 0 * r := by decide
  have h_omega_prod :
      (Finset.univ.filter (fun b : ZMod 3 × ZMod 3 =>
        (Finset.univ.filter (fun x : ZMod 3 × ZMod 3 =>
          let mul (u v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
            (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
          let pow5 (u : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
            mul (mul (mul (mul u u) u) u) u
          let x1 := pow5 (x.1 + 1, x.2)
          let x0 := mul (0, 1) (pow5 x)
          (x1.1 - x0.1, x1.2 - x0.2) = b)).card = 0)).card = 2 := by
    decide
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨h3_prime⟩
  haveI : Fact (∀ r : ZMod 3, r ^ 2 ≠ (-1 : ZMod 3) + 0 * r) := ⟨h_irred⟩
  letI : Fintype (QuadraticAlgebra (ZMod 3) (-1) 0) :=
    Fintype.ofEquiv (ZMod 3 × ZMod 3) (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm
  letI : DecidableEq (QuadraticAlgebra (ZMod 3) (-1) 0) :=
    Equiv.decidableEq (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0)
  let c0 : QuadraticAlgebra (ZMod 3) (-1) 0 := ⟨0, 1⟩
  have hc0_sq : c0 ^ 2 = -1 := by
    apply QuadraticAlgebra.ext <;>
      simp [c0, sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hcard_qa : Fintype.card (QuadraticAlgebra (ZMod 3) (-1) 0) = 9 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0)]
    simp [Fintype.card_prod, ZMod.card]
  have h3 := h 3 2 h3_prime (by decide) (by decide)
    (Or.inr ⟨by decide, ⟨1, rfl⟩⟩)
    (ULift (QuadraticAlgebra (ZMod 3) (-1) 0))
    (by simp [Fintype.card_ulift, hcard_qa])
    (ULift.up c0)
    (ULift.ext (by simpa using hc0_sq))
    ⟨1, rfl⟩
    (Or.inl (by decide))
  have h0 := h3.1
  let mul (u v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
    (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let pow5 (u : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
    mul (mul (mul (mul u u) u) u) u
  have hmul : ∀ u v : QuadraticAlgebra (ZMod 3) (-1) 0,
      ((u * v).re, (u * v).im) = mul (u.re, u.im) (v.re, v.im) := by
    intro u v
    apply Prod.ext <;> simp [mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  have hpow5 : ∀ u : QuadraticAlgebra (ZMod 3) (-1) 0,
      ((u ^ 5).re, (u ^ 5).im) = pow5 (u.re, u.im) := by
    intro u
    have h5 : u ^ 5 = u * u * u * u * u := by
      simp only [pow_succ, pow_zero, one_mul]
    rw [h5]
    change (((u * u * u * u) * u).re, ((u * u * u * u) * u).im) =
      mul (mul (mul (mul (u.re, u.im) (u.re, u.im)) (u.re, u.im)) (u.re, u.im)) (u.re, u.im)
    rw [hmul, hmul, hmul, hmul]
  have h_eval : ∀ x : QuadraticAlgebra (ZMod 3) (-1) 0,
      (((x + 1) ^ 5 - c0 * x ^ 5).re, ((x + 1) ^ 5 - c0 * x ^ 5).im) =
        ((pow5 (x.re + 1, x.im)).1 - (mul (0, 1) (pow5 (x.re, x.im))).1,
         (pow5 (x.re + 1, x.im)).2 - (mul (0, 1) (pow5 (x.re, x.im))).2) := by
    intro x
    have h1 : (((x + 1) ^ 5).re, ((x + 1) ^ 5).im) = pow5 (x.re + 1, x.im) := by
      rw [hpow5, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, add_zero]
    have h2 : ((c0 * x ^ 5).re, (c0 * x ^ 5).im) = mul (0, 1) (pow5 (x.re, x.im)) := by
      rw [hmul, hpow5]
    have ⟨h1re, h1im⟩ := Prod.mk.inj h1
    have ⟨h2re, h2im⟩ := Prod.mk.inj h2
    rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, h1re, h1im, h2re, h2im]
  have hcd : ∀ b : ULift (QuadraticAlgebra (ZMod 3) (-1) 0),
      x2210_12249_cDDT (fun x : ULift (QuadraticAlgebra (ZMod 3) (-1) 0) => x ^ 5)
        (ULift.up c0) 1 b =
      (Finset.univ.filter (fun x : ZMod 3 × ZMod 3 =>
        let x1 := pow5 (x.1 + 1, x.2)
        let x0 := mul (0, 1) (pow5 x)
        (x1.1 - x0.1, x1.2 - x0.2) = (b.down.re, b.down.im))).card := by
    intro b
    unfold x2210_12249_cDDT
    refine Finset.card_bij (fun x _ => (x.down.re, x.down.im)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hdown : (x.down + 1) ^ 5 - c0 * x.down ^ 5 = b.down := by
        simpa using congrArg ULift.down hx
      rw [← h_eval x.down, hdown]
    · intro x₁ _ x₂ _ heq
      apply ULift.ext
      exact QuadraticAlgebra.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨ULift.up ⟨x.1, x.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply ULift.ext
      have hev := h_eval ⟨x.1, x.2⟩
      have hpair :
          ((((⟨x.1, x.2⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) + 1) ^ 5 -
              c0 * (⟨x.1, x.2⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) ^ 5).re,
           (((⟨x.1, x.2⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) + 1) ^ 5 -
              c0 * (⟨x.1, x.2⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) ^ 5).im) =
          (b.down.re, b.down.im) := by
        simpa using hev.trans hx
      simpa using QuadraticAlgebra.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
  have h_omega :
      x2210_12249_omega (fun x : ULift (QuadraticAlgebra (ZMod 3) (-1) 0) =>
        x ^ ((3 ^ 2 + 1) / 2)) (ULift.up c0) 0 = 2 := by
    have hpow : (3 ^ 2 + 1) / 2 = 5 := by norm_num
    rw [hpow, ← h_omega_prod]
    unfold x2210_12249_omega
    refine Finset.card_bij (fun b _ => (b.down.re, b.down.im)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [← hcd b]
      exact hb
    · intro b₁ _ b₂ _ heq
      apply ULift.ext
      exact QuadraticAlgebra.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨ULift.up ⟨b.1, b.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcd (ULift.up ⟨b.1, b.2⟩)]
      exact hb
  rw [h_omega] at h0
  norm_num at h0

end

-- forge:entry x2107_11599_lem5 kind=disproved origin=paper
section
/- Lemma 5 -/
/- Lemma 5 -/
-- counterexample: q = 4, n = 1, m = 2, t' = 1, v = 0, dcoeff = 0, L₁ = 3, Z₁ = 2, π₁ = swap 0 1, π₂ = 1, p = ![1, 0], p₀ = 0, vvec = ![1], v₀ = 0, a = ![0, 0, 1], b = ![0, 1, 1], c = ![0, 1], d = ![0, 3], s = ![![0, 1, 2], ![1, 2, 3]], t = ![![0, 1, 2], ![3, 0, 1]]
theorem x2107_11599_lem5_disproof :
    ¬ (∀ (q : ℕ) (hq : 1 ≤ q) (n m t' v : ℕ) (hn : 1 ≤ n) (hvt : v < t') (htm : t' < m)
      (dcoeff : ℕ → ZMod 2) (L₁ Z₁ : ℕ)
      (hL₁ : L₁ = 2 ^ (m - 1) + ∑ α ∈ Finset.Icc (t' + 1) (m - 1), (dcoeff α).val * 2 ^ (α - 1) + 2 ^ v)
      (hZ₁ : Z₁ = 2 ^ (t' - 1) + 2 ^ v)
      (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n))
      (p : Fin m → ZMod 2) (p₀ : ZMod 2) (vvec : Fin n → ZMod q) (v₀ : ZMod q)
      (a b : Fin L₁ → ZMod 2) (c d : Fin (2 ^ n) → ZMod q)
      (ha : ∀ i : Fin L₁, a i = ∑ k : Fin (t' - 1), (x2107_11599_bit m i.1 (π₁ ⟨k.1, by omega⟩) : ZMod 2) * (x2107_11599_bit m i.1 (π₁ ⟨k.1 + 1, by omega⟩) : ZMod 2) + ∑ k : Fin m, p k * (x2107_11599_bit m i.1 k : ZMod 2) + p₀)
      (hb : ∀ i : Fin L₁, b i = a i + (x2107_11599_bit m i.1 (π₁ ⟨0, by omega⟩) : ZMod 2))
      (hc : ∀ g : Fin (2 ^ n), c g = ((q / 2 : ℕ) : ZMod q) * (∑ l : Fin (n - 1), (x2107_11599_bit n g.1 (π₂ ⟨l.1, by omega⟩) : ZMod q) * (x2107_11599_bit n g.1 (π₂ ⟨l.1 + 1, by omega⟩) : ZMod q)) + (∑ l : Fin n, vvec l * (x2107_11599_bit n g.1 l : ZMod q)) + v₀)
      (hd : ∀ g : Fin (2 ^ n), d g = c g + ((q / 2 : ℕ) : ZMod q) * (x2107_11599_bit n g.1 (π₂ ⟨0, by omega⟩) : ZMod q))
      (hab : x2107_11599_isZCP L₁ Z₁ (fun i => x2107_11599_xiPow 2 (a i)) (fun i => x2107_11599_xiPow 2 (b i)))
      (hcd : x2107_11599_isZCP (2 ^ n) (2 ^ n) (fun g => x2107_11599_xiPow q (c g)) (fun g => x2107_11599_xiPow q (d g)))
      (s t : Fin (2 ^ n) → Fin L₁ → ZMod q)
      (hs : ∀ g i, s g i = ((q / 2 : ℕ) : ZMod q) * (∑ l : Fin (n - 1), (x2107_11599_bit n g.1 (π₂ ⟨l.1, by omega⟩) : ZMod q) * (x2107_11599_bit n g.1 (π₂ ⟨l.1 + 1, by omega⟩) : ZMod q)) + (∑ l : Fin n, ((1 : ℤ) - 2 * (x2107_11599_bit m i.1 (π₁ ⟨0, by omega⟩) : ℤ) : ZMod q) * vvec l * (x2107_11599_bit n g.1 l : ZMod q)) + ((q / 2 : ℕ) : ZMod q) * (x2107_11599_bit n g.1 (π₂ ⟨n - 1, by omega⟩) : ZMod q) * (x2107_11599_bit m i.1 (π₁ ⟨0, by omega⟩) : ZMod q) + ((q / 2 : ℕ) : ZMod q) * (∑ k : Fin (t' - 1), (x2107_11599_bit m i.1 (π₁ ⟨k.1, by omega⟩) : ZMod q) * (x2107_11599_bit m i.1 (π₁ ⟨k.1 + 1, by omega⟩) : ZMod q)) + (((q / 2 : ℕ) : ZMod q) * (n : ZMod q) - 2 * v₀ - ∑ l : Fin n, vvec l) * (x2107_11599_bit m i.1 (π₁ ⟨0, by omega⟩) : ZMod q) + (∑ k : Fin m, ((q / 2 : ℕ) : ZMod q) * ((p k).val : ZMod q) * (x2107_11599_bit m i.1 k : ZMod q)) + ((q / 2 : ℕ) : ZMod q) * (p₀.val : ZMod q))
      (ht : ∀ g i, t g i = s g i + ((q / 2 : ℕ) : ZMod q) * (x2107_11599_bit n g.1 (π₂ ⟨0, by omega⟩) : ZMod q)),
      x2107_11599_isZCAP (2 ^ n) L₁ (2 ^ n) Z₁ (fun g i => x2107_11599_xiPow q (s g i)) (fun g i => x2107_11599_xiPow q (t g i))) := by
  intro H
  have hxi2_0 : x2107_11599_xiPow 2 0 = 1 := by
    unfold x2107_11599_xiPow
    simp
  have hxi2_1 : x2107_11599_xiPow 2 1 = -1 := by
    unfold x2107_11599_xiPow
    have hval : (1 : ZMod 2).val = 1 := by decide
    rw [hval]
    push_cast
    have harg : 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  have hxi4_0 : x2107_11599_xiPow 4 0 = 1 := by
    unfold x2107_11599_xiPow
    simp
  have hxi4_1 : x2107_11599_xiPow 4 1 = Complex.I := by
    unfold x2107_11599_xiPow
    have hval : (1 : ZMod 4).val = 1 := by decide
    rw [hval]
    push_cast
    have harg : 2 * (Real.pi : ℂ) * Complex.I * 1 / 4 = (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hxi4_2 : x2107_11599_xiPow 4 2 = -1 := by
    unfold x2107_11599_xiPow
    have hval : (2 : ZMod 4).val = 2 := by decide
    rw [hval]
    push_cast
    have harg : 2 * (Real.pi : ℂ) * Complex.I * 2 / 4 = (Real.pi : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  have hxi4_3 : x2107_11599_xiPow 4 3 = -Complex.I := by
    unfold x2107_11599_xiPow
    have hval : (3 : ZMod 4).val = 3 := by decide
    rw [hval]
    push_cast
    have harg : 2 * (Real.pi : ℂ) * Complex.I * 3 / 4 =
        (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  let dcoeff : ℕ → ZMod 2 := fun _ => 0
  let π₁ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let π₂ : Equiv.Perm (Fin 1) := Equiv.refl (Fin 1)
  let p : Fin 2 → ZMod 2 := ![1, 0]
  let p₀ : ZMod 2 := 0
  let vvec : Fin 1 → ZMod 4 := ![1]
  let v₀ : ZMod 4 := 0
  let a : Fin 3 → ZMod 2 := ![0, 0, 1]
  let b : Fin 3 → ZMod 2 := ![0, 1, 1]
  let c : Fin 2 → ZMod 4 := ![0, 1]
  let d : Fin 2 → ZMod 4 := ![0, 3]
  let s : Fin 2 → Fin 3 → ZMod 4 := ![![0, 1, 2], ![1, 2, 3]]
  let t : Fin 2 → Fin 3 → ZMod 4 := ![![0, 1, 2], ![3, 0, 1]]
  have hA : (fun i : Fin 3 => x2107_11599_xiPow 2 (a i)) =
      fun i => match i.1 with | 0 => 1 | 1 => 1 | _ => -1 := by
    ext i; fin_cases i <;> simp [a, hxi2_0, hxi2_1]
  have hB : (fun i : Fin 3 => x2107_11599_xiPow 2 (b i)) =
      fun i => match i.1 with | 0 => 1 | 1 => -1 | _ => -1 := by
    ext i; fin_cases i <;> simp [b, hxi2_0, hxi2_1]
  have hC : (fun g : Fin 2 => x2107_11599_xiPow 4 (c g)) =
      fun g => match g.1 with | 0 => 1 | _ => Complex.I := by
    ext g; fin_cases g <;> simp [c, hxi4_0, hxi4_1]
  have hD : (fun g : Fin 2 => x2107_11599_xiPow 4 (d g)) =
      fun g => match g.1 with | 0 => 1 | _ => -Complex.I := by
    ext g; fin_cases g <;> simp [d, hxi4_0, hxi4_3]
  have hS : (fun g : Fin 2 => fun i : Fin 3 => x2107_11599_xiPow 4 (s g i)) =
      fun g i => match g.1, i.1 with
        | 0, 0 => 1 | 0, 1 => Complex.I | 0, _ => -1
        | _, 0 => Complex.I | _, 1 => -1 | _, _ => -Complex.I := by
    ext g i; fin_cases g <;> fin_cases i <;> simp [s, hxi4_0, hxi4_1, hxi4_2, hxi4_3]
  have hT : (fun g : Fin 2 => fun i : Fin 3 => x2107_11599_xiPow 4 (t g i)) =
      fun g i => match g.1, i.1 with
        | 0, 0 => 1 | 0, 1 => Complex.I | 0, _ => -1
        | _, 0 => -Complex.I | _, 1 => 1 | _, _ => Complex.I := by
    ext g i; fin_cases g <;> fin_cases i <;> simp [t, hxi4_0, hxi4_1, hxi4_2, hxi4_3]
  have hL₁ : (3 : ℕ) = 2 ^ (2 - 1) + ∑ α ∈ Finset.Icc (1 + 1) (2 - 1), (dcoeff α).val * 2 ^ (α - 1) + 2 ^ 0 := by
    simp
  have hZ₁ : (2 : ℕ) = 2 ^ (1 - 1) + 2 ^ 0 := by norm_num
  have ha : ∀ i : Fin 3, a i =
      ∑ k : Fin (1 - 1), (x2107_11599_bit 2 i.1 (π₁ ⟨k.1, by omega⟩) : ZMod 2) *
        (x2107_11599_bit 2 i.1 (π₁ ⟨k.1 + 1, by omega⟩) : ZMod 2) +
      ∑ k : Fin 2, p k * (x2107_11599_bit 2 i.1 k : ZMod 2) + p₀ := by
    intro i
    fin_cases i <;> decide
  have hb : ∀ i : Fin 3, b i = a i + (x2107_11599_bit 2 i.1 (π₁ ⟨0, by omega⟩) : ZMod 2) := by
    intro i
    fin_cases i <;> decide
  have hc : ∀ g : Fin (2 ^ 1), c g =
      ((4 / 2 : ℕ) : ZMod 4) * (∑ l : Fin (1 - 1),
        (x2107_11599_bit 1 g.1 (π₂ ⟨l.1, by omega⟩) : ZMod 4) *
        (x2107_11599_bit 1 g.1 (π₂ ⟨l.1 + 1, by omega⟩) : ZMod 4)) +
      (∑ l : Fin 1, vvec l * (x2107_11599_bit 1 g.1 l : ZMod 4)) + v₀ := by
    intro g
    fin_cases g <;> decide
  have hd : ∀ g : Fin (2 ^ 1), d g =
      c g + ((4 / 2 : ℕ) : ZMod 4) * (x2107_11599_bit 1 g.1 (π₂ ⟨0, by omega⟩) : ZMod 4) := by
    intro g
    fin_cases g <;> decide
  have hab : x2107_11599_isZCP 3 2 (fun i => x2107_11599_xiPow 2 (a i)) (fun i => x2107_11599_xiPow 2 (b i)) := by
    rw [hA, hB]
    refine ⟨by omega, ?_, ?_⟩
    · rw [x2107_11599_accf1, if_pos (by omega), x2107_11599_accf1, if_pos (by omega)]
      simp [Fin.sum_univ_three]
      norm_num
    · intro u hul huu hne
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · rw [x2107_11599_accf1, if_pos (by omega), x2107_11599_accf1, if_pos (by omega)]
        simp [Fin.sum_univ_three]
      · rw [x2107_11599_accf1, if_neg (by omega), if_pos (by omega),
            x2107_11599_accf1, if_neg (by omega), if_pos (by omega)]
        simp [Fin.sum_univ_three]
  have hcd : x2107_11599_isZCP (2 ^ 1) (2 ^ 1) (fun g => x2107_11599_xiPow 4 (c g)) (fun g => x2107_11599_xiPow 4 (d g)) := by
    change x2107_11599_isZCP 2 2 (fun g : Fin 2 => x2107_11599_xiPow 4 (c g)) (fun g : Fin 2 => x2107_11599_xiPow 4 (d g))
    rw [hC, hD]
    refine ⟨by omega, ?_, ?_⟩
    · rw [x2107_11599_accf1, if_pos (by omega), x2107_11599_accf1, if_pos (by omega)]
      simp [Fin.sum_univ_two]
      norm_num
    · intro u hul huu hne
      have hu : u = 1 ∨ u = -1 := by omega
      rcases hu with rfl | rfl
      · rw [x2107_11599_accf1, if_pos (by omega), x2107_11599_accf1, if_pos (by omega)]
        simp
      · rw [x2107_11599_accf1, if_neg (by omega), if_pos (by omega),
            x2107_11599_accf1, if_neg (by omega), if_pos (by omega)]
        simp
  have hs : ∀ g i, s g i =
      ((4 / 2 : ℕ) : ZMod 4) * (∑ l : Fin (1 - 1),
        (x2107_11599_bit 1 g.1 (π₂ ⟨l.1, by omega⟩) : ZMod 4) *
        (x2107_11599_bit 1 g.1 (π₂ ⟨l.1 + 1, by omega⟩) : ZMod 4)) +
      (∑ l : Fin 1, ((1 : ℤ) - 2 * (x2107_11599_bit 2 i.1 (π₁ ⟨0, by omega⟩) : ℤ) : ZMod 4) *
        vvec l * (x2107_11599_bit 1 g.1 l : ZMod 4)) +
      ((4 / 2 : ℕ) : ZMod 4) * (x2107_11599_bit 1 g.1 (π₂ ⟨1 - 1, by omega⟩) : ZMod 4) *
        (x2107_11599_bit 2 i.1 (π₁ ⟨0, by omega⟩) : ZMod 4) +
      ((4 / 2 : ℕ) : ZMod 4) * (∑ k : Fin (1 - 1),
        (x2107_11599_bit 2 i.1 (π₁ ⟨k.1, by omega⟩) : ZMod 4) *
        (x2107_11599_bit 2 i.1 (π₁ ⟨k.1 + 1, by omega⟩) : ZMod 4)) +
      (((4 / 2 : ℕ) : ZMod 4) * (1 : ZMod 4) - 2 * v₀ - ∑ l : Fin 1, vvec l) *
        (x2107_11599_bit 2 i.1 (π₁ ⟨0, by omega⟩) : ZMod 4) +
      (∑ k : Fin 2, ((4 / 2 : ℕ) : ZMod 4) * ((p k).val : ZMod 4) * (x2107_11599_bit 2 i.1 k : ZMod 4)) +
      ((4 / 2 : ℕ) : ZMod 4) * (p₀.val : ZMod 4) := by
    intro g i
    fin_cases g <;> fin_cases i <;> decide
  have ht : ∀ g i, t g i =
      s g i + ((4 / 2 : ℕ) : ZMod 4) * (x2107_11599_bit 1 g.1 (π₂ ⟨0, by omega⟩) : ZMod 4) := by
    intro g i
    fin_cases g <;> fin_cases i <;> decide
  have hzcap := H 4 (by omega) 1 2 1 0 (by omega) (by omega) (by omega) dcoeff 3 2 hL₁ hZ₁
    π₁ π₂ p p₀ vvec v₀ a b c d ha hb hc hd hab hcd s t hs ht
  rcases hzcap with ⟨_, _, _, hzero⟩
  have h01 := hzero 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  change x2107_11599_accf2 2 3 (fun g : Fin 2 => fun i : Fin 3 => x2107_11599_xiPow 4 (s g i))
      (fun g : Fin 2 => fun i : Fin 3 => x2107_11599_xiPow 4 (s g i)) 0 1 +
    x2107_11599_accf2 2 3 (fun g : Fin 2 => fun i : Fin 3 => x2107_11599_xiPow 4 (t g i))
      (fun g : Fin 2 => fun i : Fin 3 => x2107_11599_xiPow 4 (t g i)) 0 1 = 0 at h01
  rw [hS, hT, x2107_11599_accf2, if_pos (by omega), x2107_11599_accf2, if_pos (by omega)] at h01
  simp [Fin.sum_univ_two, Fin.sum_univ_three] at h01
end

end Mathlib2
