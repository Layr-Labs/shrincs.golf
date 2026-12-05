import ShrincsGolfCandidate.RhoB2.PairTables

/-!
# RHO-B2 · leaf-configuration counts and the trivial (clamp) bounds

* `opA_iter_dlt`, `opB_iter_dlt2`: closed forms of the free-visitor operators on point masses
  (binomial / multinomial);
* `count_hit1`, `count_hit2`: `#{p : Fin n → LR | hits = v} = cfg1 n v · |C|^n` and the two-leaf
  version with `cfg2`;
* `locf_le_total`, `locf2_le_total`, `locJ_le_total`, `locF_le_total`: every local count is at most
  its number of configurations, so a table entry clamped to `2^K` (probability `1`) is always sound:
  the clamps `f, v > 3`, `f2, v > 4`, `J, v1 + v2 > 4`, `F3, v + x > 3` are one-sided.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

def dlt (v : ℕ) : ℕ → ℚ := fun c => if c = v then 1 else 0
def dlt2 (v x : ℕ) : ℕ → ℕ → ℚ := fun c1 c2 => if c1 = v ∧ c2 = x then 1 else 0

theorem opA_iter_dlt_lt (a b : ℚ) (v : ℕ) : ∀ (n c : ℕ), v < c → (opA a b)^[n] (dlt v) c = 0
  | 0, c, h => by simp only [Function.iterate_zero, id, dlt]; rw [if_neg (by omega)]
  | n + 1, c, h => by
    rw [Function.iterate_succ_apply']
    simp only [opA]
    rw [opA_iter_dlt_lt a b v n c h, opA_iter_dlt_lt a b v n (c + 1) (by omega)]
    ring

theorem opA_iter_dlt (a b : ℚ) : ∀ (n c k : ℕ),
    (opA a b)^[n] (dlt (c + k)) c = (n.choose k : ℚ) * a ^ (n - k) * b ^ k
  | 0, c, k => by
    simp only [Function.iterate_zero, id, dlt]
    rcases k with _ | k
    · simp
    · rw [if_neg (by omega)]; simp
  | n + 1, c, k => by
    rw [Function.iterate_succ_apply']
    simp only [opA]
    rw [opA_iter_dlt a b n c k]
    rcases k with _ | k'
    · rw [opA_iter_dlt_lt a b (c + 0) n (c + 1) (by omega)]
      simp; ring
    · rw [show c + (k' + 1) = (c + 1) + k' by omega, opA_iter_dlt a b n (c + 1) k']
      rw [Nat.choose_succ_succ, show n + 1 - (k' + 1) = n - k' by omega]
      push_cast
      rcases Nat.lt_or_ge n (k' + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; simp; ring
      · rw [show n - k' = (n - (k' + 1)) + 1 by omega]; ring

theorem opB_iter_dlt2_lt (a b1 b2 : ℚ) (v x : ℕ) : ∀ (n c1 c2 : ℕ), (v < c1 ∨ x < c2) →
    (opB a b1 b2)^[n] (dlt2 v x) c1 c2 = 0
  | 0, c1, c2, h => by
    simp only [Function.iterate_zero, id, dlt2]; rw [if_neg (by omega)]
  | n + 1, c1, c2, h => by
    rw [Function.iterate_succ_apply']
    simp only [opB]
    rw [opB_iter_dlt2_lt a b1 b2 v x n c1 c2 h, opB_iter_dlt2_lt a b1 b2 v x n (c1 + 1) c2 (by omega),
      opB_iter_dlt2_lt a b1 b2 v x n c1 (c2 + 1) (by omega)]
    ring

/-- Multinomial Pascal: `C(n+1,i+1) C(n-i,j+1) = C(n,i+1) C(n-i-1,j+1) + C(n,i) C(n-i,j+1) + C(n,i+1) C(n-i-1,j)`. -/
theorem multinomial_pascal (n i j : ℕ) :
    (n + 1).choose (i + 1) * (n - i).choose (j + 1) =
      n.choose (i + 1) * (n - i - 1).choose (j + 1) + n.choose i * (n - i).choose (j + 1) +
        n.choose (i + 1) * (n - i - 1).choose j := by
  rw [Nat.choose_succ_succ]
  rcases Nat.lt_or_ge n (i + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; ring
  · obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.choose_succ_succ]; ring

theorem opB_iter_dlt2 (a b1 b2 : ℚ) : ∀ (n c1 c2 k1 k2 : ℕ),
    (opB a b1 b2)^[n] (dlt2 (c1 + k1) (c2 + k2)) c1 c2 =
      (n.choose k1 : ℚ) * ((n - k1).choose k2 : ℚ) * a ^ (n - k1 - k2) * b1 ^ k1 * b2 ^ k2
  | 0, c1, c2, k1, k2 => by
    simp only [Function.iterate_zero, id, dlt2]
    rcases k1 with _ | k1 <;> rcases k2 with _ | k2
    · simp
    · rw [if_neg (by omega)]; simp
    · rw [if_neg (by omega)]; simp
    · rw [if_neg (by omega)]; simp
  | n + 1, c1, c2, k1, k2 => by
    rw [Function.iterate_succ_apply']
    simp only [opB]
    rw [opB_iter_dlt2 a b1 b2 n c1 c2 k1 k2]
    rcases k1 with _ | k1' <;> rcases k2 with _ | k2'
    · rw [opB_iter_dlt2_lt a b1 b2 (c1 + 0) (c2 + 0) n (c1 + 1) c2 (by omega),
        opB_iter_dlt2_lt a b1 b2 (c1 + 0) (c2 + 0) n c1 (c2 + 1) (by omega)]
      simp; ring
    · rw [opB_iter_dlt2_lt a b1 b2 (c1 + 0) (c2 + (k2' + 1)) n (c1 + 1) c2 (by omega),
        show c2 + (k2' + 1) = (c2 + 1) + k2' by omega, opB_iter_dlt2 a b1 b2 n c1 (c2 + 1) 0 k2']
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, pow_zero, mul_one, mul_zero,
        add_zero]
      rw [Nat.choose_succ_succ, show n + 1 - (k2' + 1) = n - k2' by omega]
      push_cast
      rcases Nat.lt_or_ge n (k2' + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; simp; ring
      · rw [show n - k2' = (n - (k2' + 1)) + 1 by omega]; ring
    · rw [opB_iter_dlt2_lt a b1 b2 (c1 + (k1' + 1)) (c2 + 0) n c1 (c2 + 1) (by omega),
        show c1 + (k1' + 1) = (c1 + 1) + k1' by omega, opB_iter_dlt2 a b1 b2 n (c1 + 1) c2 k1' 0]
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one, pow_zero, mul_zero, add_zero]
      rw [Nat.choose_succ_succ, show n + 1 - (k1' + 1) = n - k1' by omega]
      push_cast
      rcases Nat.lt_or_ge n (k1' + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; simp; ring
      · rw [show n - k1' = (n - (k1' + 1)) + 1 by omega]; ring
    · have t1 : (opB a b1 b2)^[n] (dlt2 (c1 + (k1' + 1)) (c2 + (k2' + 1))) (c1 + 1) c2 =
          (n.choose k1' : ℚ) * ((n - k1').choose (k2' + 1) : ℚ) * a ^ (n - k1' - (k2' + 1)) * b1 ^ k1' *
            b2 ^ (k2' + 1) := by
        have := opB_iter_dlt2 a b1 b2 n (c1 + 1) c2 k1' (k2' + 1)
        rwa [show c1 + 1 + k1' = c1 + (k1' + 1) by omega] at this
      have t2 : (opB a b1 b2)^[n] (dlt2 (c1 + (k1' + 1)) (c2 + (k2' + 1))) c1 (c2 + 1) =
          (n.choose (k1' + 1) : ℚ) * ((n - (k1' + 1)).choose k2' : ℚ) * a ^ (n - (k1' + 1) - k2') *
            b1 ^ (k1' + 1) * b2 ^ k2' := by
        have := opB_iter_dlt2 a b1 b2 n c1 (c2 + 1) (k1' + 1) k2'
        rwa [show c2 + 1 + k2' = c2 + (k2' + 1) by omega] at this
      rw [t1, t2]
      have hp := multinomial_pascal n k1' k2'
      have hp' : (((n + 1).choose (k1' + 1) : ℕ) : ℚ) * (((n - k1').choose (k2' + 1) : ℕ) : ℚ) =
          ((n.choose (k1' + 1) : ℕ) : ℚ) * (((n - k1' - 1).choose (k2' + 1) : ℕ) : ℚ) +
            ((n.choose k1' : ℕ) : ℚ) * (((n - k1').choose (k2' + 1) : ℕ) : ℚ) +
            ((n.choose (k1' + 1) : ℕ) : ℚ) * (((n - k1' - 1).choose k2' : ℕ) : ℚ) := by
        exact_mod_cast hp
      obtain ⟨E, hE⟩ : ∃ E, E = n - k1' - 1 - k2' := ⟨_, rfl⟩
      have x1 : n - (k1' + 1) - (k2' + 1) = E - 1 := by omega
      have x3 : n - (k1' + 1) - k2' = E := by omega
      have x2 : n - k1' - (k2' + 1) = E := by omega
      have x4 : n + 1 - (k1' + 1) - (k2' + 1) = E := by omega
      have x5 : n - (k1' + 1) = n - k1' - 1 := by omega
      have x6 : n + 1 - (k1' + 1) = n - k1' := by omega
      rw [x1, x3, x2, x4, x5, x6]
      rcases Nat.eq_zero_or_pos E with hE0 | hEpos
      · have hz : (n - k1' - 1).choose (k2' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz] at hp' ⊢
        rw [hE0, hp']
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, pow_zero]
        ring
      · obtain ⟨F, rfl⟩ : ∃ F, E = F + 1 := ⟨E - 1, by omega⟩
        rw [Nat.add_sub_cancel, hp']
        ring

section Counts

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

theorem count_hit1 (n : ℕ) (ℓ : Fin 64) (v : ℕ) :
    (∑ p : Fin n → LR C, if hitL p ℓ = v then (1 : ℚ) else 0) =
      (cfg1 n v : ℚ) * (Fintype.card C : ℚ) ^ n := by
  have h := sum_free1 (ι := Fin n) (C := C) ℓ (dlt v) 0
  rw [Fintype.card_fin] at h
  have e : ∀ p : Fin n → LR C, dlt v (0 + hitL p ℓ) = if hitL p ℓ = v then (1 : ℚ) else 0 := by
    intro p; simp [dlt]
  simp_rw [e] at h
  rw [h]
  unfold op1
  have := opA_iter_dlt 63 1 n 0 v
  rw [zero_add] at this
  rw [this]
  unfold cfg1; push_cast; ring

theorem count_hit2 (n : ℕ) (ℓ1 ℓ2 : Fin 64) (hne : ℓ1 ≠ ℓ2) (a b : ℕ) :
    (∑ p : Fin n → LR C, if hitL p ℓ1 = a ∧ hitL p ℓ2 = b then (1 : ℚ) else 0) =
      (cfg2 n a b : ℚ) * (Fintype.card C : ℚ) ^ n := by
  have h := sum_free2 (ι := Fin n) (C := C) ℓ1 ℓ2 hne (dlt2 a b) 0 0
  rw [Fintype.card_fin] at h
  have e : ∀ p : Fin n → LR C, dlt2 a b (0 + hitL p ℓ1) (0 + hitL p ℓ2) =
      if hitL p ℓ1 = a ∧ hitL p ℓ2 = b then (1 : ℚ) else 0 := by
    intro p; simp [dlt2]
  simp_rw [e] at h
  rw [h]
  unfold op2
  have := opB_iter_dlt2 62 1 1 n 0 0 a b
  rw [zero_add, zero_add] at this
  rw [this]
  unfold cfg2; push_cast; ring

theorem locf_le_total (n : ℕ) (ℓ : Fin 64) (v : ℕ) :
    locf dig n ℓ v ≤ cfg1 n v * Fintype.card C ^ (n + 1) := by
  have h : (locf dig n ℓ v : ℚ) ≤ (cfg1 n v : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) := by
    unfold locf
    push_cast
    rw [Fintype.sum_prod_type]
    calc (∑ e : C, ∑ p : Fin n → LR C, if hitL p ℓ = v ∧ covAll dig (ℓ, e) p then (1 : ℚ) else 0)
        ≤ ∑ _e : C, ∑ p : Fin n → LR C, if hitL p ℓ = v then (1 : ℚ) else 0 := by
          apply Finset.sum_le_sum; intro e _; apply Finset.sum_le_sum; intro p _
          split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 | norm_num
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count_hit1, pow_succ]; ring
  exact_mod_cast h

theorem locf2_le_total (n : ℕ) (ℓ : Fin 64) (v : ℕ) :
    locf2 dig n ℓ v ≤ cfg1 n v * Fintype.card C ^ (n + 2) := by
  have h : (locf2 dig n ℓ v : ℚ) ≤ (cfg1 n v : ℚ) * (Fintype.card C : ℚ) ^ (n + 2) := by
    unfold locf2 locJ
    push_cast
    rw [Fintype.sum_prod_type]
    calc (∑ e1 : C, ∑ y : C × (Fin n → LR C),
          if hitL y.2 ℓ = v ∧ hitL y.2 ℓ = v ∧ covAll dig (ℓ, e1) y.2 ∧ covAll dig (ℓ, y.1) y.2
          then (1 : ℚ) else 0)
        ≤ ∑ _e1 : C, ∑ _e2 : C, ∑ p : Fin n → LR C, if hitL p ℓ = v then (1 : ℚ) else 0 := by
          apply Finset.sum_le_sum; intro e1 _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_le_sum; intro e2 _; apply Finset.sum_le_sum; intro p _
          split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.1 h2 | norm_num
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [count_hit1]; ring
  exact_mod_cast h

theorem locJ_le_total (n : ℕ) (ℓ1 ℓ2 : Fin 64) (hne : ℓ1 ≠ ℓ2) (a b : ℕ) :
    locJ dig n ℓ1 ℓ2 a b ≤ cfg2 n a b * Fintype.card C ^ (n + 2) := by
  have h : (locJ dig n ℓ1 ℓ2 a b : ℚ) ≤ (cfg2 n a b : ℚ) * (Fintype.card C : ℚ) ^ (n + 2) := by
    unfold locJ
    push_cast
    rw [Fintype.sum_prod_type]
    calc (∑ e1 : C, ∑ y : C × (Fin n → LR C),
          if hitL y.2 ℓ1 = a ∧ hitL y.2 ℓ2 = b ∧ covAll dig (ℓ1, e1) y.2 ∧ covAll dig (ℓ2, y.1) y.2
          then (1 : ℚ) else 0)
        ≤ ∑ _e1 : C, ∑ _e2 : C, ∑ p : Fin n → LR C,
            if hitL p ℓ1 = a ∧ hitL p ℓ2 = b then (1 : ℚ) else 0 := by
          apply Finset.sum_le_sum; intro e1 _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_le_sum; intro e2 _; apply Finset.sum_le_sum; intro p _
          split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd ⟨h1.1, h1.2.1⟩ h2 | norm_num
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [count_hit2 n ℓ1 ℓ2 hne]; ring
  exact_mod_cast h

theorem locF_le_total (n : ℕ) (ℓ ℓ' : Fin 64) (hne : ℓ ≠ ℓ') (v x : ℕ) :
    locF dig n ℓ ℓ' v x ≤ cfg2 n v x * Fintype.card C ^ (n + 1) := by
  have h : (locF dig n ℓ ℓ' v x : ℚ) ≤ (cfg2 n v x : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) := by
    unfold locF
    push_cast
    rw [Fintype.sum_prod_type]
    calc (∑ e : C, ∑ p : Fin n → LR C,
          if hitL p ℓ = v ∧ hitL p ℓ' = x ∧ covAll dig (ℓ, e) p then (1 : ℚ) else 0)
        ≤ ∑ _e : C, ∑ p : Fin n → LR C, if hitL p ℓ = v ∧ hitL p ℓ' = x then (1 : ℚ) else 0 := by
          apply Finset.sum_le_sum; intro e _; apply Finset.sum_le_sum; intro p _
          split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd ⟨h1.1, h1.2.1⟩ h2 | norm_num
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count_hit2 n ℓ ℓ' hne, pow_succ]; ring
  exact_mod_cast h

/-! ### Clamped table entries (`= 2^K`, probability `1`) are always sound -/

theorem clamp_f (K n v : ℕ) (ℓ : Fin 64) :
    locf dig n ℓ v * 2 ^ K ≤ cfg1 n v * Fintype.card C ^ (n + 1) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locf_le_total dig n ℓ v)

theorem clamp_f2 (K n v : ℕ) (ℓ : Fin 64) :
    locf2 dig n ℓ v * 2 ^ K ≤ cfg1 n v * Fintype.card C ^ (n + 2) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locf2_le_total dig n ℓ v)

theorem clamp_J (K n a b : ℕ) (ℓ1 ℓ2 : Fin 64) (hne : ℓ1 ≠ ℓ2) :
    locJ dig n ℓ1 ℓ2 a b * 2 ^ K ≤ cfg2 n a b * Fintype.card C ^ (n + 2) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locJ_le_total dig n ℓ1 ℓ2 hne a b)

theorem clamp_F3 (K n v x : ℕ) (ℓ ℓ' : Fin 64) (hne : ℓ ≠ ℓ') :
    locF dig n ℓ ℓ' v x * 2 ^ K ≤ cfg2 n v x * Fintype.card C ^ (n + 1) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locF_le_total dig n ℓ ℓ' hne v x)

end Counts

end ShrincsGolfCandidate.RhoB2
