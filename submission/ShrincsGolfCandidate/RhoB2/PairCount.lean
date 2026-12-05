import ShrincsGolfCandidate.RhoB2.PairLocal

/-!
# RHO-B2 · leaf-configuration counts and the trivial (clamp) bounds (`9L5` / `Fin 32`)

* `opA_iter_dlt`, `opB_iter_dlt2`: closed forms of the free-visitor operators on point masses
  (binomial / multinomial);
* `sum_cons`: peel the first coordinate of a `Fin (n + 1) → α` sum;
* `count_hit1`, `count_hit2`: `#{p : Fin n → LR | hits = v} = cfg1 n v · |C|^n` (`31^(n-v)`)
  and the two-leaf version with `cfg2` (`30^(n-a-b)`);
* `locf_le_total`, `locf2_le_total`, `locJ_le_total`, `locF_le_total`: every local count is at most
  its number of configurations, so a table entry clamped to `2^K` (probability `1`) is always sound.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

/-! ### Point-mass closed forms for `opA` and `opB` -/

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
      · rw [show c1 + (k1' + 1) = (c1 + 1) + k1' by omega, opB_iter_dlt2 a b1 b2 n (c1 + 1) c2 k1' 0,
          opB_iter_dlt2_lt a b1 b2 ((c1 + 1) + k1') (c2 + 0) n c1 (c2 + 1) (by omega)]
        simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one, pow_zero, mul_zero, add_zero]
        rw [Nat.choose_succ_succ, show n + 1 - (k1' + 1) = n - k1' by omega]
        push_cast
        rcases Nat.lt_or_ge n (k1' + 1) with h | h
        · rw [Nat.choose_eq_zero_of_lt h]; simp; ring
        · rw [show n - k1' = (n - (k1' + 1)) + 1 by omega]; ring
      · have h1 := opB_iter_dlt2 a b1 b2 n (c1 + 1) c2 k1' (k2' + 1)
        have h2 := opB_iter_dlt2 a b1 b2 n c1 (c2 + 1) (k1' + 1) k2'
        rw [show c1 + (k1' + 1) = (c1 + 1) + k1' by omega] at h2 ⊢
        rw [show c2 + (k2' + 1) = (c2 + 1) + k2' by omega] at h1 ⊢
        rw [h1, h2]
        rcases Nat.lt_or_ge n (k1' + 1) with hk1 | hk1
        · have hc0 : n.choose (k1' + 1) = 0 := Nat.choose_eq_zero_of_lt hk1
          have h10 : (n + 1).choose (k1' + 1) = n.choose k1' := by rw [Nat.choose_succ_succ, hc0, add_zero]
          have hsub : n + 1 - (k1' + 1) = n - k1' := by omega
          rw [h10, hsub, hc0]
          push_cast; ring
        · rcases Nat.lt_or_ge (n - k1') (k2' + 1) with hk2 | hk2
          · have hsub0 : n + 1 - (k1' + 1) = n - k1' := by omega
            rw [hsub0]
            have h20 : (n - k1').choose (k2' + 1) = 0 := Nat.choose_eq_zero_of_lt hk2
            have h21 : (n - (k1' + 1)).choose (k2' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h11 : (n + 1).choose (k1' + 1) * (n - k1').choose (k2' + 1) =
                n.choose (k1' + 1) * (n - (k1' + 1)).choose k2' := by
              rw [multinomial_pascal]
              rw [show n - k1' - 1 = n - (k1' + 1) by omega, h20, h21]; ring
            have h11q : ((n + 1).choose (k1' + 1) : ℚ) * ((n - k1').choose (k2' + 1) : ℚ) =
                (n.choose (k1' + 1) : ℚ) * ((n - (k1' + 1)).choose k2' : ℚ) := by
              exact_mod_cast h11
            have hsub1 : n - k1' - (k2' + 1) = 0 := by omega
            have hsub3 : n - (k1' + 1) - k2' = 0 := by omega
            rw [h11q, h20, h21, hsub1, hsub3]
            push_cast
            ring
          · rcases Nat.eq_or_lt_of_le hk2 with hk2eq | hk2lt
            · have hp := multinomial_pascal n k1' k2'
              have hc2 : (n - k1' - 1).choose (k2' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hsub0 : n + 1 - (k1' + 1) = n - k1' := by omega
              have hsub1 : n - (k1' + 1) = n - k1' - 1 := by omega
              have he2 : n - k1' - (k2' + 1) = 0 := by omega
              have he3 : n - k1' - 1 - k2' = 0 := by omega
              have hpq : ((n + 1).choose (k1' + 1) : ℚ) * ((n - k1').choose (k2' + 1) : ℚ) =
                  (n.choose k1' : ℚ) * ((n - k1').choose (k2' + 1) : ℚ) +
                  (n.choose (k1' + 1) : ℚ) * ((n - k1' - 1).choose k2' : ℚ) := by
                rw [hc2, mul_zero, zero_add] at hp
                exact_mod_cast hp
              rw [hsub0, hsub1, hc2, he2, he3]
              push_cast
              rw [hpq]; ring
            · have hp := multinomial_pascal n k1' k2'
              have hsub0 : n + 1 - (k1' + 1) = n - k1' := by omega
              have hsub1 : n - (k1' + 1) = n - k1' - 1 := by omega
              have he2 : n - k1' - (k2' + 1) = (n - k1' - 1 - (k2' + 1)) + 1 := by omega
              have he3 : n - k1' - 1 - k2' = n - k1' - (k2' + 1) := by omega
              rw [hsub0, hsub1, he3]
              have hpq : (((n + 1).choose (k1' + 1) : ℚ) * ((n - k1').choose (k2' + 1) : ℚ)) =
                  (n.choose (k1' + 1) : ℚ) * ((n - k1' - 1).choose (k2' + 1) : ℚ) +
                  (n.choose k1' : ℚ) * ((n - k1').choose (k2' + 1) : ℚ) +
                  (n.choose (k1' + 1) : ℚ) * ((n - k1' - 1).choose k2' : ℚ) := by
                exact_mod_cast hp
              rw [hpq, he2]; ring

/-! ### Peeling helper for `Fin (n + 1) → α` sums -/

theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → α) → M) :
    ∑ p : Fin (n + 1) → α, f p = ∑ y : α, ∑ g : Fin n → α, f (Fin.cons y g) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => α)), Fintype.sum_prod_type]
  rfl

/-! ### Exact configuration counts for `Fin 32` (`31` / `30`) -/

def cfg1 (n v : ℕ) : ℕ := n.choose v * 31 ^ (n - v)

def cfg2 (n a b : ℕ) : ℕ := n.choose a * (n - a).choose b * 30 ^ (n - a - b)

section Counts

variable {C : Type} [Fintype C] [DecidableEq C]

theorem count_hit1 (n : ℕ) (ℓ : Fin 32) (v : ℕ) :
    (Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ = v).card =
      cfg1 n v * (Fintype.card C) ^ n := by
  have hQ : ((Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ = v).card : ℚ) =
      ((cfg1 n v * (Fintype.card C) ^ n : ℕ) : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    have hsum := sum_free1 (C := C) (ι := Fin n) ℓ (dlt v) 0
    simp only [zero_add, Fintype.card_fin] at hsum
    have hit := opA_iter_dlt (31 : ℚ) 1 n 0 v
    simp only [zero_add, one_pow, mul_one] at hit
    change (∑ p : Fin n → LR C, dlt v (hitL p ℓ)) = _
    rw [hsum, hit]
    unfold cfg1
    push_cast
    ring
  exact_mod_cast hQ

theorem count_hit2 (n : ℕ) (ℓ1 ℓ2 : Fin 32) (hne : ℓ1 ≠ ℓ2) (a b : ℕ) :
    (Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ1 = a ∧ hitL p ℓ2 = b).card =
      cfg2 n a b * (Fintype.card C) ^ n := by
  have hQ : ((Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ1 = a ∧ hitL p ℓ2 = b).card : ℚ) =
      ((cfg2 n a b * (Fintype.card C) ^ n : ℕ) : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    have hsum := sum_free2 (C := C) (ι := Fin n) ℓ1 ℓ2 hne (dlt2 a b) 0 0
    simp only [zero_add, Fintype.card_fin] at hsum
    have hit := opB_iter_dlt2 (30 : ℚ) 1 1 n 0 0 a b
    simp only [zero_add, one_pow, mul_one] at hit
    change (∑ p : Fin n → LR C, dlt2 a b (hitL p ℓ1) (hitL p ℓ2)) = _
    rw [hsum, hit]
    unfold cfg2
    push_cast
    ring
  exact_mod_cast hQ

theorem locf_le_total (dig : C → Fin 6 → ℕ) (n : ℕ) (ℓ : Fin 32) (v : ℕ) :
    locf dig n ℓ v ≤ cfg1 n v * (Fintype.card C) ^ (n + 1) := by
  unfold locf
  calc
    (∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v ∧ covAll dig (ℓ, y.1) y.2 then 1 else 0)
        ≤ ∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v then 1 else 0 := by
          apply Finset.sum_le_sum; intro y _; split_ifs <;> omega
    _ = Fintype.card C * (Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ = v).card := by
          rw [Fintype.sum_prod_type, Finset.card_filter]
          simp [smul_eq_mul]
    _ = cfg1 n v * (Fintype.card C) ^ (n + 1) := by
          rw [count_hit1, pow_succ]; ring

theorem locf2_le_total (dig : C → Fin 6 → ℕ) (n : ℕ) (ℓ : Fin 32) (v : ℕ) :
    locf2 dig n ℓ v ≤ cfg1 n v * (Fintype.card C) ^ (n + 2) := by
  unfold locf2 locJ
  calc
    (∑ y : C × C × (Fin n → LR C),
        if hitL y.2.2 ℓ = v ∧ hitL y.2.2 ℓ = v ∧ covAll dig (ℓ, y.1) y.2.2 ∧
            covAll dig (ℓ, y.2.1) y.2.2 then 1 else 0)
        ≤ ∑ y : C × C × (Fin n → LR C), if hitL y.2.2 ℓ = v then 1 else 0 := by
          apply Finset.sum_le_sum; intro y _; split_ifs <;> omega
    _ = Fintype.card C * Fintype.card C *
          (Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ = v).card := by
          simp only [Fintype.sum_prod_type, Finset.card_filter]
          simp [smul_eq_mul, mul_assoc]
    _ = cfg1 n v * (Fintype.card C) ^ (n + 2) := by
          rw [count_hit1, pow_add]; ring

theorem locJ_le_total (dig : C → Fin 6 → ℕ) (n : ℕ) (ℓ1 ℓ2 : Fin 32) (hne : ℓ1 ≠ ℓ2)
    (a b : ℕ) :
    locJ dig n ℓ1 ℓ2 a b ≤ cfg2 n a b * (Fintype.card C) ^ (n + 2) := by
  unfold locJ
  calc
    (∑ y : C × C × (Fin n → LR C),
        if hitL y.2.2 ℓ1 = a ∧ hitL y.2.2 ℓ2 = b ∧ covAll dig (ℓ1, y.1) y.2.2 ∧
            covAll dig (ℓ2, y.2.1) y.2.2 then 1 else 0)
        ≤ ∑ y : C × C × (Fin n → LR C), if hitL y.2.2 ℓ1 = a ∧ hitL y.2.2 ℓ2 = b then 1 else 0 := by
          apply Finset.sum_le_sum; intro y _; split_ifs <;> omega
    _ = Fintype.card C * Fintype.card C *
          (Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ1 = a ∧ hitL p ℓ2 = b).card := by
          simp only [Fintype.sum_prod_type, Finset.card_filter]
          simp [smul_eq_mul, mul_assoc]
    _ = cfg2 n a b * (Fintype.card C) ^ (n + 2) := by
          rw [count_hit2 n ℓ1 ℓ2 hne a b, pow_add]; ring

theorem locF_le_total (dig : C → Fin 6 → ℕ) (n : ℕ) (ℓ ℓ' : Fin 32) (hne : ℓ ≠ ℓ')
    (v x : ℕ) :
    locF dig n ℓ ℓ' v x ≤ cfg2 n v x * (Fintype.card C) ^ (n + 1) := by
  unfold locF
  calc
    (∑ y : C × (Fin n → LR C),
        if hitL y.2 ℓ = v ∧ hitL y.2 ℓ' = x ∧ covAll dig (ℓ, y.1) y.2 then 1 else 0)
        ≤ ∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v ∧ hitL y.2 ℓ' = x then 1 else 0 := by
          apply Finset.sum_le_sum; intro y _; split_ifs <;> omega
    _ = Fintype.card C *
          (Finset.univ.filter fun p : Fin n → LR C => hitL p ℓ = v ∧ hitL p ℓ' = x).card := by
          rw [Fintype.sum_prod_type, Finset.card_filter]
          simp [smul_eq_mul]
    _ = cfg2 n v x * (Fintype.card C) ^ (n + 1) := by
          rw [count_hit2 n ℓ ℓ' hne v x, pow_succ]; ring

theorem clamp_f (dig : C → Fin 6 → ℕ) (K n v : ℕ) (ℓ : Fin 32) :
    locf dig n ℓ v * 2 ^ K ≤ cfg1 n v * (Fintype.card C) ^ (n + 1) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locf_le_total dig n ℓ v)

theorem clamp_f2 (dig : C → Fin 6 → ℕ) (K n v : ℕ) (ℓ : Fin 32) :
    locf2 dig n ℓ v * 2 ^ K ≤ cfg1 n v * (Fintype.card C) ^ (n + 2) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locf2_le_total dig n ℓ v)

theorem clamp_J (dig : C → Fin 6 → ℕ) (K n a b : ℕ) (ℓ1 ℓ2 : Fin 32) (hne : ℓ1 ≠ ℓ2) :
    locJ dig n ℓ1 ℓ2 a b * 2 ^ K ≤ cfg2 n a b * (Fintype.card C) ^ (n + 2) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locJ_le_total dig n ℓ1 ℓ2 hne a b)

theorem clamp_F3 (dig : C → Fin 6 → ℕ) (K n v x : ℕ) (ℓ ℓ' : Fin 32) (hne : ℓ ≠ ℓ') :
    locF dig n ℓ ℓ' v x * 2 ^ K ≤ cfg2 n v x * (Fintype.card C) ^ (n + 1) * 2 ^ K :=
  Nat.mul_le_mul_right _ (locF_le_total dig n ℓ ℓ' hne v x)

end Counts

end ShrincsGolfCandidate.RhoB2
