import ShrincsGolfCandidate.S2795.MeanStep
set_option debug.skipKernelTC true

/-!
# Capped step and last round (`MeanCap.lean`)

`cap_le`: the round counts as covered, and a near miss of owner or group counts as a hit. `last_le`: the last round by inclusion and exclusion.
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Leaves that count as hits. -/
def hb (r : ℕ) : ℕ := if r = 0 then 4 else if r = 1 then 2 else 1

/-- Next class, near misses of owner and group promoted. -/
def np (r : ℕ) (c : Fin 4) (x : ℕ) : Fin 4 := if c ≤ 1 then (if x % ml (r + 1) = 0 then 0 else 3) else nt r c 0 x

theorem np_le (r : ℕ) (c : Fin 4) (x : ℕ) : np r c x ≤ nt r c 0 x := by
  unfold np
  by_cases hc : c ≤ 1
  · rw [if_pos hc]
    by_cases h : x % ml (r + 1) = 0
    · rw [if_pos h]; exact Fin.zero_le _
    · have h1 : x ≠ 0 := fun h' => h (by rw [h', Nat.zero_mod])
      rw [if_neg h, nt, if_neg h1, Nat.zero_mod, if_neg h]
  · rw [if_neg hc]

theorem cards : ∀ r < 14, cB r 2 1 = 1 ∧ cB r 2 2 = hb r - 1 ∧ cB r 2 3 = 2 ^ roundL r - hb r ∧ cB r 3 1 = 0 ∧ cB r 3 2 = hb r ∧
    cB r 3 3 = 2 ^ roundL r - hb r ∧ ((range (2 ^ roundL r)).filter fun x => np r 0 x = 0).card = hb r ∧
    ((range (2 ^ roundL r)).filter fun x => np r 0 x = 3).card = 2 ^ roundL r - hb r ∧
    ((range (2 ^ roundL r)).filter fun x => np r 0 x = 1).card = 0 ∧ ((range (2 ^ roundL r)).filter fun x => np r 0 x = 2).card = 0 := by
  decide +kernel

section
attribute [local instance 10] Classical.propDecidable

/-- Value of the capped step with `s` signatures in owner and group. -/
noncomputable def capV (r s h o : ℕ) (v : Fn3) : ℚ :=
  ∑ x ∈ range (s + 1), (s.choose x * hb r ^ x * (2 ^ roundL r - hb r : ℕ) ^ (s - x) : ℕ) / (2 ^ roundL r) ^ s * Tq r h o v x 0 0

/-- **Capped step.** -/
theorem cap_le {r : Fin 15} (hr : r.val < 14) {F : (I → Fin 4) → ℚ} (g : Good F) {v : Fn3} (hF : ∀ τ, F τ ≤ v (num τ 0) (num τ 1) (num τ 2))
    (κ : I → Fin 4) : Stp (Cov r) (Nx r) F κ ≤ capV r (num κ 0 + num κ 1) (num κ 2) (num κ 3) v := by
  have T0 : (tot r : ℚ) ≠ 0 := by exact_mod_cast (tot_pos r).ne'
  obtain ⟨-, -, -, -, -, -, c0, c3, c1, c2⟩ := cards r hr
  rw [stp_zero]
  refine (umean_mono fun w => (?_ : _ ≤ capV r (num κ 0 + num κ 1) (num κ 2) (num κ 3) v)).trans_eq (umean_const _ _)
  have h1 : ∀ ρ : I → Ot r, (if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0) ≤ Lam v (∏ i, mon (np r (κ i) (ρ i).1)) := fun ρ => by
    rw [Lam_cls v fun i => np r (κ i) (ρ i).1]
    refine le_trans ?_ (hF _)
    split_ifs
    · exact g.anti _ _ fun i => np_le r (κ i) _
    · exact g.nn _
  rw [mean_tot, div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun ρ _ => h1 ρ).trans_eq ?_
  have e0 : ∑ a : Ot r, mon (np r 0 a.1) = MvPolynomial.C (roundN r : ℚ) * (MvPolynomial.C (hb r : ℚ) * MvPolynomial.X 0 + MvPolynomial.C ((2 ^ roundL r - hb r : ℕ) : ℚ)) := by
    rw [sum_nt r (np r 0) mon, Fin.sum_univ_four, c0, c1, c2, c3]
    simp [mon]
  have e1 : ∑ a : Ot r, mon (np r 1 a.1) = ∑ a : Ot r, mon (np r 0 a.1) := rfl
  rw [← map_sum, sum_pi κ fun c (a : Ot r) => mon (np r c a.1), e1, e0, ← pow_add]
  change Lam v (_ * ou r mon 2 ^ _ * ou r mon 3 ^ _) = _
  rw [Lam_out, mul_pow, ← map_pow, ← MvPolynomial.smul_eq_C_mul, map_smul, add_pow, map_sum, capV, smul_eq_mul, ← num_sum κ, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  set s := num κ 0 + num κ 1
  have e2 : ((MvPolynomial.C (hb r : ℚ) * MvPolynomial.X 0) ^ x * MvPolynomial.C ((2 ^ roundL r - hb r : ℕ) : ℚ) ^ (s - x) * (s.choose x : Pl)) =
      ((s.choose x * hb r ^ x * (2 ^ roundL r - hb r : ℕ) ^ (s - x) : ℕ) : ℚ) • (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0) := by
    rw [MvPolynomial.smul_eq_C_mul, pow_zero, pow_zero, mul_one, mul_one]
    push_cast; simp only [map_mul, map_pow, map_natCast]; ring
  rw [e2, map_smul, Lam_xxx, smul_eq_mul, add_assoc s, pow_add _ s, tot]
  have : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  push_cast
  rw [mul_pow _ _ s]
  field_simp

/-! ### Last round -/

/-- Outcomes that help no level of `J`. -/
noncomputable def gL (w : ℕ) (J : Finset ℕ) : ℕ := (univ.filter fun a : Ot 14 => ∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2).card
noncomputable def lastV (a : ℕ) : ℚ := (∑ w : Fin (roundN 14), ∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ a) / (roundN 14 * tot 14 ^ a)

theorem last_le {F : (I → Fin 4) → ℚ} (g : Good F) (κ : I → Fin 4) : Stp (Cov 14) (Nx 14) F κ ≤ lastV (num κ 0) := by
  have T0 : (tot 14 : ℚ) ≠ 0 := by exact_mod_cast (tot_pos 14).ne'
  rw [stp_zero]
  have key : ∀ w : Fin (roundN 14), umean (I → Ot 14) (fun ρ => if Cov 14 κ ((0, w), ρ) then F (fun i => nt 14 (κ i) 0 (ρ i).1) else 0) ≤
      (∑ J ∈ (range 3).powerset, (-1) ^ J.card * (gL w J : ℚ) ^ num κ 0) / tot 14 ^ num κ 0 := fun w => by
    have h1 : ∀ ρ : I → Ot 14, (if Cov 14 κ ((0, w), ρ) then F (fun i => nt 14 (κ i) 0 (ρ i).1) else 0) ≤
        ∑ J ∈ (range 3).powerset, (-1) ^ J.card * ∏ i, (![fun a : Ot 14 => ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2), 1, 1, 1] (κ i)) (ρ i) := fun ρ => by
      have e : ind ℚ (∀ j ∈ range 3, ¬ ∀ i, ¬ (κ i = 0 ∧ mtL 14 j 0 w (ρ i).1 (ρ i).2)) =
          ∑ J ∈ (range 3).powerset, (-1) ^ J.card * ∏ i, (![fun a : Ot 14 => ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2), 1, 1, 1] (κ i)) (ρ i) := by
        rw [ind_all]
        simp_rw [ind_not, sub_eq_add_neg, neg_eq_neg_one_mul (ind ℚ _)]
        rw [prod_one_add]
        refine sum_congr rfl fun J _ => ?_
        rw [prod_mul_distrib, prod_const, ← ind_all]
        congr 1
        have e := ind_all (S := ℚ) univ fun i => κ i = 0 → ∀ j ∈ J, ¬ mtL 14 j 0 w (ρ i).1 (ρ i).2
        rw [ind_iff (q := ∀ i ∈ univ, κ i = 0 → ∀ j ∈ J, ¬ mtL 14 j 0 w (ρ i).1 (ρ i).2)
          ⟨fun h i _ hi j hj hm => h j hj i ⟨hi, hm⟩, fun h j hj i hi => h i (mem_univ i) hi.1 j hj hi.2⟩, e]
        refine prod_congr rfl fun i _ => ?_
        generalize κ i = c
        fin_cases c <;> simp [ind]
      rw [← e]
      by_cases hc : Cov 14 κ ((0, w), ρ)
      · rw [if_pos hc, ind_t]
        · exact g.one _
        · intro j hj h
          obtain ⟨i, hi⟩ := hc.2 rfl j (mem_range.mp hj)
          exact h i hi
      · rw [if_neg hc]; unfold ind; split_ifs <;> norm_num
    rw [mean_tot, div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun ρ _ => h1 ρ).trans_eq ?_
    rw [sum_comm, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ T0), sum_mul, sum_mul]
    refine sum_congr rfl fun J _ => ?_
    rw [← mul_sum, sum_pi κ ![fun a : Ot 14 => ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2), 1, 1, 1], ← num_sum κ]
    have e1 : ∑ a : Ot 14, (1 : Ot 14 → ℚ) a = tot 14 := by simp [← card_Ot]
    have e2 : ∑ a : Ot 14, ind ℚ (∀ j ∈ J, ¬ mtL 14 j 0 w a.1 a.2) = gL w J := by unfold ind gL; rw [card_filter]; push_cast; exact sum_congr rfl fun a _ => by congr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, pow_add]
    ring
  refine (umean_mono key).trans_eq ?_
  unfold umean lastV
  rw [← sum_div, div_div, Fintype.card_fin, mul_comm (tot 14 ^ _ : ℚ)]
end
end ShrincsGolfCandidate.S2795.Mean
