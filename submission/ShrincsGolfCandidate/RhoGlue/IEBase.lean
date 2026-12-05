import ShrincsGolfCandidate.RhoB2.PairSymmetry
import ShrincsGolfCandidate.RhoB2.PairLocalIdentities

/-!
# RHO-GLUE · generic inclusion–exclusion machinery for RHO-B2's local counts

* `wsum_fin_hits1/2`, `wsum_hits1/2_closed`: weighted free-visitor sums. With a per-prior weight `w`,
  `∑_{p : Fin n → α} [hits = v] ∏_a w (p a) = C(n,v) · W₀^(n-v) · W₁^v` (and the two-cell multinomial form),
  through RHO-B2's `opA/opB` closed forms `opA_iter_dlt`, `opB_iter_dlt2` (which hold for any weights).
* `ie_indicator`: `[∀ i ∈ T, ∃ a, R a i] = ∑_{S ⊆ T} (-1)^|S| ∏_a [∀ i ∈ S, ¬ R a i]`.
* `sum_hits_ie1/2`: the two combined for any signed expansion of the cover indicator.
* leaf-tree facts: `reqV_same`, `reqV_div` (the requirement rule seen from a visitor leaf at
  divergence depth `j`), `sum_off_leaf`, `sum_class`, and the canonical-pair facts `lf_*`.

Generic in the codeword type; kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.RhoGlue

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.RhoB2

set_option linter.unusedSectionVars false

/-! ### 1. Weighted free-visitor sums -/

section Weighted

private def dlt (v : ℕ) : ℕ → ℚ := fun c => if c = v then 1 else 0
private def dlt2 (v x : ℕ) : ℕ → ℕ → ℚ := fun c1 c2 => if c1 = v ∧ c2 = x then 1 else 0

private theorem opA_iter_dlt_lt (a b : ℚ) (v : ℕ) : ∀ (n c : ℕ), v < c → (opA a b)^[n] (dlt v) c = 0
  | 0, c, h => by simp only [Function.iterate_zero, id, dlt]; rw [if_neg (by omega)]
  | n + 1, c, h => by
      rw [Function.iterate_succ_apply']
      simp only [opA]
      rw [opA_iter_dlt_lt a b v n c h, opA_iter_dlt_lt a b v n (c + 1) (by omega)]
      ring

private theorem opA_iter_dlt (a b : ℚ) : ∀ (n c k : ℕ),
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

private theorem opB_iter_dlt2_lt (a b1 b2 : ℚ) (v x : ℕ) : ∀ (n c1 c2 : ℕ), (v < c1 ∨ x < c2) →
    (opB a b1 b2)^[n] (dlt2 v x) c1 c2 = 0
  | 0, c1, c2, h => by
      simp only [Function.iterate_zero, id, dlt2]; rw [if_neg (by omega)]
  | n + 1, c1, c2, h => by
      rw [Function.iterate_succ_apply']
      simp only [opB]
      rw [opB_iter_dlt2_lt a b1 b2 v x n c1 c2 h, opB_iter_dlt2_lt a b1 b2 v x n (c1 + 1) c2 (by omega),
        opB_iter_dlt2_lt a b1 b2 v x n c1 (c2 + 1) (by omega)]
      ring

private theorem multinomial_pascal (n i j : ℕ) :
    (n + 1).choose (i + 1) * (n - i).choose (j + 1) =
      n.choose (i + 1) * (n - i - 1).choose (j + 1) + n.choose i * (n - i).choose (j + 1) +
        n.choose (i + 1) * (n - i - 1).choose j := by
  rw [Nat.choose_succ_succ]
  rcases Nat.lt_or_ge n (i + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; ring
  · obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.choose_succ_succ]; ring

private theorem opB_iter_dlt2 (a b1 b2 : ℚ) : ∀ (n c1 c2 k1 k2 : ℕ),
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

theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → α) → M) :
    ∑ p : Fin (n + 1) → α, f p = ∑ y : α, ∑ g : Fin n → α, f (Fin.cons y g) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => α)), Fintype.sum_prod_type]
  rfl

variable {α : Type*} [Fintype α]

theorem wsum_ite_one (P : α → Prop) [DecidablePred P] (w : α → ℚ) (h : ℕ → ℚ) :
    ∑ y : α, w y * h (if P y then 1 else 0) =
      (∑ y, if ¬ P y then w y else 0) * h 0 + (∑ y, if P y then w y else 0) * h 1 := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : P y <;> simp [h1]

theorem wsum_ite_two (P1 P2 : α → Prop) [DecidablePred P1] [DecidablePred P2]
    (hdis : ∀ y, P1 y → ¬ P2 y) (w : α → ℚ) (h : ℕ → ℕ → ℚ) :
    ∑ y : α, w y * h (if P1 y then 1 else 0) (if P2 y then 1 else 0) =
      (∑ y, if ¬ P1 y ∧ ¬ P2 y then w y else 0) * h 0 0 +
        (∑ y, if P1 y then w y else 0) * h 1 0 + (∑ y, if P2 y then w y else 0) * h 0 1 := by
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : P1 y
  · have h2 := hdis y h1
    simp [h1, h2]
  · by_cases h2 : P2 y <;> simp [h1, h2]

theorem wsum_fin_hits1 (P : α → Prop) [DecidablePred P] (w : α → ℚ) (g : ℕ → ℚ) :
    ∀ (n c : ℕ), ∑ p : Fin n → α, (∏ i, w (p i)) * g (c + ∑ i, if P (p i) then 1 else 0) =
      (opA (∑ y, if ¬ P y then w y else 0) (∑ y, if P y then w y else 0))^[n] g c
  | 0, c => by simp
  | n + 1, c => by
    rw [sum_cons]
    have hstep : ∀ (y : α) (f : Fin n → α),
        (∏ i : Fin (n + 1), w ((Fin.cons y f : Fin (n + 1) → α) i)) *
          g (c + ∑ i : Fin (n + 1), if P ((Fin.cons y f : Fin (n + 1) → α) i) then 1 else 0) =
          w y * ((∏ i : Fin n, w (f i)) *
            g ((c + if P y then 1 else 0) + ∑ i : Fin n, if P (f i) then 1 else 0)) := by
      intro y f
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Nat.add_assoc]
      ring
    simp_rw [hstep, ← Finset.mul_sum, wsum_fin_hits1 P w g n]
    rw [Function.iterate_succ_apply']
    rw [wsum_ite_one P w (fun k => (opA (∑ y, if ¬ P y then w y else 0)
      (∑ y, if P y then w y else 0))^[n] g (c + k))]
    simp [opA]

theorem wsum_fin_hits2 (P1 P2 : α → Prop) [DecidablePred P1] [DecidablePred P2]
    (hdis : ∀ y, P1 y → ¬ P2 y) (w : α → ℚ) (g : ℕ → ℕ → ℚ) :
    ∀ (n c1 c2 : ℕ), ∑ p : Fin n → α, (∏ i, w (p i)) *
        g (c1 + ∑ i, if P1 (p i) then 1 else 0) (c2 + ∑ i, if P2 (p i) then 1 else 0) =
      (opB (∑ y, if ¬ P1 y ∧ ¬ P2 y then w y else 0) (∑ y, if P1 y then w y else 0)
        (∑ y, if P2 y then w y else 0))^[n] g c1 c2
  | 0, c1, c2 => by simp
  | n + 1, c1, c2 => by
    rw [sum_cons]
    have hstep : ∀ (y : α) (f : Fin n → α),
        (∏ i : Fin (n + 1), w ((Fin.cons y f : Fin (n + 1) → α) i)) *
          g (c1 + ∑ i : Fin (n + 1), if P1 ((Fin.cons y f : Fin (n + 1) → α) i) then 1 else 0)
            (c2 + ∑ i : Fin (n + 1), if P2 ((Fin.cons y f : Fin (n + 1) → α) i) then 1 else 0) =
          w y * ((∏ i : Fin n, w (f i)) *
            g ((c1 + if P1 y then 1 else 0) + ∑ i : Fin n, if P1 (f i) then 1 else 0)
              ((c2 + if P2 y then 1 else 0) + ∑ i : Fin n, if P2 (f i) then 1 else 0)) := by
      intro y f
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Nat.add_assoc]
      ring
    simp_rw [hstep, ← Finset.mul_sum, wsum_fin_hits2 P1 P2 hdis w g n]
    rw [Function.iterate_succ_apply']
    rw [wsum_ite_two P1 P2 hdis w (fun k1 k2 => (opB (∑ y, if ¬ P1 y ∧ ¬ P2 y then w y else 0)
      (∑ y, if P1 y then w y else 0) (∑ y, if P2 y then w y else 0))^[n] g (c1 + k1) (c2 + k2))]
    simp [opB]

theorem wsum_hits1_closed (P : α → Prop) [DecidablePred P] (w : α → ℚ) (n v : ℕ) :
    ∑ p : Fin n → α, (if (∑ i, if P (p i) then 1 else 0) = v then ∏ i, w (p i) else 0) =
      (n.choose v : ℚ) * (∑ y, if ¬ P y then w y else 0) ^ (n - v) *
        (∑ y, if P y then w y else 0) ^ v := by
  have h := wsum_fin_hits1 P w (dlt v) n 0
  have h' := opA_iter_dlt (∑ y, if ¬ P y then w y else 0) (∑ y, if P y then w y else 0) n 0 v
  simp only [zero_add] at h h'
  rw [← h', ← h]
  apply Finset.sum_congr rfl; intro p _
  unfold dlt
  split_ifs <;> simp

theorem wsum_hits2_closed (P1 P2 : α → Prop) [DecidablePred P1] [DecidablePred P2]
    (hdis : ∀ y, P1 y → ¬ P2 y) (w : α → ℚ) (n v1 v2 : ℕ) :
    ∑ p : Fin n → α, (if (∑ i, if P1 (p i) then 1 else 0) = v1 ∧ (∑ i, if P2 (p i) then 1 else 0) = v2
        then ∏ i, w (p i) else 0) =
      (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) *
        (∑ y, if ¬ P1 y ∧ ¬ P2 y then w y else 0) ^ (n - v1 - v2) *
        (∑ y, if P1 y then w y else 0) ^ v1 * (∑ y, if P2 y then w y else 0) ^ v2 := by
  have h := wsum_fin_hits2 P1 P2 hdis w (dlt2 v1 v2) n 0 0
  have h' := opB_iter_dlt2 (∑ y, if ¬ P1 y ∧ ¬ P2 y then w y else 0) (∑ y, if P1 y then w y else 0)
    (∑ y, if P2 y then w y else 0) n 0 0 v1 v2
  simp only [zero_add] at h h'
  rw [← h', ← h]
  apply Finset.sum_congr rfl; intro p _
  unfold dlt2
  split_ifs <;> simp

end Weighted

/-! ### 2. Inclusion–exclusion for the cover indicator -/

theorem prod_neg_eq {κ : Type*} (S : Finset κ) (f : κ → ℚ) :
    ∏ i ∈ S, -f i = (-1) ^ S.card * ∏ i ∈ S, f i := by
  calc ∏ i ∈ S, -f i = ∏ i ∈ S, ((-1) * f i) := Finset.prod_congr rfl (fun i _ => by ring)
    _ = (-1) ^ S.card * ∏ i ∈ S, f i := by rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem ie_indicator {ι κ : Type*} [Fintype ι] [DecidableEq κ] (T : Finset κ) (R : ι → κ → Prop)
    [∀ a i, Decidable (R a i)] :
    (if ∀ i ∈ T, ∃ a, R a i then (1 : ℚ) else 0) =
      ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card * ∏ a, (if ∀ i ∈ S, ¬ R a i then (1 : ℚ) else 0) := by
  have h1 : (if ∀ i ∈ T, ∃ a, R a i then (1 : ℚ) else 0) =
      ∏ i ∈ T, ((-(if ∀ a, ¬ R a i then (1 : ℚ) else 0)) + 1) := by
    by_cases hT : ∀ i ∈ T, ∃ a, R a i
    · rw [if_pos hT]
      symm
      apply Finset.prod_eq_one
      intro i hi
      obtain ⟨a, ha⟩ := hT i hi
      rw [if_neg (fun h => h a ha)]; ring
    · rw [if_neg hT]
      push Not at hT
      obtain ⟨i, hi, hn⟩ := hT
      symm
      apply Finset.prod_eq_zero hi
      rw [if_pos hn]; ring
  rw [h1, Finset.prod_add]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.prod_const_one, mul_one, prod_neg_eq]
  congr 1
  by_cases h : ∀ i ∈ S, ∀ a, ¬ R a i
  · rw [Finset.prod_eq_one (fun i hi => if_pos (h i hi)),
      Finset.prod_eq_one (fun a _ => if_pos (fun i hi => h i hi a))]
  · push Not at h
    obtain ⟨i, hi, a, ha⟩ := h
    rw [Finset.prod_eq_zero hi (if_neg (fun h' => h' a ha)),
      Finset.prod_eq_zero (Finset.mem_univ a) (if_neg (fun h' => h' i hi ha))]

/-- Instance-agnostic form of `ie_indicator`: any `I`, `W` that are the indicators. -/
theorem ie_indicator' {ι κ : Type*} [Fintype ι] [DecidableEq κ] (T : Finset κ) (R : ι → κ → Prop)
    (I : ℚ) (hI1 : (∀ i ∈ T, ∃ a, R a i) → I = 1) (hI0 : ¬ (∀ i ∈ T, ∃ a, R a i) → I = 0)
    (W : Finset κ → ι → ℚ) (hW1 : ∀ S a, (∀ i ∈ S, ¬ R a i) → W S a = 1)
    (hW0 : ∀ S a, ¬ (∀ i ∈ S, ¬ R a i) → W S a = 0) :
    I = ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card * ∏ a, W S a := by
  classical
  have h := ie_indicator T R
  have eI : I = (if ∀ i ∈ T, ∃ a, R a i then (1 : ℚ) else 0) := by
    by_cases hc : ∀ i ∈ T, ∃ a, R a i
    · rw [if_pos hc, hI1 hc]
    · rw [if_neg hc, hI0 hc]
  rw [eI, h]
  apply Finset.sum_congr rfl; intro S _
  congr 1
  apply Finset.prod_congr rfl; intro a _
  by_cases hc : ∀ i ∈ S, ¬ R a i
  · rw [if_pos hc, hW1 S a hc]
  · rw [if_neg hc, hW0 S a hc]

theorem ind_and3 (A B D : Prop) [Decidable A] [Decidable B] [Decidable D] :
    (if A ∧ B ∧ D then (1 : ℚ) else 0) =
      (if A then (1 : ℚ) else 0) * (if B then (1 : ℚ) else 0) * (if D then (1 : ℚ) else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hD : D <;> simp [hA, hB, hD]

section HitsIE

variable {α : Type*} [Fintype α]

/-- Any signed product expansion of the cover indicator, summed over priors with `v` hits. -/
theorem sum_hits_ie1 (P : α → Prop) [DecidablePred P] (n v : ℕ) {σ : Type*} (s : Finset σ)
    (sg : σ → ℚ) (wt : σ → α → ℚ) (Ind : (Fin n → α) → ℚ)
    (hInd : ∀ p, Ind p = ∑ t ∈ s, sg t * ∏ a, wt t (p a)) :
    ∑ p : Fin n → α, (if (∑ i, if P (p i) then 1 else 0) = v then Ind p else 0) =
      (n.choose v : ℚ) * ∑ t ∈ s, sg t * (∑ y, if ¬ P y then wt t y else 0) ^ (n - v) *
        (∑ y, if P y then wt t y else 0) ^ v := by
  have e : ∀ p : Fin n → α, (if (∑ i, if P (p i) then 1 else 0) = v then Ind p else 0) =
      ∑ t ∈ s, sg t * (if (∑ i, if P (p i) then 1 else 0) = v then ∏ a, wt t (p a) else 0) := by
    intro p; rw [hInd p]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [← Finset.mul_sum, wsum_hits1_closed]; ring

/-- Two tracked cells. -/
theorem sum_hits_ie2 (P1 P2 : α → Prop) [DecidablePred P1] [DecidablePred P2]
    (hdis : ∀ y, P1 y → ¬ P2 y) (n v1 v2 : ℕ) {σ : Type*} (s : Finset σ)
    (sg : σ → ℚ) (wt : σ → α → ℚ) (Ind : (Fin n → α) → ℚ)
    (hInd : ∀ p, Ind p = ∑ t ∈ s, sg t * ∏ a, wt t (p a)) :
    ∑ p : Fin n → α, (if (∑ i, if P1 (p i) then 1 else 0) = v1 ∧ (∑ i, if P2 (p i) then 1 else 0) = v2
        then Ind p else 0) =
      (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) * ∑ t ∈ s, sg t *
        (∑ y, if ¬ P1 y ∧ ¬ P2 y then wt t y else 0) ^ (n - v1 - v2) *
        (∑ y, if P1 y then wt t y else 0) ^ v1 * (∑ y, if P2 y then wt t y else 0) ^ v2 := by
  have e : ∀ p : Fin n → α, (if (∑ i, if P1 (p i) then 1 else 0) = v1 ∧
        (∑ i, if P2 (p i) then 1 else 0) = v2 then Ind p else 0) =
      ∑ t ∈ s, sg t * (if (∑ i, if P1 (p i) then 1 else 0) = v1 ∧
        (∑ i, if P2 (p i) then 1 else 0) = v2 then ∏ a, wt t (p a) else 0) := by
    intro p; rw [hInd p]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [← Finset.mul_sum, wsum_hits2_closed P1 P2 hdis]; ring

end HitsIE

/-! ### 3. Leaf-tree facts -/

/-- Same-leaf requirement: a pure threshold. -/
theorem reqV_same (ℓ : Fin 32) (x y : Fin 6 → ℕ) (i : Fin 6) : reqV (ℓ, x) (ℓ, y) i ↔ x i ≤ y i := by
  unfold reqV
  by_cases hi : i.val < 5
  · simp only [hi, ↓reduceDIte]
    have hnd : ¬ divergesAt ⟨i.val, hi⟩ ℓ ℓ := fun h => h.2 rfl
    have hsp : sharesPrefix (i.val + 1) ℓ ℓ := rfl
    simp only [hnd, false_or, hsp, true_and]
  · simp only [hi, ↓reduceDIte, true_and]

/-- A visitor leaf diverging at depth `j` from the target leaf: requirement `i` opens outright at
`i = j`, by threshold below `j`, never above. -/
theorem reqV_div {j : Fin 5} {ℓ ℓ' : Fin 32} (h : divergesAt j ℓ' ℓ) (x y : Fin 6 → ℕ) (i : Fin 6) :
    reqV (ℓ, x) (ℓ', y) i ↔ (i.val = j.val ∨ (i.val < j.val ∧ x i ≤ y i)) := by
  have hj5 := j.isLt
  unfold reqV
  by_cases hi : i.val < 5
  · simp only [hi, ↓reduceDIte]
    have e1 : divergesAt ⟨i.val, hi⟩ ℓ' ℓ ↔ i.val = j.val := by
      constructor
      · intro h'
        by_contra hne
        exact not_divergesAt_of_ne ℓ' ℓ j ⟨i.val, hi⟩ h (fun e => hne (congrArg Fin.val e)) h'
      · intro e
        have : (⟨i.val, hi⟩ : Fin 5) = j := Fin.ext e
        rw [this]; exact h
    have e2 : sharesPrefix (i.val + 1) ℓ' ℓ ↔ i.val < j.val := by
      constructor
      · intro h'
        by_contra hge
        push Not at hge
        exact h.2 (sharesPrefix_mono (by omega) (by omega) h')
      · intro hlt
        exact sharesPrefix_mono (by omega) (by omega) h.1
    rw [e1, e2]
  · simp only [hi, ↓reduceDIte]
    have hne : ℓ' ≠ ℓ := fun e => by rw [e] at h; exact h.2 rfl
    have n1 : ¬ i.val = j.val := by omega
    have n2 : ¬ i.val < j.val := by omega
    simp only [hne, false_and, n1, n2, false_or]

/-- Leaves other than `ℓ`, grouped by divergence depth. -/
theorem sum_off_leaf (G : Fin 32 → ℚ) (ℓ : Fin 32) :
    ∑ ℓ' : Fin 32, (if ℓ' = ℓ then 0 else G ℓ') =
      ∑ j : Fin 5, ∑ ℓ' : Fin 32, (if divergesAt j ℓ' ℓ then G ℓ' else 0) := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ' _
  by_cases h : ℓ' = ℓ
  · rw [if_pos h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by rw [h]; exact not_divergesAt_self j ℓ)
  · rw [if_neg h]
    obtain ⟨j, hj, huniq⟩ := exists_unique_divergesAt ℓ ℓ' h
    rw [Finset.sum_eq_single j]
    · rw [if_pos hj]
    · intro j' _ hne
      exact if_neg (fun hj' => hne (huniq j' hj'))
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- A depth class of `2^(4-j)` leaves on which `G` is constant. -/
theorem sum_class (G : Fin 32 → ℚ) (ℓ : Fin 32) (j : Fin 5) (g : ℚ)
    (h : ∀ ℓ', divergesAt j ℓ' ℓ → G ℓ' = g) :
    ∑ ℓ' : Fin 32, (if divergesAt j ℓ' ℓ then G ℓ' else 0) = 2 ^ (4 - j.val) * g := by
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun ℓ' hℓ' => h ℓ' (Finset.mem_filter.mp hℓ').2),
    Finset.sum_const, card_divergesAt, nsmul_eq_mul]
  push_cast; ring

/-! ### 4. The canonical pair `(0, canon d)` -/

theorem lf_canon0 (d : Fin 5) : divergesAt d 0 (canon d) := (divergesAt_symm d _ _).mp (canon_div d)

theorem canon_ne_zero (d : Fin 5) : canon d ≠ 0 := fun h => by
  have := canon_div d; rw [h] at this; exact this.2 rfl

theorem sharesPrefix_trans' {j : ℕ} {a b c : Fin 32} (h1 : sharesPrefix j a b) (h2 : sharesPrefix j b c) :
    sharesPrefix j a c := by unfold sharesPrefix at *; rw [h1, h2]

/-- Below the LCA depth the canonical pair is seen alike. -/
theorem lf_low {d j : Fin 5} (hjd : j.val < d.val) {ℓ' : Fin 32} (h : divergesAt j ℓ' 0) :
    divergesAt j ℓ' (canon d) := by
  have hc := canon_div d
  have s0 : sharesPrefix j.val 0 (canon d) :=
    (sharesPrefix_symm _ _ _).mp (sharesPrefix_mono (by omega) (by omega) hc.1)
  have s1 : sharesPrefix (j.val + 1) (canon d) 0 := sharesPrefix_mono (by omega) (by omega) hc.1
  refine ⟨sharesPrefix_trans' h.1 s0, fun h' => h.2 (sharesPrefix_trans' h' s1)⟩

/-- A leaf on target 1's side (depth `j > d` from `0`) diverges from `canon d` at `d`. -/
theorem lf_side1 {d j : Fin 5} (hdj : d.val < j.val) {ℓ' : Fin 32} (h : divergesAt j ℓ' 0) :
    divergesAt d ℓ' (canon d) := by
  have hc := canon_div d
  have a1 : sharesPrefix (d.val + 1) ℓ' 0 := sharesPrefix_mono (by omega) (by omega) h.1
  have a0 : sharesPrefix d.val ℓ' 0 := sharesPrefix_mono (by omega) (by omega) h.1
  refine ⟨sharesPrefix_trans' a0 ((sharesPrefix_symm _ _ _).mp hc.1), fun h' => hc.2 ?_⟩
  exact sharesPrefix_trans' ((sharesPrefix_symm _ _ _).mp h') a1

/-- A leaf on target 2's side (depth `j > d` from `canon d`) diverges from `0` at `d`. -/
theorem lf_side2 {d j : Fin 5} (hdj : d.val < j.val) {ℓ' : Fin 32} (h : divergesAt j ℓ' (canon d)) :
    divergesAt d ℓ' 0 := by
  have hc := canon_div d
  have a1 : sharesPrefix (d.val + 1) ℓ' (canon d) := sharesPrefix_mono (by omega) (by omega) h.1
  have a0 : sharesPrefix d.val ℓ' (canon d) := sharesPrefix_mono (by omega) (by omega) h.1
  refine ⟨sharesPrefix_trans' a0 hc.1, fun h' => hc.2 ?_⟩
  exact sharesPrefix_trans' ((sharesPrefix_symm _ _ _).mp a1) h'

/-- Binary tree: two leaves diverging from `c` at the same depth `k` share depth `k + 1`. -/
theorem lf_binary {k : Fin 5} {a b c : Fin 32} (ha : divergesAt k a c) (hb : divergesAt k b c) :
    sharesPrefix (k.val + 1) a b := by
  have hk := k.isLt
  unfold divergesAt sharesPrefix at ha hb
  unfold sharesPrefix
  have e : 2 ^ (5 - k.val) = 2 ^ (5 - (k.val + 1)) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at ha hb
  omega

/-- A leaf in `canon d`'s depth-`(d+1)` subtree diverges from `canon d` strictly below `d`. -/
theorem lf_d {d j : Fin 5} {ℓ' : Fin 32} (h : divergesAt j ℓ' (canon d)) (h0 : divergesAt d ℓ' 0) :
    d.val < j.val := by
  have hc := canon_div d
  by_contra hle
  push Not at hle
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have s1 : sharesPrefix (j.val + 1) ℓ' 0 := sharesPrefix_mono (by omega) (by omega) h0.1
    have s2 : sharesPrefix (j.val + 1) 0 (canon d) :=
      (sharesPrefix_symm _ _ _).mp (sharesPrefix_mono (by omega) (by omega) hc.1)
    exact h.2 (sharesPrefix_trans' s1 s2)
  · have hj : j = d := Fin.ext heq
    subst hj
    exact h.2 (lf_binary h0 hc)

/-! ### 5. Clamp bounds (`2^K` probability-1 fallback) -/

section Clamps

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

end Clamps

end ShrincsGolfCandidate.RhoGlue
