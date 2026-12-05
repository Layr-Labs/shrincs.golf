import ShrincsGolfCandidate.RhoB2.PairCount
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
    rw [RhoB2.sum_cons]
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
    rw [RhoB2.sum_cons]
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
theorem reqV_same (ℓ : Fin 64) (x y : Fin 7 → ℕ) (i : Fin 7) : reqV (ℓ, x) (ℓ, y) i ↔ x i ≤ y i := by
  unfold reqV
  by_cases hi : i.val < 6
  · simp only [hi, ↓reduceDIte]
    have hnd : ¬ divergesAt ⟨i.val, hi⟩ ℓ ℓ := fun h => h.2 rfl
    have hsp : sharesPrefix (i.val + 1) ℓ ℓ := rfl
    simp only [hnd, false_or, hsp, true_and]
  · simp only [hi, ↓reduceDIte, true_and]

/-- A visitor leaf diverging at depth `j` from the target leaf: requirement `i` opens outright at
`i = j`, by threshold below `j`, never above. -/
theorem reqV_div {j : Fin 6} {ℓ ℓ' : Fin 64} (h : divergesAt j ℓ' ℓ) (x y : Fin 7 → ℕ) (i : Fin 7) :
    reqV (ℓ, x) (ℓ', y) i ↔ (i.val = j.val ∨ (i.val < j.val ∧ x i ≤ y i)) := by
  have hj6 := j.isLt
  unfold reqV
  by_cases hi : i.val < 6
  · simp only [hi, ↓reduceDIte]
    have e1 : divergesAt ⟨i.val, hi⟩ ℓ' ℓ ↔ i.val = j.val := by
      constructor
      · intro h'
        by_contra hne
        exact not_divergesAt_of_ne ℓ' ℓ j ⟨i.val, hi⟩ h (fun e => hne (congrArg Fin.val e)) h'
      · intro e
        have : (⟨i.val, hi⟩ : Fin 6) = j := Fin.ext e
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
theorem sum_off_leaf (G : Fin 64 → ℚ) (ℓ : Fin 64) :
    ∑ ℓ' : Fin 64, (if ℓ' = ℓ then 0 else G ℓ') =
      ∑ j : Fin 6, ∑ ℓ' : Fin 64, (if divergesAt j ℓ' ℓ then G ℓ' else 0) := by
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

/-- A depth class of `2^(5-j)` leaves on which `G` is constant. -/
theorem sum_class (G : Fin 64 → ℚ) (ℓ : Fin 64) (j : Fin 6) (g : ℚ)
    (h : ∀ ℓ', divergesAt j ℓ' ℓ → G ℓ' = g) :
    ∑ ℓ' : Fin 64, (if divergesAt j ℓ' ℓ then G ℓ' else 0) = 2 ^ (5 - j.val) * g := by
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun ℓ' hℓ' => h ℓ' (Finset.mem_filter.mp hℓ').2),
    Finset.sum_const, card_divergesAt, nsmul_eq_mul]
  push_cast; ring

/-! ### 4. The canonical pair `(0, canon d)` -/

theorem lf_canon0 (d : Fin 6) : divergesAt d 0 (canon d) := (divergesAt_symm d _ _).mp (canon_div d)

theorem canon_ne_zero (d : Fin 6) : canon d ≠ 0 := fun h => by
  have := canon_div d; rw [h] at this; exact this.2 rfl

theorem sharesPrefix_trans' {j : ℕ} {a b c : Fin 64} (h1 : sharesPrefix j a b) (h2 : sharesPrefix j b c) :
    sharesPrefix j a c := by unfold sharesPrefix at *; rw [h1, h2]

/-- Below the LCA depth the canonical pair is seen alike. -/
theorem lf_low {d j : Fin 6} (hjd : j.val < d.val) {ℓ' : Fin 64} (h : divergesAt j ℓ' 0) :
    divergesAt j ℓ' (canon d) := by
  have hc := canon_div d
  have s0 : sharesPrefix j.val 0 (canon d) :=
    (sharesPrefix_symm _ _ _).mp (sharesPrefix_mono (by omega) (by omega) hc.1)
  have s1 : sharesPrefix (j.val + 1) (canon d) 0 := sharesPrefix_mono (by omega) (by omega) hc.1
  refine ⟨sharesPrefix_trans' h.1 s0, fun h' => h.2 (sharesPrefix_trans' h' s1)⟩

/-- A leaf on target 1's side (depth `j > d` from `0`) diverges from `canon d` at `d`. -/
theorem lf_side1 {d j : Fin 6} (hdj : d.val < j.val) {ℓ' : Fin 64} (h : divergesAt j ℓ' 0) :
    divergesAt d ℓ' (canon d) := by
  have hc := canon_div d
  have a1 : sharesPrefix (d.val + 1) ℓ' 0 := sharesPrefix_mono (by omega) (by omega) h.1
  have a0 : sharesPrefix d.val ℓ' 0 := sharesPrefix_mono (by omega) (by omega) h.1
  refine ⟨sharesPrefix_trans' a0 ((sharesPrefix_symm _ _ _).mp hc.1), fun h' => hc.2 ?_⟩
  exact sharesPrefix_trans' ((sharesPrefix_symm _ _ _).mp h') a1

/-- A leaf on target 2's side (depth `j > d` from `canon d`) diverges from `0` at `d`. -/
theorem lf_side2 {d j : Fin 6} (hdj : d.val < j.val) {ℓ' : Fin 64} (h : divergesAt j ℓ' (canon d)) :
    divergesAt d ℓ' 0 := by
  have hc := canon_div d
  have a1 : sharesPrefix (d.val + 1) ℓ' (canon d) := sharesPrefix_mono (by omega) (by omega) h.1
  have a0 : sharesPrefix d.val ℓ' (canon d) := sharesPrefix_mono (by omega) (by omega) h.1
  refine ⟨sharesPrefix_trans' a0 hc.1, fun h' => hc.2 ?_⟩
  exact sharesPrefix_trans' ((sharesPrefix_symm _ _ _).mp a1) h'

/-- Binary tree: two leaves diverging from `c` at the same depth `k` share depth `k + 1`. -/
theorem lf_binary {k : Fin 6} {a b c : Fin 64} (ha : divergesAt k a c) (hb : divergesAt k b c) :
    sharesPrefix (k.val + 1) a b := by
  have hk := k.isLt
  unfold divergesAt sharesPrefix at ha hb
  unfold sharesPrefix
  have e : 2 ^ (6 - k.val) = 2 ^ (6 - (k.val + 1)) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at ha hb
  omega

/-- A leaf in `canon d`'s depth-`(d+1)` subtree diverges from `canon d` strictly below `d`. -/
theorem lf_d {d j : Fin 6} {ℓ' : Fin 64} (h : divergesAt j ℓ' (canon d)) (h0 : divergesAt d ℓ' 0) :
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

end ShrincsGolfCandidate.RhoGlue
