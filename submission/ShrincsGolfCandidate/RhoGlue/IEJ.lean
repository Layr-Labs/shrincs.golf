import ShrincsGolfCandidate.RhoGlue.IECounts

/-!
# RHO-GLUE · signed-subset expansion of RHO-B2's `J` count (generic codebook)

`locJ_ie`: for targets at leaves `0` and `canon d` (LCA depth `d`),

`locJ n 0 (canon d) v1 v2 = C(n,v1) C(n-v1,v2) · ∑_{e1,e2} ∑_{SL ⊆ low d} ∑_{S1,S2 ⊆ high d}
   (-1)^(|SL|+|S1|+|S2|) Ac(t1, SL ∪ S1)^v1 · Ac(t2, SL ∪ S2)^v2 · Rj^(n-v1-v2)`

with `t1 = mix(d, e1, e2)`, `t2 = mix(d, e2, e1)` (coordinatewise max below `d`). Inputs: RHO-B2's
`locJ_eq_split` (per-coordinate max identity; coordinate `d` is automatic), the three-family
inclusion–exclusion `ie3`, and the per-leaf-class fail counts `JW1`, `JW2`, `JLow`, `JS1`, `JS2`.
-/

namespace ShrincsGolfCandidate.RhoGlue

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.RhoB2

set_option linter.unusedSectionVars false

/-- Inclusion–exclusion for three requirement families at once (instance-agnostic). -/
theorem ie3 {ι κ : Type*} [Fintype ι] [DecidableEq κ] (TL T1 T2 : Finset κ) (RL R1 R2 : ι → κ → Prop)
    (I : ℚ)
    (hI1 : ((∀ i ∈ TL, ∃ a, RL a i) ∧ (∀ i ∈ T1, ∃ a, R1 a i) ∧ (∀ i ∈ T2, ∃ a, R2 a i)) → I = 1)
    (hI0 : ¬ ((∀ i ∈ TL, ∃ a, RL a i) ∧ (∀ i ∈ T1, ∃ a, R1 a i) ∧ (∀ i ∈ T2, ∃ a, R2 a i)) → I = 0)
    (W : Finset κ × Finset κ × Finset κ → ι → ℚ)
    (hW1 : ∀ t a, ((∀ i ∈ t.1, ¬ RL a i) ∧ (∀ i ∈ t.2.1, ¬ R1 a i) ∧ (∀ i ∈ t.2.2, ¬ R2 a i)) → W t a = 1)
    (hW0 : ∀ t a, ¬ ((∀ i ∈ t.1, ¬ RL a i) ∧ (∀ i ∈ t.2.1, ¬ R1 a i) ∧ (∀ i ∈ t.2.2, ¬ R2 a i)) →
      W t a = 0) :
    I = ∑ t ∈ TL.powerset ×ˢ (T1.powerset ×ˢ T2.powerset),
      (-1 : ℚ) ^ (t.1.card + t.2.1.card + t.2.2.card) * ∏ a, W t a := by
  classical
  have hL := ie_indicator' TL RL (if ∀ i ∈ TL, ∃ a, RL a i then (1 : ℚ) else 0) (fun h => if_pos h)
    (fun h => if_neg h) (fun S a => if ∀ i ∈ S, ¬ RL a i then (1 : ℚ) else 0) (fun _ _ h => if_pos h)
    (fun _ _ h => if_neg h)
  have h1 := ie_indicator' T1 R1 (if ∀ i ∈ T1, ∃ a, R1 a i then (1 : ℚ) else 0) (fun h => if_pos h)
    (fun h => if_neg h) (fun S a => if ∀ i ∈ S, ¬ R1 a i then (1 : ℚ) else 0) (fun _ _ h => if_pos h)
    (fun _ _ h => if_neg h)
  have h2 := ie_indicator' T2 R2 (if ∀ i ∈ T2, ∃ a, R2 a i then (1 : ℚ) else 0) (fun h => if_pos h)
    (fun h => if_neg h) (fun S a => if ∀ i ∈ S, ¬ R2 a i then (1 : ℚ) else 0) (fun _ _ h => if_pos h)
    (fun _ _ h => if_neg h)
  have eI : I = (if ∀ i ∈ TL, ∃ a, RL a i then (1 : ℚ) else 0) *
      (if ∀ i ∈ T1, ∃ a, R1 a i then (1 : ℚ) else 0) * (if ∀ i ∈ T2, ∃ a, R2 a i then (1 : ℚ) else 0) := by
    by_cases hA : ∀ i ∈ TL, ∃ a, RL a i
    · by_cases hB : ∀ i ∈ T1, ∃ a, R1 a i
      · by_cases hD : ∀ i ∈ T2, ∃ a, R2 a i
        · rw [hI1 ⟨hA, hB, hD⟩, if_pos hA, if_pos hB, if_pos hD]; ring
        · rw [hI0 (fun h => hD h.2.2), if_neg hD]; ring
      · rw [hI0 (fun h => hB h.2.1), if_neg hB]; ring
    · rw [hI0 (fun h => hA h.1), if_neg hA]; ring
  rw [eI, hL, h1, h2, mul_assoc, Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl; intro SL _
  rw [Finset.sum_mul_sum, Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S2 _
  have hW : ∀ a, W (SL, S1, S2) a = (if ∀ i ∈ SL, ¬ RL a i then (1 : ℚ) else 0) *
      (if ∀ i ∈ S1, ¬ R1 a i then (1 : ℚ) else 0) * (if ∀ i ∈ S2, ¬ R2 a i then (1 : ℚ) else 0) := by
    intro a
    by_cases hA : ∀ i ∈ SL, ¬ RL a i
    · by_cases hB : ∀ i ∈ S1, ¬ R1 a i
      · by_cases hD : ∀ i ∈ S2, ¬ R2 a i
        · rw [hW1 (SL, S1, S2) a ⟨hA, hB, hD⟩, if_pos hA, if_pos hB, if_pos hD]; ring
        · rw [hW0 (SL, S1, S2) a (fun h => hD h.2.2), if_neg hD]; ring
      · rw [hW0 (SL, S1, S2) a (fun h => hB h.2.1), if_neg hB]; ring
    · rw [hW0 (SL, S1, S2) a (fun h => hA h.1), if_neg hA]; ring
  rw [Finset.prod_congr rfl (fun a _ => hW a), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    pow_add, pow_add]
  ring

theorem mix_lo {d : Fin 5} (x1 x2 : Fin 6 → ℕ) {i : Fin 6} (h : i.val < d.val) :
    mixvG d x1 x2 i = vmax x1 x2 i := by
  simp [mixvG, vmax, h]

theorem mix_lo' {d : Fin 5} (x1 x2 : Fin 6 → ℕ) {i : Fin 6} (h : i.val < d.val) :
    mixvG d x2 x1 i = vmax x1 x2 i := by
  simp [mixvG, vmax, h, max_comm]

theorem mix_hi {d : Fin 5} (x1 x2 : Fin 6 → ℕ) {i : Fin 6} (h : ¬ i.val < d.val) :
    mixvG d x1 x2 i = x1 i := by
  simp [mixvG, h]

theorem castSucc_eq_of_val {j : Fin 5} {i : Fin 6} (e : i.val = j.val) : Fin.castSucc j = i :=
  Fin.ext (by simp [e])

theorem Rj_cast (A : AFun) (d : Fin 5) (t1 t2 : Fin 6 → ℕ) (SL S1 S2 : Finset (Fin 6)) :
    (RjA A d t1 t2 SL S1 S2 : ℚ) = ∑ j : Fin 5,
      if j.val < d.val then
        ((if Fin.castSucc j ∈ SL then 0 else 2 ^ (4 - j.val) * A t1 (SL.filter fun i => i.val < j.val) : ℕ) : ℚ)
      else if d.val < j.val then
        ((if Fin.castSucc j ∈ S1 then 0 else
            2 ^ (4 - j.val) * A t1 ((SL ∪ S1).filter fun i => i.val < j.val) : ℕ) : ℚ) +
        ((if Fin.castSucc j ∈ S2 then 0 else
            2 ^ (4 - j.val) * A t2 ((SL ∪ S2).filter fun i => i.val < j.val) : ℕ) : ℚ)
      else 0 := by
  unfold RjA
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl; intro j _
  by_cases h1 : j.val < d.val
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : d.val < j.val
    · rw [if_pos h2, if_pos h2, Nat.cast_add]
    · rw [if_neg h2, if_neg h2, Nat.cast_zero]

theorem pow_ite_cast (k : ℕ) (c : Prop) [Decidable c] (a : ℕ) :
    (2 : ℚ) ^ k * ((if c then 0 else a : ℕ) : ℚ) = ((if c then 0 else 2 ^ k * a : ℕ) : ℚ) := by
  split_ifs <;> push_cast <;> ring

section Gen

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)

/-- `[prior y fails SL (virtual target (0, max)), S1 (target 1 at 0), S2 (target 2 at canon d)]`. -/
def wJ (d : Fin 5) (x1 x2 : Fin 6 → ℕ) (t : Finset (Fin 6) × Finset (Fin 6) × Finset (Fin 6)) (y : LR C) : ℚ :=
  if (∀ i ∈ t.1, ¬ reqV (0, vmax x1 x2) (y.1, dig y.2) i) ∧ (∀ i ∈ t.2.1, ¬ reqV (0, x1) (y.1, dig y.2) i) ∧
      (∀ i ∈ t.2.2, ¬ reqV (canon d, x2) (y.1, dig y.2) i) then 1 else 0

variable (d : Fin 5) (x1 x2 : Fin 6 → ℕ) (SL S1 S2 : Finset (Fin 6))
  (hSL : ∀ i ∈ SL, i.val < d.val) (hS1 : ∀ i ∈ S1, d.val < i.val) (hS2 : ∀ i ∈ S2, d.val < i.val)

include hSL hS1 hS2

/-- Leaf `0` (target 1's leaf). -/
theorem JW1 :
    ∑ y : LR C, (if y.1 = 0 then wJ dig d x1 x2 (SL, S1, S2) y else 0) =
      (AcG dig (mixvG d x1 x2) (SL ∪ S1) : ℚ) := by
  rw [sum_leaf_eq]
  unfold wJ AcG
  apply sum_ind_card
  intro c
  simp only [reqV_same, reqV_div (lf_canon0 d), not_le]
  constructor
  · rintro ⟨hL, h1, -⟩ i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [mix_lo x1 x2 (hSL i hi)]; exact hL i hi
    · have hn : ¬ i.val < d.val := by have := hS1 i hi; omega
      rw [mix_hi x1 x2 hn]; exact h1 i hi
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (Finset.mem_union_left _ hi); rwa [mix_lo x1 x2 (hSL i hi)] at this
    · have hn : ¬ i.val < d.val := by have := hS1 i hi; omega
      have := h i (Finset.mem_union_right _ hi); rwa [mix_hi x1 x2 hn] at this
    · have := hS2 i hi; omega

/-- Leaf `canon d` (target 2's leaf). -/
theorem JW2 :
    ∑ y : LR C, (if y.1 = canon d then wJ dig d x1 x2 (SL, S1, S2) y else 0) =
      (AcG dig (mixvG d x2 x1) (SL ∪ S2) : ℚ) := by
  rw [sum_leaf_eq]
  unfold wJ AcG
  apply sum_ind_card
  intro c
  simp only [reqV_same, reqV_div (canon_div d), not_le]
  constructor
  · rintro ⟨hL, -, h2⟩ i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [mix_lo' x1 x2 (hSL i hi)]
      have := hL i hi
      have := hSL i hi
      omega
    · have hn : ¬ i.val < d.val := by have := hS2 i hi; omega
      rw [mix_hi x2 x1 hn]; exact h2 i hi
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (Finset.mem_union_left _ hi)
      rw [mix_lo' x1 x2 (hSL i hi)] at this
      have := hSL i hi
      omega
    · have := hS1 i hi; omega
    · have hn : ¬ i.val < d.val := by have := hS2 i hi; omega
      have := h i (Finset.mem_union_right _ hi); rwa [mix_hi x2 x1 hn] at this

/-- Leaves above the LCA (depth `j < d` from both targets). -/
theorem JLow {j : Fin 5} (hjd : j.val < d.val) {ℓ' : Fin 32} (h0 : divergesAt j ℓ' 0) :
    ∑ c : C, wJ dig d x1 x2 (SL, S1, S2) (ℓ', c) =
      ((if Fin.castSucc j ∈ SL then 0 else
        AcG dig (mixvG d x1 x2) (SL.filter fun i => i.val < j.val) : ℕ) : ℚ) := by
  have hc := lf_low hjd h0
  unfold wJ AcG
  apply sum_ind_card'
  intro c
  simp only [reqV_div h0, reqV_div hc]
  constructor
  · rintro ⟨hL, -, -⟩
    refine ⟨fun hm => hL _ hm (Or.inl (by simp)), fun i hi => ?_⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    rw [mix_lo x1 x2 (by omega : i.val < d.val)]
    have := hL i hi1
    omega
  · rintro ⟨hm, hf⟩
    refine ⟨fun i hi hor => ?_, fun i hi hor => ?_, fun i hi hor => ?_⟩
    · rcases hor with e | ⟨hlt, hle⟩
      · exact hm (by rw [castSucc_eq_of_val e]; exact hi)
      · have := hf i (Finset.mem_filter.mpr ⟨hi, hlt⟩)
        rw [mix_lo x1 x2 (by omega : i.val < d.val)] at this
        omega
    · have := hS1 i hi; omega
    · have := hS2 i hi; omega

/-- Target 1's side: depth `j > d` from leaf `0`. -/
theorem JS1 {j : Fin 5} (hdj : d.val < j.val) {ℓ' : Fin 32} (h0 : divergesAt j ℓ' 0) :
    ∑ c : C, wJ dig d x1 x2 (SL, S1, S2) (ℓ', c) =
      ((if Fin.castSucc j ∈ S1 then 0 else
        AcG dig (mixvG d x1 x2) ((SL ∪ S1).filter fun i => i.val < j.val) : ℕ) : ℚ) := by
  have hc := lf_side1 hdj h0
  unfold wJ AcG
  apply sum_ind_card'
  intro c
  simp only [reqV_div h0, reqV_div hc]
  constructor
  · rintro ⟨hL, h1, -⟩
    refine ⟨fun hm => h1 _ hm (Or.inl (by simp)), fun i hi => ?_⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    rcases Finset.mem_union.mp hi1 with hi1 | hi1
    · have hid := hSL i hi1
      rw [mix_lo x1 x2 hid]
      have := hL i hi1
      omega
    · have hn : ¬ i.val < d.val := by have := hS1 i hi1; omega
      rw [mix_hi x1 x2 hn]
      have := h1 i hi1
      omega
  · rintro ⟨hm, hf⟩
    refine ⟨fun i hi hor => ?_, fun i hi hor => ?_, fun i hi hor => ?_⟩
    · have hid := hSL i hi
      rcases hor with e | ⟨hlt, hle⟩
      · omega
      · have := hf i (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi, hlt⟩)
        rw [mix_lo x1 x2 hid] at this
        omega
    · rcases hor with e | ⟨hlt, hle⟩
      · exact hm (by rw [castSucc_eq_of_val e]; exact hi)
      · have hn : ¬ i.val < d.val := by have := hS1 i hi; omega
        have := hf i (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi, hlt⟩)
        rw [mix_hi x1 x2 hn] at this
        omega
    · have := hS2 i hi; omega

/-- Target 2's side: depth `j > d` from leaf `canon d`. -/
theorem JS2 {j : Fin 5} (hdj : d.val < j.val) {ℓ' : Fin 32} (hc : divergesAt j ℓ' (canon d)) :
    ∑ c : C, wJ dig d x1 x2 (SL, S1, S2) (ℓ', c) =
      ((if Fin.castSucc j ∈ S2 then 0 else
        AcG dig (mixvG d x2 x1) ((SL ∪ S2).filter fun i => i.val < j.val) : ℕ) : ℚ) := by
  have h0 := lf_side2 hdj hc
  unfold wJ AcG
  apply sum_ind_card'
  intro c
  simp only [reqV_div h0, reqV_div hc]
  constructor
  · rintro ⟨hL, -, h2⟩
    refine ⟨fun hm => h2 _ hm (Or.inl (by simp)), fun i hi => ?_⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    rcases Finset.mem_union.mp hi1 with hi1 | hi1
    · have hid := hSL i hi1
      rw [mix_lo' x1 x2 hid]
      have := hL i hi1
      omega
    · have hn : ¬ i.val < d.val := by have := hS2 i hi1; omega
      rw [mix_hi x2 x1 hn]
      have := h2 i hi1
      omega
  · rintro ⟨hm, hf⟩
    refine ⟨fun i hi hor => ?_, fun i hi hor => ?_, fun i hi hor => ?_⟩
    · have hid := hSL i hi
      rcases hor with e | ⟨hlt, hle⟩
      · omega
      · have := hf i (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi, by omega⟩)
        rw [mix_lo' x1 x2 hid] at this
        omega
    · have := hS1 i hi; omega
    · rcases hor with e | ⟨hlt, hle⟩
      · exact hm (by rw [castSucc_eq_of_val e]; exact hi)
      · have hn : ¬ i.val < d.val := by have := hS2 i hi; omega
        have := hf i (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi, hlt⟩)
        rw [mix_hi x2 x1 hn] at this
        omega

/-- The other 30 leaves: the free-visitor fail count is `Rj`. -/
theorem JW0 :
    ∑ y : LR C, (if ¬ y.1 = 0 ∧ ¬ y.1 = canon d then wJ dig d x1 x2 (SL, S1, S2) y else 0) =
      (RjA (AcG dig) d (mixvG d x1 x2) (mixvG d x2 x1) SL S1 S2 : ℚ) := by
  have step1 : ∑ y : LR C, (if ¬ y.1 = 0 ∧ ¬ y.1 = canon d then wJ dig d x1 x2 (SL, S1, S2) y else 0) =
      ∑ ℓ' : Fin 32, (if ℓ' = 0 then 0 else
        (if ℓ' = canon d then 0 else ∑ c : C, wJ dig d x1 x2 (SL, S1, S2) (ℓ', c))) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ℓ' _
    by_cases h0 : ℓ' = 0
    · simp [h0]
    · by_cases h1 : ℓ' = canon d <;> simp [h0, h1]
  rw [step1, sum_off_leaf, Rj_cast]
  -- per-depth class sums
  have hne : ∀ (j : Fin 5) (ℓ' : Fin 32), j ≠ d → divergesAt j ℓ' 0 → ℓ' ≠ canon d := by
    intro j ℓ' hj h e
    rw [e] at h
    exact not_divergesAt_of_ne (canon d) 0 d j (canon_div d) hj h
  set V : ℚ := ∑ j : Fin 5, if d.val < j.val then
      ((if Fin.castSucc j ∈ S2 then 0 else
        2 ^ (4 - j.val) * AcG dig (mixvG d x2 x1) ((SL ∪ S2).filter fun i => i.val < j.val) : ℕ) : ℚ)
    else 0 with hV
  have T : ∀ j : Fin 5, ∑ ℓ' : Fin 32, (if divergesAt j ℓ' 0 then
        (if ℓ' = canon d then 0 else ∑ c : C, wJ dig d x1 x2 (SL, S1, S2) (ℓ', c)) else 0) =
      if j.val < d.val then
        ((if Fin.castSucc j ∈ SL then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x1 x2) (SL.filter fun i => i.val < j.val) : ℕ) : ℚ)
      else if d.val < j.val then
        ((if Fin.castSucc j ∈ S1 then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x1 x2) ((SL ∪ S1).filter fun i => i.val < j.val) : ℕ) : ℚ)
      else V := by
    intro j
    rcases lt_trichotomy j.val d.val with hlt | heq | hgt
    · rw [if_pos hlt, ← pow_ite_cast]
      apply sum_class _ 0 j
      intro ℓ' h
      have hjd : j ≠ d := fun e => by rw [e] at hlt; omega
      rw [if_neg (hne j ℓ' hjd h)]
      exact JLow dig d x1 x2 SL S1 S2 hSL hS1 hS2 hlt h
    · have hj : j = d := Fin.ext heq
      subst hj
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
      have e1 : ∑ ℓ' : Fin 32, (if divergesAt j ℓ' 0 then
          (if ℓ' = canon j then 0 else ∑ c : C, wJ dig j x1 x2 (SL, S1, S2) (ℓ', c)) else 0) =
          ∑ ℓ' : Fin 32, (if ℓ' = canon j then 0 else
            (if divergesAt j ℓ' 0 then ∑ c : C, wJ dig j x1 x2 (SL, S1, S2) (ℓ', c) else 0)) := by
        apply Finset.sum_congr rfl; intro ℓ' _
        by_cases h1 : ℓ' = canon j <;> by_cases h2 : divergesAt j ℓ' 0 <;> simp [h1, h2]
      rw [e1, sum_off_leaf, hV]
      apply Finset.sum_congr rfl; intro j' _
      by_cases hj' : j.val < j'.val
      · rw [if_pos hj', ← pow_ite_cast]
        apply sum_class _ (canon j) j'
        intro ℓ' h
        rw [if_pos (lf_side2 hj' h)]
        exact JS2 dig j x1 x2 SL S1 S2 hSL hS1 hS2 hj' h
      · rw [if_neg hj']
        have := sum_class (fun ℓ' => if divergesAt j ℓ' 0 then
          ∑ c : C, wJ dig j x1 x2 (SL, S1, S2) (ℓ', c) else 0) (canon j) j' 0
          (fun ℓ' h => if_neg (fun h0 => hj' (lf_d h h0)))
        rw [this, mul_zero]
    · have hjd : ¬ j.val < d.val := by omega
      rw [if_neg hjd, if_pos hgt, ← pow_ite_cast]
      apply sum_class _ 0 j
      intro ℓ' h
      have hjd' : j ≠ d := fun e => by rw [e] at hgt; omega
      rw [if_neg (hne j ℓ' hjd' h)]
      exact JS1 dig d x1 x2 SL S1 S2 hSL hS1 hS2 hgt h
  rw [Finset.sum_congr rfl (fun j _ => T j)]
  -- regroup: the `j = d` class carries target 2's side
  have hsplit : ∀ j : Fin 5,
      (if j.val < d.val then
        ((if Fin.castSucc j ∈ SL then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x1 x2) (SL.filter fun i => i.val < j.val) : ℕ) : ℚ)
      else if d.val < j.val then
        ((if Fin.castSucc j ∈ S1 then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x1 x2) ((SL ∪ S1).filter fun i => i.val < j.val) : ℕ) : ℚ)
      else V) =
      (if j.val < d.val then
        ((if Fin.castSucc j ∈ SL then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x1 x2) (SL.filter fun i => i.val < j.val) : ℕ) : ℚ)
      else if d.val < j.val then
        ((if Fin.castSucc j ∈ S1 then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x1 x2) ((SL ∪ S1).filter fun i => i.val < j.val) : ℕ) : ℚ) +
        ((if Fin.castSucc j ∈ S2 then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x2 x1) ((SL ∪ S2).filter fun i => i.val < j.val) : ℕ) : ℚ)
      else 0) -
      (if d.val < j.val then
        ((if Fin.castSucc j ∈ S2 then 0 else
          2 ^ (4 - j.val) * AcG dig (mixvG d x2 x1) ((SL ∪ S2).filter fun i => i.val < j.val) : ℕ) : ℚ)
      else 0) + (if j = d then V else 0) := by
    intro j
    rcases lt_trichotomy j.val d.val with hlt | heq | hgt
    · have hjd : j ≠ d := fun e => by rw [e] at hlt; omega
      have hn : ¬ d.val < j.val := by omega
      rw [if_pos hlt, if_pos hlt, if_neg hn, if_neg hjd]; ring
    · have hj : j = d := Fin.ext heq
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos hj]; ring
    · have hjd : j ≠ d := fun e => by rw [e] at hgt; omega
      have hn : ¬ j.val < d.val := by omega
      rw [if_neg hn, if_neg hn, if_pos hgt, if_pos hgt, if_pos hgt, if_neg hjd]; ring
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ d), ← hV]
  ring

omit hSL hS1 hS2

/-- **`J`**: signed-subset expansion for targets at `0` and `canon d`. -/
theorem locJ_ie (n : ℕ) (v1 v2 : ℕ) :
    (locJ dig n 0 (canon d) v1 v2 : ℚ) = (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) *
      ∑ e1 : C, ∑ e2 : C, ∑ SL ∈ (lowG d).powerset, ∑ S1 ∈ (highG d).powerset, ∑ S2 ∈ (highG d).powerset,
        (-1 : ℚ) ^ (SL.card + S1.card + S2.card) *
          (AcG dig (mixvG d (dig e1) (dig e2)) (SL ∪ S1) : ℚ) ^ v1 *
          (AcG dig (mixvG d (dig e2) (dig e1)) (SL ∪ S2) : ℚ) ^ v2 *
          (RjA (AcG dig) d (mixvG d (dig e1) (dig e2)) (mixvG d (dig e2) (dig e1)) SL S1 S2 : ℚ) ^
            (n - v1 - v2) := by
  rw [locJ_eq_split dig n (canon_div d)]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e2 _
  have hdis : ∀ y : LR C, y.1 = 0 → ¬ y.1 = canon d := fun y h1 h2 => canon_ne_zero d (h2.symm.trans h1)
  have ep : ∀ p : Fin n → LR C,
      (if hitL p 0 = v1 ∧ hitL p (canon d) = v2 ∧
          splitCond d.val 0 (canon d) (dig e1) (dig e2) (digP dig p) then (1 : ℚ) else 0) =
      if (∑ i, if (p i).1 = 0 then 1 else 0) = v1 ∧ (∑ i, if (p i).1 = canon d then 1 else 0) = v2 then
        (if splitCond d.val 0 (canon d) (dig e1) (dig e2) (digP dig p) then (1 : ℚ) else 0)
      else 0 := by
    intro p
    unfold hitL
    by_cases h1 : (∑ i, if (p i).1 = 0 then 1 else 0) = v1 ∧ (∑ i, if (p i).1 = canon d then 1 else 0) = v2
    · rw [if_pos h1]
      by_cases hs : splitCond d.val 0 (canon d) (dig e1) (dig e2) (digP dig p)
      · rw [if_pos ⟨h1.1, h1.2, hs⟩, if_pos hs]
      · rw [if_neg (fun h => hs h.2.2), if_neg hs]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  have hInd : ∀ p : Fin n → LR C,
      (if splitCond d.val 0 (canon d) (dig e1) (dig e2) (digP dig p) then (1 : ℚ) else 0) =
        ∑ t ∈ (lowG d).powerset ×ˢ ((highG d).powerset ×ˢ (highG d).powerset),
          (-1 : ℚ) ^ (t.1.card + t.2.1.card + t.2.2.card) * ∏ a, wJ dig d (dig e1) (dig e2) t (p a) := by
    intro p
    exact ie3 (lowG d) (highG d) (highG d)
      (fun a i => reqV (0, vmax (dig e1) (dig e2)) ((p a).1, dig (p a).2) i)
      (fun a i => reqV (0, dig e1) ((p a).1, dig (p a).2) i)
      (fun a i => reqV (canon d, dig e2) ((p a).1, dig (p a).2) i) _
      (fun h => if_pos ⟨fun i hi => h.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
        fun i hi => h.2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
        fun i hi => h.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩)
      (fun h => if_neg (fun hs => h ⟨fun i hi => hs.1 i (Finset.mem_filter.mp hi).2,
        fun i hi => hs.2.1 i (Finset.mem_filter.mp hi).2, fun i hi => hs.2.2 i (Finset.mem_filter.mp hi).2⟩))
      (fun t a => wJ dig d (dig e1) (dig e2) t (p a)) (fun _ _ h => if_pos h) (fun _ _ h => if_neg h)
  rw [Finset.sum_congr rfl (fun p _ => ep p)]
  rw [sum_hits_ie2 (fun y : LR C => y.1 = 0) (fun y : LR C => y.1 = canon d) hdis n v1 v2
    ((lowG d).powerset ×ˢ ((highG d).powerset ×ˢ (highG d).powerset))
    (fun t => (-1 : ℚ) ^ (t.1.card + t.2.1.card + t.2.2.card))
    (fun t y => wJ dig d (dig e1) (dig e2) t y) _ hInd]
  congr 1
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl; intro SL hSLm
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl; intro S1 hS1m
  apply Finset.sum_congr rfl; intro S2 hS2m
  have hSL : ∀ i ∈ SL, i.val < d.val := fun i hi =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hSLm hi)).2
  have hS1 : ∀ i ∈ S1, d.val < i.val := fun i hi =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hS1m hi)).2
  have hS2 : ∀ i ∈ S2, d.val < i.val := fun i hi =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hS2m hi)).2
  try dsimp only
  rw [JW1 dig d (dig e1) (dig e2) SL S1 S2 hSL hS1 hS2, JW2 dig d (dig e1) (dig e2) SL S1 S2 hSL hS1 hS2,
    JW0 dig d (dig e1) (dig e2) SL S1 S2 hSL hS1 hS2]
  ring

end Gen

end ShrincsGolfCandidate.RhoGlue
