import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTermData
import Mathlib.Tactic

/-!
# `Cubic3S` Terminal Row (`SdT2`, `L = 2`, seeded) Exact Local Coverage Soundness

Connects `LocalTerm.lt160` (verified by `decide +kernel` in `LocalTermData.lean`) to the exact
combinatorial probability that `m` priors in a terminal `SdT2` owner tree (`Fin 4` leaves,
`Fin 60` codewords via `termDigit`) cover all 3 requirements (`2` Merkle edges + `1`
leaf guard) of a uniform target `(ℓ*, w*) ∈ Fin 4 × Fin 60`, conditioned on `v` of the `m` priors
landing on `ℓ*` and `m - v` landing uniformly on `Fin 4 \ {ℓ*}`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm

open scoped BigOperators

set_option maxHeartbeats 800000

/-! ### 1. Terminal codeword digits (`Fin 60 → Fin 3 → Nat`) -/

def termCw (i : Fin TERM_N) : Nat × Nat × Nat :=
  termCws.get ⟨i.val, by rw [termCws_length]; exact i.isLt⟩

def termDigit (i : Fin TERM_N) : Fin 3 → Nat
  | ⟨0, _⟩ => (termCw i).1
  | ⟨1, _⟩ => (termCw i).2.1
  | ⟨2, _⟩ => (termCw i).2.2

/-! ### 2. Owner-tree predicates on `Fin 4` (`L = 2`, seeded) -/

/-- Leaves `a, b ∈ Fin 4` share their root-to-depth-`j` tree prefix (`j = 0, 1, 2`). -/
def sharesPrefix2 (j : Nat) (a b : Fin 4) : Prop :=
  a.val / 2 ^ (2 - j) = b.val / 2 ^ (2 - j)

instance (j : Nat) (a b : Fin 4) : Decidable (sharesPrefix2 j a b) := by
  unfold sharesPrefix2; infer_instance

/-- Leaves `a, b ∈ Fin 4` diverge at depth `j ∈ Fin 2` (`j = 0`: root split, `j = 1`: sibling leaf). -/
def divergesAt2 (j : Fin 2) (a b : Fin 4) : Prop :=
  sharesPrefix2 j.val a b ∧ ¬ sharesPrefix2 (j.val + 1) a b

instance (j : Fin 2) (a b : Fin 4) : Decidable (divergesAt2 j a b) := by
  unfold divergesAt2; infer_instance

/-- Other leaves `Fin 4 \ {ℓ*}`. -/
abbrev OtherLeaf2 (target : Fin 4) := {a : Fin 4 // a ≠ target}

theorem card_otherLeaf2 (target : Fin 4) : Fintype.card (OtherLeaf2 target) = 3 := by
  revert target; decide

/-- Prior `(ℓ, a)` covers requirement `i ∈ Fin 3` of target `(ℓ*, w*)` in a terminal `SdT2` owner tree:
    - `i = 0, 1`: Merkle edge at depth `i` (opened if diverging at `i`, or sharing depth `i + 1` with `w*[i] ≤ a[i]`).
    - `i = 2`: leaf guard (opened ONLY at same leaf `ℓ = ℓ*` with `w*[2] ≤ a[2]`; `H_fts_leaf` separates sibling!). -/
def priorCoversTermReq (target prior : Fin 4 × Fin TERM_N) (i : Fin 3) : Prop :=
  if hi : i.val < 2 then
    divergesAt2 ⟨i.val, hi⟩ prior.1 target.1 ∨
      (sharesPrefix2 (i.val + 1) prior.1 target.1 ∧ termDigit target.2 i ≤ termDigit prior.2 i)
  else
    prior.1 = target.1 ∧ termDigit target.2 i ≤ termDigit prior.2 i

instance (target prior : Fin 4 × Fin TERM_N) (i : Fin 3) : Decidable (priorCoversTermReq target prior i) := by
  unfold priorCoversTermReq; infer_instance

/-- Same-leaf prior `a` covers requirement `i` of target `w*` iff `w*[i] ≤ a[i]`. -/
theorem priorCoversTermReq_same (ℓ : Fin 4) (w a : Fin TERM_N) (i : Fin 3) :
    priorCoversTermReq (ℓ, w) (ℓ, a) i ↔ termDigit w i ≤ termDigit a i := by
  unfold priorCoversTermReq
  split_ifs with hi
  · constructor
    · rintro (hdiv | ⟨_, hle⟩)
      · exact absurd rfl hdiv.2
      · exact hle
    · intro hle; exact Or.inr ⟨rfl, hle⟩
  · simp

/-! ### 3. 3-bit Inclusion–Exclusion Identity -/

theorem ie3_bool (b0 b1 b2 : Bool) :
    (if b0 && b1 && b2 then (1 : Int) else 0) =
      1
      - (if !b0 then 1 else 0) - (if !b1 then 1 else 0) - (if !b2 then 1 else 0)
      + (if !b0 && !b1 then 1 else 0) + (if !b0 && !b2 then 1 else 0) + (if !b1 && !b2 then 1 else 0)
      - (if !b0 && !b1 && !b2 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

/-- Does `(same, other)` cover requirement `i` of `(ℓ*, w*)`? -/
def tupleCoversTermReq (ℓ : Fin 4) (w : Fin TERM_N) {v bd : Nat}
    (same : Fin v → Fin TERM_N) (other : Fin bd → OtherLeaf2 ℓ × Fin TERM_N) (i : Fin 3) : Bool :=
  decide ((∃ k : Fin v, priorCoversTermReq (ℓ, w) (ℓ, same k) i) ∨
          (∃ k : Fin bd, priorCoversTermReq (ℓ, w) ((other k).1.1, (other k).2) i))

def tupleCoversTermAll (ℓ : Fin 4) (w : Fin TERM_N) {v bd : Nat}
    (same : Fin v → Fin TERM_N) (other : Fin bd → OtherLeaf2 ℓ × Fin TERM_N) : Bool :=
  tupleCoversTermReq ℓ w same other 0 &&
  tupleCoversTermReq ℓ w same other 1 &&
  tupleCoversTermReq ℓ w same other 2

def failMaskBool (b0 b1 b2 : Bool) (mask : Nat) : Bool :=
  (!maskBit mask 0 || !b0) && (!maskBit mask 1 || !b1) && (!maskBit mask 2 || !b2)

theorem ie3_masks (b0 b1 b2 : Bool) :
    (if b0 && b1 && b2 then (1 : Int) else 0) =
      ((if failMaskBool b0 b1 b2 0 then 1 else 0) +
       (if failMaskBool b0 b1 b2 3 then 1 else 0) +
       (if failMaskBool b0 b1 b2 5 then 1 else 0) +
       (if failMaskBool b0 b1 b2 6 then 1 else 0)) -
      ((if failMaskBool b0 b1 b2 1 then 1 else 0) +
       (if failMaskBool b0 b1 b2 2 then 1 else 0) +
       (if failMaskBool b0 b1 b2 4 then 1 else 0) +
       (if failMaskBool b0 b1 b2 7 then 1 else 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-! ### 4. Exact Counting for Single Same-Leaf and Other-Leaf Priors -/

theorem card_fail_same (w : Fin TERM_N) (mask : Fin 8) :
    (Finset.univ.filter fun a : Fin TERM_N =>
      (!maskBit mask.val 0 || decide (termDigit a 0 < termDigit w 0)) &&
      (!maskBit mask.val 1 || decide (termDigit a 1 < termDigit w 1)) &&
      (!maskBit mask.val 2 || decide (termDigit a 2 < termDigit w 2))).card =
    (cntSameTermTbl.getD w.val #[]).getD mask.val 0 := by
  revert w mask; decide +kernel

theorem card_fail_other (ℓ : Fin 4) (w : Fin TERM_N) (mask : Fin 8) :
    (Finset.univ.filter fun p : OtherLeaf2 ℓ × Fin TERM_N =>
      (!maskBit mask.val 0 || !decide (priorCoversTermReq (ℓ, w) (p.1.1, p.2) 0)) &&
      (!maskBit mask.val 1 || !decide (priorCoversTermReq (ℓ, w) (p.1.1, p.2) 1)) &&
      (!maskBit mask.val 2 || !decide (priorCoversTermReq (ℓ, w) (p.1.1, p.2) 2))).card =
    (cntOtherTermTbl.getD w.val #[]).getD mask.val 0 := by
  have htab : (cntOtherTermTbl.getD w.val #[]).getD mask.val 0 =
      (if !maskBit mask.val 0 then 2 * ((cntSameTermTbl.getD w.val #[]).getD 0 0) else 0) +
      (if !maskBit mask.val 1 then 1 * ((cntSameTermTbl.getD w.val #[]).getD (mask.val &&& 1) 0) else 0) := by
    revert w mask; decide +kernel
  rw [htab, Finset.card_filter, Fintype.sum_prod_type]
  -- Partition OtherLeaf2 ℓ by divergesAt2 0 (card 2) vs divergesAt2 1 (card 1)
  have hdiv_part : ∀ o : OtherLeaf2 ℓ, divergesAt2 0 o.1 ℓ ∨ divergesAt2 1 o.1 ℓ := by
    clear * - ℓ; revert ℓ; decide
  have hdiv_disj : ∀ o : OtherLeaf2 ℓ, ¬ (divergesAt2 0 o.1 ℓ ∧ divergesAt2 1 o.1 ℓ) := by
    clear * - ℓ; revert ℓ; decide
  have hcard0 : (Finset.univ.filter fun o : OtherLeaf2 ℓ => divergesAt2 0 o.1 ℓ).card = 2 := by
    clear * - ℓ; revert ℓ; decide
  have hcard1 : (Finset.univ.filter fun o : OtherLeaf2 ℓ => divergesAt2 1 o.1 ℓ).card = 1 := by
    clear * - ℓ; revert ℓ; decide
  have hnotsp0 : ∀ o : OtherLeaf2 ℓ, divergesAt2 0 o.1 ℓ → ¬ sharesPrefix2 1 o.1 ℓ ∧ ¬ sharesPrefix2 2 o.1 ℓ := by
    clear * - ℓ; revert ℓ; decide
  have hsp1 : ∀ o : OtherLeaf2 ℓ, divergesAt2 1 o.1 ℓ → sharesPrefix2 1 o.1 ℓ ∧ ¬ divergesAt2 0 o.1 ℓ ∧ ¬ sharesPrefix2 2 o.1 ℓ := by
    clear * - ℓ; revert ℓ; decide
  have hinner : ∀ o : OtherLeaf2 ℓ,
      (∑ a : Fin TERM_N,
        if ((!maskBit mask.val 0 || !decide (priorCoversTermReq (ℓ, w) (o.1, a) 0)) &&
            (!maskBit mask.val 1 || !decide (priorCoversTermReq (ℓ, w) (o.1, a) 1)) &&
            (!maskBit mask.val 2 || !decide (priorCoversTermReq (ℓ, w) (o.1, a) 2))) = true then (1 : Nat) else 0) =
      if divergesAt2 0 o.1 ℓ then
        (if !maskBit mask.val 0 then (cntSameTermTbl.getD w.val #[]).getD 0 0 else 0)
      else
        (if !maskBit mask.val 1 then (cntSameTermTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0) := by
    intro o
    have hneq : o.1 ≠ ℓ := o.2
    have hcov2 : ∀ a, ¬ priorCoversTermReq (ℓ, w) (o.1, a) 2 := fun a h => by
      unfold priorCoversTermReq at h; simp at h; exact hneq h.1
    by_cases hd0 : divergesAt2 0 o.1 ℓ
    · rw [if_pos hd0]
      have hcov0 : ∀ a, priorCoversTermReq (ℓ, w) (o.1, a) 0 := fun a => by
        unfold priorCoversTermReq; simp [hd0]
      have hcov1 : ∀ a, ¬ priorCoversTermReq (ℓ, w) (o.1, a) 1 := fun a h => by
        unfold priorCoversTermReq at h; simp at h
        rcases h with hd1 | ⟨hsp, _⟩
        · exact hdiv_disj o ⟨hd0, hd1⟩
        · exact (hnotsp0 o hd0).2 hsp
      by_cases hm0 : maskBit mask.val 0 = true
      · simp [hm0, hcov0]
      · have hm0f : maskBit mask.val 0 = false := by cases h : maskBit mask.val 0 <;> simp_all
        simp only [hm0f, Bool.not_false, ↓reduceIte, Bool.true_or, hcov1, hcov2,
          decide_false, Bool.not_false, Bool.or_true, Bool.and_true]
        have h0 := card_fail_same w ⟨0, by decide⟩
        have hmb0 : maskBit 0 0 = false ∧ maskBit 0 1 = false ∧ maskBit 0 2 = false := by decide
        simp [hmb0.1, hmb0.2.1, hmb0.2.2] at h0
        simp [← h0]
    · rw [if_neg hd0]
      have hd1 : divergesAt2 1 o.1 ℓ := (hdiv_part o).resolve_left hd0
      have hsp := hsp1 o hd1
      have hcov1 : ∀ a, priorCoversTermReq (ℓ, w) (o.1, a) 1 := fun a => by
        unfold priorCoversTermReq; simp [hd1]
      have hcov0 : ∀ a, priorCoversTermReq (ℓ, w) (o.1, a) 0 ↔ termDigit w 0 ≤ termDigit a 0 := fun a => by
        unfold priorCoversTermReq; simp [hsp.1, hsp.2.1]
      by_cases hm1 : maskBit mask.val 1 = true
      · simp [hm1, hcov1]
      · have hm1f : maskBit mask.val 1 = false := by cases h : maskBit mask.val 1 <;> simp_all
        simp only [hm1f, Bool.not_false, ↓reduceIte, Bool.true_or, Bool.and_true, hcov2,
          decide_false, Bool.not_false, Bool.or_true]
        have hm1_lt : (mask.val &&& 1) < 8 := by clear * - mask; revert mask; decide
        have hsame := card_fail_same w ⟨mask.val &&& 1, hm1_lt⟩
        have hbits : maskBit (mask.val &&& 1) 0 = maskBit mask.val 0 ∧
            maskBit (mask.val &&& 1) 1 = false ∧ maskBit (mask.val &&& 1) 2 = false := by
          clear * - mask; revert mask; decide
        rw [← hsame, Finset.card_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [hbits.1, hbits.2.1, hbits.2.2, Bool.not_false, Bool.true_or, Bool.and_true, hcov0]
        by_cases hle : termDigit w 0 ≤ termDigit a 0
        · simp [hle, show ¬ (termDigit a 0 < termDigit w 0) by omega]
        · simp [hle, show termDigit a 0 < termDigit w 0 by omega]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o : OtherLeaf2 ℓ => divergesAt2 0 o.1 ℓ)]
  have h1 : (∑ o ∈ Finset.univ.filter (fun o : OtherLeaf2 ℓ => divergesAt2 0 o.1 ℓ),
      if divergesAt2 0 o.1 ℓ then (if !maskBit mask.val 0 then (cntSameTermTbl.getD w.val #[]).getD 0 0 else 0)
      else (if !maskBit mask.val 1 then (cntSameTermTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0)) =
      2 * (if !maskBit mask.val 0 then (cntSameTermTbl.getD w.val #[]).getD 0 0 else 0) := by
    rw [Finset.sum_congr rfl (fun o ho => if_pos (Finset.mem_filter.mp ho).2), Finset.sum_const, hcard0]
    simp [mul_comm]
  have h2 : (∑ o ∈ Finset.univ.filter (fun o : OtherLeaf2 ℓ => ¬ divergesAt2 0 o.1 ℓ),
      if divergesAt2 0 o.1 ℓ then (if !maskBit mask.val 0 then (cntSameTermTbl.getD w.val #[]).getD 0 0 else 0)
      else (if !maskBit mask.val 1 then (cntSameTermTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0)) =
      1 * (if !maskBit mask.val 1 then (cntSameTermTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0) := by
    have hfilt : Finset.univ.filter (fun o : OtherLeaf2 ℓ => ¬ divergesAt2 0 o.1 ℓ) =
        Finset.univ.filter (fun o : OtherLeaf2 ℓ => divergesAt2 1 o.1 ℓ) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (hdiv_part o).resolve_left h, fun h1 h0 => hdiv_disj o ⟨h0, h1⟩⟩
    rw [Finset.sum_congr rfl (fun o ho => if_neg (Finset.mem_filter.mp ho).2), hfilt,
      Finset.sum_const, hcard1]
    simp
  rw [h1, h2]
  split_ifs <;> ring

/-- Failure on `mask` for `(same, other)` factors into independent per-prior failure predicates. -/
theorem failMask_iff (ℓ : Fin 4) (w : Fin TERM_N) {v bd : Nat}
    (same : Fin v → Fin TERM_N) (other : Fin bd → OtherLeaf2 ℓ × Fin TERM_N) (mask : Fin 8) :
    failMaskBool (tupleCoversTermReq ℓ w same other 0)
                 (tupleCoversTermReq ℓ w same other 1)
                 (tupleCoversTermReq ℓ w same other 2) mask.val = true ↔
    (∀ k : Fin v,
      ((!maskBit mask.val 0 || decide (termDigit (same k) 0 < termDigit w 0)) &&
       (!maskBit mask.val 1 || decide (termDigit (same k) 1 < termDigit w 1)) &&
       (!maskBit mask.val 2 || decide (termDigit (same k) 2 < termDigit w 2))) = true) ∧
    (∀ k : Fin bd,
      ((!maskBit mask.val 0 || !decide (priorCoversTermReq (ℓ, w) ((other k).1.1, (other k).2) 0)) &&
       (!maskBit mask.val 1 || !decide (priorCoversTermReq (ℓ, w) ((other k).1.1, (other k).2) 1)) &&
       (!maskBit mask.val 2 || !decide (priorCoversTermReq (ℓ, w) ((other k).1.1, (other k).2) 2))) = true) := by
  simp only [failMaskBool, tupleCoversTermReq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_or, not_exists,
    priorCoversTermReq_same, not_le]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨fun k => ⟨⟨?_, ?_⟩, ?_⟩, fun k => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rcases h0 with h | ⟨hs, _⟩; exact Or.inl h; exact Or.inr (hs k)
    · rcases h1 with h | ⟨hs, _⟩; exact Or.inl h; exact Or.inr (hs k)
    · rcases h2 with h | ⟨hs, _⟩; exact Or.inl h; exact Or.inr (hs k)
    · rcases h0 with h | ⟨_, ho⟩; exact Or.inl h; exact Or.inr (ho k)
    · rcases h1 with h | ⟨_, ho⟩; exact Or.inl h; exact Or.inr (ho k)
    · rcases h2 with h | ⟨_, ho⟩; exact Or.inl h; exact Or.inr (ho k)
  · rintro ⟨hs, ho⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hm : maskBit mask.val 0 = false
      · exact Or.inl hm
      · exact Or.inr ⟨fun k => (hs k).1.1.resolve_left hm, fun k => (ho k).1.1.resolve_left hm⟩
    · by_cases hm : maskBit mask.val 1 = false
      · exact Or.inl hm
      · exact Or.inr ⟨fun k => (hs k).1.2.resolve_left hm, fun k => (ho k).1.2.resolve_left hm⟩
    · by_cases hm : maskBit mask.val 2 = false
      · exact Or.inl hm
      · exact Or.inr ⟨fun k => (hs k).2.resolve_left hm, fun k => (ho k).2.resolve_left hm⟩

theorem card_failMask_eq (ℓ : Fin 4) (w : Fin TERM_N) (v bd : Nat) (mask : Fin 8) :
    (Finset.univ.filter fun p : (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) =>
      failMaskBool (tupleCoversTermReq ℓ w p.1 p.2 0)
                   (tupleCoversTermReq ℓ w p.1 p.2 1)
                   (tupleCoversTermReq ℓ w p.1 p.2 2) mask.val = true).card =
    ((cntSameTermTbl.getD w.val #[]).getD mask.val 0) ^ v *
    ((cntOtherTermTbl.getD w.val #[]).getD mask.val 0) ^ bd := by
  let Ps : Fin TERM_N → Bool := fun a =>
    (!maskBit mask.val 0 || decide (termDigit a 0 < termDigit w 0)) &&
    (!maskBit mask.val 1 || decide (termDigit a 1 < termDigit w 1)) &&
    (!maskBit mask.val 2 || decide (termDigit a 2 < termDigit w 2))
  let Po : OtherLeaf2 ℓ × Fin TERM_N → Bool := fun p =>
    (!maskBit mask.val 0 || !decide (priorCoversTermReq (ℓ, w) (p.1.1, p.2) 0)) &&
    (!maskBit mask.val 1 || !decide (priorCoversTermReq (ℓ, w) (p.1.1, p.2) 1)) &&
    (!maskBit mask.val 2 || !decide (priorCoversTermReq (ℓ, w) (p.1.1, p.2) 2))
  have hset :
      (Finset.univ.filter fun p : (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) =>
        failMaskBool (tupleCoversTermReq ℓ w p.1 p.2 0)
                     (tupleCoversTermReq ℓ w p.1 p.2 1)
                     (tupleCoversTermReq ℓ w p.1 p.2 2) mask.val = true) =
      (Fintype.piFinset fun _ : Fin v => Finset.univ.filter fun a => Ps a = true) ×ˢ
      (Fintype.piFinset fun _ : Fin bd => Finset.univ.filter fun q => Po q = true) := by
    ext ⟨same, other⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Fintype.mem_piFinset, failMask_iff, Ps, Po]
  rw [hset, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [card_fail_same w mask, card_fail_other ℓ w mask]

/-! ### 5. Exact Coverage Count, Probability, and `lt160` Upper Bound -/

/-- Exact count of covered `(w*, same, other)` configurations for target leaf `ℓ`, `v` same-leaf priors, `bd` other-leaf priors. -/
def termCovCount (ℓ : Fin 4) (v bd : Nat) : Nat :=
  (Finset.univ.filter fun t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N) =>
    tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true).card

theorem termCovCount_zero_same (ℓ : Fin 4) (bd : Nat) : termCovCount ℓ 0 bd = 0 := by
  unfold termCovCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨w, same, other⟩ _
  simp only [tupleCoversTermAll, tupleCoversTermReq, Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro _
  rintro (⟨k, _⟩ | ⟨k, h⟩)
  · exact Fin.elim0 k
  · unfold priorCoversTermReq at h
    simp only [show ¬ ((2 : Fin 3).val < 2) by decide, ↓reduceDIte] at h
    exact (other k).1.2 h.1

theorem mbivTermSpec_eq_sum (v bd : Nat) (mask : Fin 8) :
    mbivTermSpec v bd mask.val =
      ∑ w : Fin TERM_N,
        ((cntSameTermTbl.getD w.val #[]).getD mask.val 0) ^ v *
        ((cntOtherTermTbl.getD w.val #[]).getD mask.val 0) ^ bd := by
  unfold mbivTermSpec
  have hfold : ∀ (n : Nat) (f : Nat → Nat),
      (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  rw [hfold, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem termCovCount_ie (ℓ : Fin 4) (v bd : Nat) :
    (termCovCount ℓ v bd : Int) =
      ((mbivTermSpec v bd 0 + mbivTermSpec v bd 3 + mbivTermSpec v bd 5 + mbivTermSpec v bd 6 : Nat) : Int) -
      ((mbivTermSpec v bd 1 + mbivTermSpec v bd 2 + mbivTermSpec v bd 4 + mbivTermSpec v bd 7 : Nat) : Int) := by
  have hcnt : ∀ (α : Type) [Fintype α] (P : α → Bool),
      ((Finset.univ.filter fun x => P x = true).card : Int) = ∑ x : α, if P x then (1 : Int) else 0 := by
    intro α _ P
    rw [Finset.sum_boole]
  rw [termCovCount, hcnt]
  have hsum_ie : (∑ t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N),
        if tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true then (1 : Int) else 0) =
      ∑ t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N),
        (((if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 0 then (1 : Int) else 0) +
          (if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 3 then 1 else 0) +
          (if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 5 then 1 else 0) +
          (if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 6 then 1 else 0)) -
         ((if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 1 then 1 else 0) +
          (if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 2 then 1 else 0) +
          (if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 4 then 1 else 0) +
          (if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1) (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) 7 then 1 else 0))) :=
    Finset.sum_congr rfl fun t _ => ie3_masks _ _ _
  rw [hsum_ie, Finset.sum_sub_distrib]
  have hmask : ∀ (m : Fin 8),
      (∑ t : Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N),
        if failMaskBool (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 0)
                        (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 1)
                        (tupleCoversTermReq ℓ t.1 t.2.1 t.2.2 2) m.val then (1 : Int) else 0) =
      (mbivTermSpec v bd m.val : Int) := by
    intro m
    rw [Fintype.sum_prod_type]
    have hinner : ∀ w : Fin TERM_N,
        (∑ p : (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N),
          if failMaskBool (tupleCoversTermReq ℓ w p.1 p.2 0)
                          (tupleCoversTermReq ℓ w p.1 p.2 1)
                          (tupleCoversTermReq ℓ w p.1 p.2 2) m.val then (1 : Int) else 0) =
        (((cntSameTermTbl.getD w.val #[]).getD m.val 0) ^ v *
         ((cntOtherTermTbl.getD w.val #[]).getD m.val 0) ^ bd : Nat) := by
      intro w
      rw [← hcnt, card_failMask_eq ℓ w v bd m]
    simp_rw [hinner, ← Nat.cast_sum, ← mbivTermSpec_eq_sum v bd m]
  simp only [Finset.sum_add_distrib]
  have h0 := hmask ⟨0, by decide⟩; have h1 := hmask ⟨1, by decide⟩
  have h2 := hmask ⟨2, by decide⟩; have h3 := hmask ⟨3, by decide⟩
  have h4 := hmask ⟨4, by decide⟩; have h5 := hmask ⟨5, by decide⟩
  have h6 := hmask ⟨6, by decide⟩; have h7 := hmask ⟨7, by decide⟩
  push_cast
  linarith

/-- Exact rational local coverage probability for a terminal `SdT2` owner tree (`m` priors, `v` on target leaf). -/
def probTermCov (ℓ : Fin 4) (m v : Nat) : ℚ :=
  (termCovCount ℓ v (m - v) : ℚ) / ((60 * 60 ^ v * 180 ^ (m - v) : Nat) : ℚ)

theorem termCovCount_le_den (ℓ : Fin 4) (v bd : Nat) :
    termCovCount ℓ v bd ≤ 60 * 60 ^ v * 180 ^ bd := by
  unfold termCovCount
  calc (Finset.univ.filter _).card
      ≤ Fintype.card (Fin TERM_N × (Fin v → Fin TERM_N) × (Fin bd → OtherLeaf2 ℓ × Fin TERM_N)) :=
        Finset.card_le_univ _
    _ = 60 * 60 ^ v * 180 ^ bd := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
          card_otherLeaf2 ℓ]
        unfold TERM_N; ring

theorem probTermCov_nonneg (ℓ : Fin 4) (m v : Nat) : 0 ≤ probTermCov ℓ m v := by
  unfold probTermCov; positivity

theorem probTermCov_le_one (ℓ : Fin 4) (m v : Nat) : probTermCov ℓ m v ≤ 1 := by
  unfold probTermCov
  rw [div_le_one (by positivity)]
  exact_mod_cast termCovCount_le_den ℓ v (m - v)

theorem probTermCov_le_lt160 (ℓ : Fin 4) (m v : Nat) (hvm : v ≤ m) :
    probTermCov ℓ m v ≤ (lt160 m v : ℚ) / (SCALE_160 : ℚ) := by
  by_cases hm : m ≤ TERM_M_CAP
  · have hchk : checkLtEntry m v = true := by
      have h1 := List.all_eq_true.mp checkLtAll m (List.mem_range.mpr (by unfold TERM_M_CAP at hm; omega))
      exact List.all_eq_true.mp h1 v (List.mem_range.mpr (by omega))
    by_cases hv0 : v = 0
    · subst hv0
      simp only [probTermCov, termCovCount_zero_same, Nat.cast_zero, zero_div]
      positivity
    · unfold checkLtEntry at hchk
      simp only [beq_iff_eq, hv0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hshift : ∀ n : Nat, n <<< 160 = n * SCALE_160 := fun n => by
        rw [Nat.shiftLeft_eq]; rfl
      have hnat := hchk.1
      rw [hshift, hshift] at hnat
      have hie := termCovCount_ie ℓ v (m - v)
      have hcnt_le : termCovCount ℓ v (m - v) * SCALE_160 ≤
          lt160 m v * (60 * 60 ^ v * 180 ^ (m - v)) := by
        zify at hnat ⊢
        rw [hie]
        push_cast at hnat ⊢
        linarith
      unfold probTermCov
      rw [div_le_div_iff₀ (by positivity) (by unfold SCALE_160; positivity)]
      exact_mod_cast hcnt_le
  · have hlt : lt160 m v = SCALE_160 := by
      unfold lt160; rw [if_neg]; intro h; exact hm h.1
    rw [hlt, div_self (by unfold SCALE_160; positivity)]
    exact probTermCov_le_one ℓ m v

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
