import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMidData
import Mathlib.Tactic

/-!
# `Cubic3S` Mid Row (`L = 3`, seedless) Exact Local Coverage Soundness

Connects `LocalMid.lm160` (verified by `decide +kernel` in `LocalMidData.lean`) to the exact
combinatorial probability that `m` same-owner priors (`v` on target leaf `ℓ*`, `m - v` on
`Fin 8 \ {ℓ*}`, each with uniform codeword in `Fin 40` via `midDigit`) PLUS `r`
external sibling-child openings (`Fin r → Fin 8 \ {ℓ*}`) cover all 3 Merkle-edge requirements of a
uniform target `(ℓ*, w*) ∈ Fin 8 × Fin 40`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid

open scoped BigOperators

set_option maxHeartbeats 1200000

/-! ### 1. Owner-tree predicates on `Fin 8` (`L = 3`, seedless) -/

/-- Leaves `a, b ∈ Fin 8` share their root-to-depth-`j` tree prefix (`j = 0, 1, 2, 3`). -/
def sharesPrefix3 (j : Nat) (a b : Fin 8) : Prop :=
  a.val / 2 ^ (3 - j) = b.val / 2 ^ (3 - j)

instance (j : Nat) (a b : Fin 8) : Decidable (sharesPrefix3 j a b) := by
  unfold sharesPrefix3; infer_instance

/-- Leaves `a, b ∈ Fin 8` diverge at depth `j ∈ Fin 3` (`j = 0`: root split, `j = 2`: sibling leaf). -/
def divergesAt3 (j : Fin 3) (a b : Fin 8) : Prop :=
  sharesPrefix3 j.val a b ∧ ¬ sharesPrefix3 (j.val + 1) a b

instance (j : Fin 3) (a b : Fin 8) : Decidable (divergesAt3 j a b) := by
  unfold divergesAt3; infer_instance

/-- Other leaves `Fin 8 \ {ℓ*}`. -/
abbrev OtherLeaf3 (target : Fin 8) := {a : Fin 8 // a ≠ target}

theorem card_otherLeaf3 (target : Fin 8) : Fintype.card (OtherLeaf3 target) = 7 := by
  revert target; decide

/-- Sibling subtree leaves of `ℓ*` at depth `i ∈ Fin 3` inside `OtherLeaf3 ℓ*`. -/
def sibLeaves3 (ℓ : Fin 8) (i : Fin 3) : Finset (OtherLeaf3 ℓ) :=
  Finset.univ.filter fun a : OtherLeaf3 ℓ => divergesAt3 i a.1 ℓ

/-- Union of `sibLeaves3 ℓ i` over all bits `i` set in `T : Fin 8`. -/
def sibUnion3 (ℓ : Fin 8) (T : Fin 8) : Finset (OtherLeaf3 ℓ) :=
  Finset.univ.filter fun a : OtherLeaf3 ℓ =>
    (maskBit T.val 0 && decide (divergesAt3 0 a.1 ℓ)) ||
    (maskBit T.val 1 && decide (divergesAt3 1 a.1 ℓ)) ||
    (maskBit T.val 2 && decide (divergesAt3 2 a.1 ℓ))

theorem card_sibUnion3 (ℓ : Fin 8) (T : Fin 8) :
    (sibUnion3 ℓ T).card = uOfMask T.val := by
  revert ℓ T; decide +kernel

/-- Prior `(ℓ, a)` covers Merkle-edge requirement `i ∈ Fin 3` of target `(ℓ*, w*)`. -/
def priorCoversMidReq (target prior : Fin 8 × Fin MID_N) (i : Fin 3) : Prop :=
  divergesAt3 i prior.1 target.1 ∨
    (sharesPrefix3 (i.val + 1) prior.1 target.1 ∧ midDigit target.2 i ≤ midDigit prior.2 i)

instance (target prior : Fin 8 × Fin MID_N) (i : Fin 3) : Decidable (priorCoversMidReq target prior i) := by
  unfold priorCoversMidReq; infer_instance

theorem priorCoversMidReq_same (ℓ : Fin 8) (w a : Fin MID_N) (i : Fin 3) :
    priorCoversMidReq (ℓ, w) (ℓ, a) i ↔ midDigit w i ≤ midDigit a i := by
  unfold priorCoversMidReq
  constructor
  · rintro (hdiv | ⟨_, hle⟩)
    · exact absurd rfl hdiv.2
    · exact hle
  · intro hle; exact Or.inr ⟨rfl, hle⟩

/-! ### 3. 3-bit Inclusion–Exclusion & External Sibling Coverage `H_num` / `Q_ext` -/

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

/-- Exact inclusion–exclusion over `Finset (OtherLeaf3 ℓ)` for surjectivity onto `S`. -/
theorem card_ext_hitAll (ℓ : Fin 8) (r : Nat) (S : Finset (OtherLeaf3 ℓ)) :
    ((Finset.univ.filter fun ext : Fin r → OtherLeaf3 ℓ =>
        ∀ a ∈ S, ∃ t : Fin r, ext t = a).card : Int) = hNum7 r S.card := by
  -- Indicator identity: ∏_{a ∈ S} (1 - 1_{a ∉ range ext}) = ∑_{A ⊆ S} (-1)^|A| 1_{A ∩ range ext = ∅}
  have hind : ∀ ext : Fin r → OtherLeaf3 ℓ,
      (if (∀ a ∈ S, ∃ t : Fin r, ext t = a) then (1 : Int) else 0) =
        ∑ A ∈ S.powerset, (-1 : Int) ^ A.card *
          (if (∀ a ∈ A, ∀ t : Fin r, ext t ≠ a) then (1 : Int) else 0) := by
    intro ext
    have hprod : (if (∀ a ∈ S, ∃ t : Fin r, ext t = a) then (1 : Int) else 0) =
        ∏ a ∈ S, (1 - (if (∀ t : Fin r, ext t ≠ a) then (1 : Int) else 0)) := by
      by_cases hall : ∀ a ∈ S, ∃ t : Fin r, ext t = a
      · rw [if_pos hall]
        symm
        apply Finset.prod_eq_one
        intro a ha
        have hnot : ¬ (∀ t : Fin r, ext t ≠ a) := by
          obtain ⟨t, ht⟩ := hall a ha; exact fun h => h t ht
        rw [if_neg hnot]; ring
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨a, ha, hne⟩ := hall
        symm
        apply Finset.prod_eq_zero ha
        rw [if_pos hne]; ring
    rw [hprod, Finset.prod_sub]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Finset.prod_const_one, Finset.prod_boole]
    split_ifs <;> ring
  have hcnt : ∀ (P : (Fin r → OtherLeaf3 ℓ) → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : Int) = ∑ ext : Fin r → OtherLeaf3 ℓ, if P ext then (1 : Int) else 0 := by
    intro P _; rw [Finset.sum_boole]
  rw [hcnt]
  simp_rw [hind]
  rw [Finset.sum_comm]
  have havoid : ∀ A : Finset (OtherLeaf3 ℓ),
      (∑ ext : Fin r → OtherLeaf3 ℓ,
        (-1 : Int) ^ A.card * (if (∀ a ∈ A, ∀ t : Fin r, ext t ≠ a) then (1 : Int) else 0)) =
      (-1 : Int) ^ A.card * ((7 - A.card : Nat) : Int) ^ r := by
    intro A
    rw [← Finset.mul_sum, ← hcnt]
    congr 1
    have hset : (Finset.univ.filter fun ext : Fin r → OtherLeaf3 ℓ => ∀ a ∈ A, ∀ t : Fin r, ext t ≠ a) =
        Fintype.piFinset (fun _ : Fin r => (Finset.univ \ A : Finset (OtherLeaf3 ℓ))) := by
      ext ext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_sdiff]
      constructor
      · intro h t; exact fun ht => h (ext t) ht t rfl
      · intro h a ha t heq; exact h t (heq ▸ ha)
    rw [hset, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_sdiff,
      Finset.inter_univ, card_otherLeaf3 ℓ]
    norm_cast
  simp_rw [havoid]
  -- Group A ∈ S.powerset by cardinality i ∈ 0..S.card
  rw [Finset.sum_powerset]
  have hgroup : ∀ i ∈ Finset.range (S.card + 1),
      (∑ A ∈ S.powersetCard i, (-1 : Int) ^ A.card * ((7 - A.card : Nat) : Int) ^ r) =
      (-1 : Int) ^ i * (Nat.choose S.card i : Int) * ((7 - i : Nat) : Int) ^ r := by
    intro i _
    have hcongr : ∀ A ∈ S.powersetCard i,
        (-1 : Int) ^ A.card * ((7 - A.card : Nat) : Int) ^ r =
        (-1 : Int) ^ i * ((7 - i : Nat) : Int) ^ r := by
      intro A hA; rw [(Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hgroup]
  -- Identify with `hNum7 r S.card`
  unfold hNum7
  have hfold : ∀ (n : Nat) (f : Nat → Int),
      (List.range n).foldl (fun acc i => if i % 2 == 1 then acc - f i else acc + f i) 0 =
      ∑ i ∈ Finset.range n, (-1 : Int) ^ i * f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil, beq_iff_eq]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · rw [if_neg (by omega)]
        have heven : (-1 : Int) ^ n = 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
          rw [pow_mul]; norm_num
        rw [heven, one_mul]
      · rw [if_pos hm]
        have hodd : (-1 : Int) ^ n = -1 := by
          obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
          rw [pow_succ, pow_mul]; norm_num
        rw [hodd]; ring
  rw [hfold]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Does `ext : Fin r → OtherLeaf3 ℓ` open ALL sibling leaves at depth `i`? -/
def extCoversReq (ℓ : Fin 8) {r : Nat} (ext : Fin r → OtherLeaf3 ℓ) (i : Fin 3) : Bool :=
  decide (∀ a ∈ sibLeaves3 ℓ i, ∃ t : Fin r, ext t = a)

/-- Exact count of `ext : Fin r → OtherLeaf3 ℓ` failing every bit in `mask` equals `qExtNum r mask`. -/
theorem card_ext_failMask (ℓ : Fin 8) (r : Nat) (mask : Fin 8) :
    ((Finset.univ.filter fun ext : Fin r → OtherLeaf3 ℓ =>
        failMaskBool (extCoversReq ℓ ext 0) (extCoversReq ℓ ext 1) (extCoversReq ℓ ext 2) mask.val = true).card : Int) =
    qExtNum r mask.val := by
  -- Boolean expansion: failMaskBool b0 b1 b2 mask = ∑_{T ⊆ mask} (-1)^|T| 1_{∀ j ∈ T, b_j}
  have hexp : ∀ (b0 b1 b2 : Bool),
      (if failMaskBool b0 b1 b2 mask.val then (1 : Int) else 0) =
      ∑ T : Fin 8,
        if (T.val &&& mask.val) == T.val then
          let term : Int := if ((!maskBit T.val 0 || b0) && (!maskBit T.val 1 || b1) && (!maskBit T.val 2 || b2)) then 1 else 0
          if pop3 T.val % 2 == 1 then -term else term
        else 0 := by
    revert mask; decide
  have hcnt : ∀ (P : (Fin r → OtherLeaf3 ℓ) → Bool),
      ((Finset.univ.filter fun ext => P ext = true).card : Int) =
      ∑ ext : Fin r → OtherLeaf3 ℓ, if P ext then (1 : Int) else 0 := by
    intro P; rw [Finset.sum_boole]
  rw [hcnt]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hT : ∀ T : Fin 8,
      (∑ ext : Fin r → OtherLeaf3 ℓ,
        if ((!maskBit T.val 0 || extCoversReq ℓ ext 0) &&
            (!maskBit T.val 1 || extCoversReq ℓ ext 1) &&
            (!maskBit T.val 2 || extCoversReq ℓ ext 2)) then (1 : Int) else 0) =
      hNum7 r (uOfMask T.val) := by
    intro T
    rw [← card_sibUnion3 ℓ T, ← card_ext_hitAll ℓ r (sibUnion3 ℓ T), Finset.sum_boole]
    congr 1; congr 1
    ext ext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extCoversReq, sibLeaves3, sibUnion3,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ a ha
      rcases ha with (⟨hm, hd⟩ | ⟨hm, hd⟩) | ⟨hm, hd⟩
      · exact (h0.resolve_left (by simp [hm])) a hd
      · exact (h1.resolve_left (by simp [hm])) a hd
      · exact (h2.resolve_left (by simp [hm])) a hd
    · intro hall
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases hm : maskBit T.val 0 = true
        · exact Or.inr fun a hd => hall a (Or.inl (Or.inl ⟨hm, hd⟩))
        · exact Or.inl (by cases h : maskBit T.val 0 <;> simp_all)
      · by_cases hm : maskBit T.val 1 = true
        · exact Or.inr fun a hd => hall a (Or.inl (Or.inr ⟨hm, hd⟩))
        · exact Or.inl (by cases h : maskBit T.val 1 <;> simp_all)
      · by_cases hm : maskBit T.val 2 = true
        · exact Or.inr fun a hd => hall a (Or.inr ⟨hm, hd⟩)
        · exact Or.inl (by cases h : maskBit T.val 2 <;> simp_all)
  have hsumT : ∀ T : Fin 8,
      (∑ ext : Fin r → OtherLeaf3 ℓ,
        if (T.val &&& mask.val) == T.val then
          let term : Int := if ((!maskBit T.val 0 || extCoversReq ℓ ext 0) &&
                                (!maskBit T.val 1 || extCoversReq ℓ ext 1) &&
                                (!maskBit T.val 2 || extCoversReq ℓ ext 2)) then 1 else 0
          if pop3 T.val % 2 == 1 then -term else term
        else 0) =
      if (T.val &&& mask.val) == T.val then
        if pop3 T.val % 2 == 1 then -hNum7 r (uOfMask T.val) else hNum7 r (uOfMask T.val)
      else 0 := by
    intro T
    by_cases hsub : ((T.val &&& mask.val) == T.val) = true
    · simp only [hsub, ↓reduceIte]
      by_cases hpop : (pop3 T.val % 2 == 1) = true
      · simp only [hpop, ↓reduceIte, Finset.sum_neg_distrib, hT T]
      · simp only [hpop, Bool.false_eq_true, ↓reduceIte, hT T]
    · simp [hsub]
  simp_rw [hsumT]
  unfold qExtNum
  have hfold_q : ∀ (n : Nat),
      (List.range n).foldl (fun acc T =>
        if (T &&& mask.val) == T then
          let term := hNum7 r (uOfMask T)
          if pop3 T % 2 == 1 then acc - term else acc + term
        else acc) 0 =
      ∑ T ∈ Finset.range n,
        if (T &&& mask.val) == T then
          if pop3 T % 2 == 1 then -hNum7 r (uOfMask T) else hNum7 r (uOfMask T)
        else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      split_ifs <;> ring
  rw [hfold_q 8, ← Fin.sum_univ_eq_sum_range]

/-! ### 4. Exact Counting for Same-Leaf and Other-Leaf Mid Priors -/

theorem card_fail_same_mid (w : Fin MID_N) (mask : Fin 8) :
    (Finset.univ.filter fun a : Fin MID_N =>
      (!maskBit mask.val 0 || decide (midDigit a 0 < midDigit w 0)) &&
      (!maskBit mask.val 1 || decide (midDigit a 1 < midDigit w 1)) &&
      (!maskBit mask.val 2 || decide (midDigit a 2 < midDigit w 2))).card =
    (cntSameTbl.getD w.val #[]).getD mask.val 0 := by
  revert w mask; decide +kernel

theorem card_fail_other_mid (ℓ : Fin 8) (w : Fin MID_N) (mask : Fin 8) :
    (Finset.univ.filter fun p : OtherLeaf3 ℓ × Fin MID_N =>
      (!maskBit mask.val 0 || !decide (priorCoversMidReq (ℓ, w) (p.1.1, p.2) 0)) &&
      (!maskBit mask.val 1 || !decide (priorCoversMidReq (ℓ, w) (p.1.1, p.2) 1)) &&
      (!maskBit mask.val 2 || !decide (priorCoversMidReq (ℓ, w) (p.1.1, p.2) 2))).card =
    (cntOtherTbl.getD w.val #[]).getD mask.val 0 := by
  have htab : (cntOtherTbl.getD w.val #[]).getD mask.val 0 =
      (if !maskBit mask.val 0 then 4 * ((cntSameTbl.getD w.val #[]).getD 0 0) else 0) +
      (if !maskBit mask.val 1 then 2 * ((cntSameTbl.getD w.val #[]).getD (mask.val &&& 1) 0) else 0) +
      (if !maskBit mask.val 2 then 1 * ((cntSameTbl.getD w.val #[]).getD (mask.val &&& 3) 0) else 0) := by
    revert w mask; decide +kernel
  rw [htab, Finset.card_filter, Fintype.sum_prod_type]
  have hpart : ∀ o : OtherLeaf3 ℓ, divergesAt3 0 o.1 ℓ ∨ divergesAt3 1 o.1 ℓ ∨ divergesAt3 2 o.1 ℓ := by
    clear * - ℓ; revert ℓ; decide
  have hdisj01 : ∀ o : OtherLeaf3 ℓ, ¬ (divergesAt3 0 o.1 ℓ ∧ divergesAt3 1 o.1 ℓ) := by clear * - ℓ; revert ℓ; decide
  have hdisj02 : ∀ o : OtherLeaf3 ℓ, ¬ (divergesAt3 0 o.1 ℓ ∧ divergesAt3 2 o.1 ℓ) := by clear * - ℓ; revert ℓ; decide
  have hdisj12 : ∀ o : OtherLeaf3 ℓ, ¬ (divergesAt3 1 o.1 ℓ ∧ divergesAt3 2 o.1 ℓ) := by clear * - ℓ; revert ℓ; decide
  have hcard0 : (Finset.univ.filter fun o : OtherLeaf3 ℓ => divergesAt3 0 o.1 ℓ).card = 4 := by clear * - ℓ; revert ℓ; decide
  have hcard1 : (Finset.univ.filter fun o : OtherLeaf3 ℓ => divergesAt3 1 o.1 ℓ).card = 2 := by clear * - ℓ; revert ℓ; decide
  have hcard2 : (Finset.univ.filter fun o : OtherLeaf3 ℓ => divergesAt3 2 o.1 ℓ).card = 1 := by clear * - ℓ; revert ℓ; decide
  have hsp0 : ∀ o : OtherLeaf3 ℓ, divergesAt3 0 o.1 ℓ →
      ¬ sharesPrefix3 1 o.1 ℓ ∧ ¬ sharesPrefix3 2 o.1 ℓ ∧ ¬ sharesPrefix3 3 o.1 ℓ := by clear * - ℓ; revert ℓ; decide
  have hsp1 : ∀ o : OtherLeaf3 ℓ, divergesAt3 1 o.1 ℓ →
      sharesPrefix3 1 o.1 ℓ ∧ ¬ sharesPrefix3 2 o.1 ℓ ∧ ¬ sharesPrefix3 3 o.1 ℓ := by clear * - ℓ; revert ℓ; decide
  have hsp2 : ∀ o : OtherLeaf3 ℓ, divergesAt3 2 o.1 ℓ →
      sharesPrefix3 1 o.1 ℓ ∧ sharesPrefix3 2 o.1 ℓ ∧ ¬ sharesPrefix3 3 o.1 ℓ := by clear * - ℓ; revert ℓ; decide
  have hinner : ∀ o : OtherLeaf3 ℓ,
      (∑ a : Fin MID_N,
        if ((!maskBit mask.val 0 || !decide (priorCoversMidReq (ℓ, w) (o.1, a) 0)) &&
            (!maskBit mask.val 1 || !decide (priorCoversMidReq (ℓ, w) (o.1, a) 1)) &&
            (!maskBit mask.val 2 || !decide (priorCoversMidReq (ℓ, w) (o.1, a) 2))) = true then (1 : Nat) else 0) =
      if divergesAt3 0 o.1 ℓ then
        (if !maskBit mask.val 0 then (cntSameTbl.getD w.val #[]).getD 0 0 else 0)
      else if divergesAt3 1 o.1 ℓ then
        (if !maskBit mask.val 1 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0)
      else
        (if !maskBit mask.val 2 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 3) 0 else 0) := by
    intro o
    by_cases hd0 : divergesAt3 0 o.1 ℓ
    · rw [if_pos hd0]
      have h0s := hsp0 o hd0
      have hc0 : ∀ a, priorCoversMidReq (ℓ, w) (o.1, a) 0 := fun a => Or.inl hd0
      have hc1 : ∀ a, ¬ priorCoversMidReq (ℓ, w) (o.1, a) 1 := fun a h => by
        rcases h with h1 | ⟨hs, _⟩; exact hdisj01 o ⟨hd0, h1⟩; exact h0s.2.1 hs
      have hc2 : ∀ a, ¬ priorCoversMidReq (ℓ, w) (o.1, a) 2 := fun a h => by
        rcases h with h2 | ⟨hs, _⟩; exact hdisj02 o ⟨hd0, h2⟩; exact h0s.2.2 hs
      by_cases hm0 : maskBit mask.val 0 = true
      · simp [hm0, hc0]
      · have hm0f : maskBit mask.val 0 = false := by cases h : maskBit mask.val 0 <;> simp_all
        simp only [hm0f, Bool.not_false, ↓reduceIte, Bool.true_or, hc1, hc2,
          decide_false, Bool.not_false, Bool.or_true, Bool.and_true]
        have hs := card_fail_same_mid w ⟨0, by decide⟩
        have hb : maskBit 0 0 = false ∧ maskBit 0 1 = false ∧ maskBit 0 2 = false := by decide
        simp [hb.1, hb.2.1, hb.2.2] at hs
        simp [← hs]
    · rw [if_neg hd0]
      by_cases hd1 : divergesAt3 1 o.1 ℓ
      · rw [if_pos hd1]
        have h1s := hsp1 o hd1
        have hc1 : ∀ a, priorCoversMidReq (ℓ, w) (o.1, a) 1 := fun a => Or.inl hd1
        have hc2 : ∀ a, ¬ priorCoversMidReq (ℓ, w) (o.1, a) 2 := fun a h => by
          rcases h with h2 | ⟨hs, _⟩; exact hdisj12 o ⟨hd1, h2⟩; exact h1s.2.2 hs
        have hc0 : ∀ a, priorCoversMidReq (ℓ, w) (o.1, a) 0 ↔ midDigit w 0 ≤ midDigit a 0 := fun a => by
          unfold priorCoversMidReq; simp [hd0, h1s.1]
        by_cases hm1 : maskBit mask.val 1 = true
        · simp [hm1, hc1]
        · have hm1f : maskBit mask.val 1 = false := by cases h : maskBit mask.val 1 <;> simp_all
          simp only [hm1f, Bool.not_false, ↓reduceIte, Bool.true_or, Bool.and_true, hc2,
            decide_false, Bool.not_false, Bool.or_true]
          have hm1_lt : (mask.val &&& 1) < 8 := by clear * - mask; revert mask; decide
          have hs := card_fail_same_mid w ⟨mask.val &&& 1, hm1_lt⟩
          have hb : maskBit (mask.val &&& 1) 0 = maskBit mask.val 0 ∧
              maskBit (mask.val &&& 1) 1 = false ∧ maskBit (mask.val &&& 1) 2 = false := by clear * - mask; revert mask; decide
          rw [← hs, Finset.card_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hb.1, hb.2.1, hb.2.2, Bool.not_false, Bool.true_or, Bool.and_true, hc0]
          by_cases hle : midDigit w 0 ≤ midDigit a 0
          · simp [hle, show ¬ (midDigit a 0 < midDigit w 0) by omega]
          · simp [hle, show midDigit a 0 < midDigit w 0 by omega]
      · rw [if_neg hd1]
        have hd2 : divergesAt3 2 o.1 ℓ := ((hpart o).resolve_left hd0).resolve_left hd1
        have h2s := hsp2 o hd2
        have hc2 : ∀ a, priorCoversMidReq (ℓ, w) (o.1, a) 2 := fun a => Or.inl hd2
        have hc0 : ∀ a, priorCoversMidReq (ℓ, w) (o.1, a) 0 ↔ midDigit w 0 ≤ midDigit a 0 := fun a => by
          unfold priorCoversMidReq; simp [hd0, h2s.1]
        have hc1 : ∀ a, priorCoversMidReq (ℓ, w) (o.1, a) 1 ↔ midDigit w 1 ≤ midDigit a 1 := fun a => by
          unfold priorCoversMidReq; simp [hd1, h2s.2.1]
        by_cases hm2 : maskBit mask.val 2 = true
        · simp [hm2, hc2]
        · have hm2f : maskBit mask.val 2 = false := by cases h : maskBit mask.val 2 <;> simp_all
          simp only [hm2f, Bool.not_false, ↓reduceIte, Bool.true_or, Bool.and_true]
          have hm3_lt : (mask.val &&& 3) < 8 := by clear * - mask; revert mask; decide
          have hs := card_fail_same_mid w ⟨mask.val &&& 3, hm3_lt⟩
          have hb : maskBit (mask.val &&& 3) 0 = maskBit mask.val 0 ∧
              maskBit (mask.val &&& 3) 1 = maskBit mask.val 1 ∧ maskBit (mask.val &&& 3) 2 = false := by
            clear * - mask; revert mask; decide
          rw [← hs, Finset.card_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hb.1, hb.2.1, hb.2.2, Bool.not_false, Bool.true_or, Bool.and_true, hc0, hc1]
          by_cases hle0 : midDigit w 0 ≤ midDigit a 0
          · by_cases hle1 : midDigit w 1 ≤ midDigit a 1
            · simp [hle0, hle1, show ¬ (midDigit a 0 < midDigit w 0) by omega, show ¬ (midDigit a 1 < midDigit w 1) by omega]
            · simp [hle0, hle1, show ¬ (midDigit a 0 < midDigit w 0) by omega, show midDigit a 1 < midDigit w 1 by omega]
          · by_cases hle1 : midDigit w 1 ≤ midDigit a 1
            · simp [hle0, hle1, show midDigit a 0 < midDigit w 0 by omega, show ¬ (midDigit a 1 < midDigit w 1) by omega]
            · simp [hle0, hle1, show midDigit a 0 < midDigit w 0 by omega, show midDigit a 1 < midDigit w 1 by omega]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o : OtherLeaf3 ℓ => divergesAt3 0 o.1 ℓ)]
  rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun o : OtherLeaf3 ℓ => ¬ divergesAt3 0 o.1 ℓ)
        (fun o : OtherLeaf3 ℓ => divergesAt3 1 o.1 ℓ)]
  have h1 : (∑ o ∈ Finset.univ.filter (fun o : OtherLeaf3 ℓ => divergesAt3 0 o.1 ℓ),
      if divergesAt3 0 o.1 ℓ then (if !maskBit mask.val 0 then (cntSameTbl.getD w.val #[]).getD 0 0 else 0)
      else if divergesAt3 1 o.1 ℓ then (if !maskBit mask.val 1 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0)
      else (if !maskBit mask.val 2 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 3) 0 else 0)) =
      4 * (if !maskBit mask.val 0 then (cntSameTbl.getD w.val #[]).getD 0 0 else 0) := by
    rw [Finset.sum_congr rfl (fun o ho => if_pos (Finset.mem_filter.mp ho).2), Finset.sum_const, hcard0]
    simp [mul_comm]
  have h2 : (∑ o ∈ (Finset.univ.filter fun o : OtherLeaf3 ℓ => ¬ divergesAt3 0 o.1 ℓ).filter (fun o : OtherLeaf3 ℓ => divergesAt3 1 o.1 ℓ),
      if divergesAt3 0 o.1 ℓ then (if !maskBit mask.val 0 then (cntSameTbl.getD w.val #[]).getD 0 0 else 0)
      else if divergesAt3 1 o.1 ℓ then (if !maskBit mask.val 1 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0)
      else (if !maskBit mask.val 2 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 3) 0 else 0)) =
      2 * (if !maskBit mask.val 1 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0) := by
    have hfilt : (Finset.univ.filter fun o : OtherLeaf3 ℓ => ¬ divergesAt3 0 o.1 ℓ).filter (fun o : OtherLeaf3 ℓ => divergesAt3 1 o.1 ℓ) =
        Finset.univ.filter (fun o : OtherLeaf3 ℓ => divergesAt3 1 o.1 ℓ) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h1 => ⟨fun h0 => hdisj01 o ⟨h0, h1⟩, h1⟩⟩
    rw [Finset.sum_congr rfl (fun o ho => by
      have hm := Finset.mem_filter.mp ho
      rw [if_neg (Finset.mem_filter.mp hm.1).2, if_pos hm.2]), hfilt, Finset.sum_const, hcard1]
    simp [mul_comm]
  have h3 : (∑ o ∈ (Finset.univ.filter fun o : OtherLeaf3 ℓ => ¬ divergesAt3 0 o.1 ℓ).filter (fun o : OtherLeaf3 ℓ => ¬ divergesAt3 1 o.1 ℓ),
      if divergesAt3 0 o.1 ℓ then (if !maskBit mask.val 0 then (cntSameTbl.getD w.val #[]).getD 0 0 else 0)
      else if divergesAt3 1 o.1 ℓ then (if !maskBit mask.val 1 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 1) 0 else 0)
      else (if !maskBit mask.val 2 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 3) 0 else 0)) =
      1 * (if !maskBit mask.val 2 then (cntSameTbl.getD w.val #[]).getD (mask.val &&& 3) 0 else 0) := by
    have hfilt : (Finset.univ.filter fun o : OtherLeaf3 ℓ => ¬ divergesAt3 0 o.1 ℓ).filter (fun o : OtherLeaf3 ℓ => ¬ divergesAt3 1 o.1 ℓ) =
        Finset.univ.filter (fun o : OtherLeaf3 ℓ => divergesAt3 2 o.1 ℓ) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ((hpart o).resolve_left h.1).resolve_left h.2,
             fun h2 => ⟨fun h0 => hdisj02 o ⟨h0, h2⟩, fun h1 => hdisj12 o ⟨h1, h2⟩⟩⟩
    rw [Finset.sum_congr rfl (fun o ho => by
      have hm := Finset.mem_filter.mp ho
      rw [if_neg (Finset.mem_filter.mp hm.1).2, if_neg hm.2]), hfilt, Finset.sum_const, hcard2]
    simp
  rw [h1, h2, h3]
  split_ifs <;> ring

/-! ### 5. Combined Mid Coverage Count, Exact IE, and `lm160` Upper Bound -/

def tupleCoversMidReq (ℓ : Fin 8) (w : Fin MID_N) {v bd r : Nat}
    (same : Fin v → Fin MID_N) (other : Fin bd → OtherLeaf3 ℓ × Fin MID_N)
    (ext : Fin r → OtherLeaf3 ℓ) (i : Fin 3) : Bool :=
  decide ((∃ k : Fin v, priorCoversMidReq (ℓ, w) (ℓ, same k) i) ∨
          (∃ k : Fin bd, priorCoversMidReq (ℓ, w) ((other k).1.1, (other k).2) i) ∨
          extCoversReq ℓ ext i = true)

def tupleCoversMidAll (ℓ : Fin 8) (w : Fin MID_N) {v bd r : Nat}
    (same : Fin v → Fin MID_N) (other : Fin bd → OtherLeaf3 ℓ × Fin MID_N)
    (ext : Fin r → OtherLeaf3 ℓ) : Bool :=
  tupleCoversMidReq ℓ w same other ext 0 &&
  tupleCoversMidReq ℓ w same other ext 1 &&
  tupleCoversMidReq ℓ w same other ext 2

theorem failMask_mid_iff (ℓ : Fin 8) (w : Fin MID_N) {v bd r : Nat}
    (same : Fin v → Fin MID_N) (other : Fin bd → OtherLeaf3 ℓ × Fin MID_N)
    (ext : Fin r → OtherLeaf3 ℓ) (mask : Fin 8) :
    failMaskBool (tupleCoversMidReq ℓ w same other ext 0)
                 (tupleCoversMidReq ℓ w same other ext 1)
                 (tupleCoversMidReq ℓ w same other ext 2) mask.val = true ↔
    (∀ k : Fin v,
      ((!maskBit mask.val 0 || decide (midDigit (same k) 0 < midDigit w 0)) &&
       (!maskBit mask.val 1 || decide (midDigit (same k) 1 < midDigit w 1)) &&
       (!maskBit mask.val 2 || decide (midDigit (same k) 2 < midDigit w 2))) = true) ∧
    (∀ k : Fin bd,
      ((!maskBit mask.val 0 || !decide (priorCoversMidReq (ℓ, w) ((other k).1.1, (other k).2) 0)) &&
       (!maskBit mask.val 1 || !decide (priorCoversMidReq (ℓ, w) ((other k).1.1, (other k).2) 1)) &&
       (!maskBit mask.val 2 || !decide (priorCoversMidReq (ℓ, w) ((other k).1.1, (other k).2) 2))) = true) ∧
    failMaskBool (extCoversReq ℓ ext 0) (extCoversReq ℓ ext 1) (extCoversReq ℓ ext 2) mask.val = true := by
  simp only [failMaskBool, tupleCoversMidReq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_or, not_exists,
    priorCoversMidReq_same, not_le, Bool.not_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨fun k => ⟨⟨?_, ?_⟩, ?_⟩, fun k => ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rcases h0 with h | ⟨hs, _, _⟩; exact Or.inl h; exact Or.inr (hs k)
    · rcases h1 with h | ⟨hs, _, _⟩; exact Or.inl h; exact Or.inr (hs k)
    · rcases h2 with h | ⟨hs, _, _⟩; exact Or.inl h; exact Or.inr (hs k)
    · rcases h0 with h | ⟨_, ho, _⟩; exact Or.inl h; exact Or.inr (ho k)
    · rcases h1 with h | ⟨_, ho, _⟩; exact Or.inl h; exact Or.inr (ho k)
    · rcases h2 with h | ⟨_, ho, _⟩; exact Or.inl h; exact Or.inr (ho k)
    · rcases h0 with h | ⟨_, _, he⟩; exact Or.inl h; exact Or.inr he
    · rcases h1 with h | ⟨_, _, he⟩; exact Or.inl h; exact Or.inr he
    · rcases h2 with h | ⟨_, _, he⟩; exact Or.inl h; exact Or.inr he
  · rintro ⟨hs, ho, ⟨he0, he1⟩, he2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hm : maskBit mask.val 0 = false
      · exact Or.inl hm
      · exact Or.inr ⟨fun k => (hs k).1.1.resolve_left hm, fun k => (ho k).1.1.resolve_left hm, he0.resolve_left hm⟩
    · by_cases hm : maskBit mask.val 1 = false
      · exact Or.inl hm
      · exact Or.inr ⟨fun k => (hs k).1.2.resolve_left hm, fun k => (ho k).1.2.resolve_left hm, he1.resolve_left hm⟩
    · by_cases hm : maskBit mask.val 2 = false
      · exact Or.inl hm
      · exact Or.inr ⟨fun k => (hs k).2.resolve_left hm, fun k => (ho k).2.resolve_left hm, he2.resolve_left hm⟩

theorem card_failMask_mid_eq (ℓ : Fin 8) (w : Fin MID_N) (v bd r : Nat) (mask : Fin 8) :
    ((Finset.univ.filter fun p : (Fin v → Fin MID_N) × (Fin bd → OtherLeaf3 ℓ × Fin MID_N) × (Fin r → OtherLeaf3 ℓ) =>
      failMaskBool (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 0)
                   (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 1)
                   (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 2) mask.val = true).card : Int) =
    ((((cntSameTbl.getD w.val #[]).getD mask.val 0) ^ v *
      ((cntOtherTbl.getD w.val #[]).getD mask.val 0) ^ bd : Nat) : Int) * qExtNum r mask.val := by
  let Ps : Fin MID_N → Bool := fun a =>
    (!maskBit mask.val 0 || decide (midDigit a 0 < midDigit w 0)) &&
    (!maskBit mask.val 1 || decide (midDigit a 1 < midDigit w 1)) &&
    (!maskBit mask.val 2 || decide (midDigit a 2 < midDigit w 2))
  let Po : OtherLeaf3 ℓ × Fin MID_N → Bool := fun q =>
    (!maskBit mask.val 0 || !decide (priorCoversMidReq (ℓ, w) (q.1.1, q.2) 0)) &&
    (!maskBit mask.val 1 || !decide (priorCoversMidReq (ℓ, w) (q.1.1, q.2) 1)) &&
    (!maskBit mask.val 2 || !decide (priorCoversMidReq (ℓ, w) (q.1.1, q.2) 2))
  let Pe : (Fin r → OtherLeaf3 ℓ) → Bool := fun ext =>
    failMaskBool (extCoversReq ℓ ext 0) (extCoversReq ℓ ext 1) (extCoversReq ℓ ext 2) mask.val
  have hset :
      (Finset.univ.filter fun p : (Fin v → Fin MID_N) × (Fin bd → OtherLeaf3 ℓ × Fin MID_N) × (Fin r → OtherLeaf3 ℓ) =>
        failMaskBool (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 0)
                     (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 1)
                     (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 2) mask.val = true) =
      (Fintype.piFinset fun _ : Fin v => Finset.univ.filter fun a => Ps a = true) ×ˢ
      ((Fintype.piFinset fun _ : Fin bd => Finset.univ.filter fun q => Po q = true) ×ˢ
       (Finset.univ.filter fun ext => Pe ext = true)) := by
    ext ⟨same, other, ext⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Fintype.mem_piFinset, failMask_mid_iff, Ps, Po, Pe]
  rw [hset, Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [card_fail_same_mid w mask, card_fail_other_mid ℓ w mask]
  push_cast
  rw [card_ext_failMask ℓ r mask]
  ring

abbrev MidCfg (ℓ : Fin 8) (v bd r : Nat) :=
  Fin MID_N × (Fin v → Fin MID_N) × (Fin bd → OtherLeaf3 ℓ × Fin MID_N) × (Fin r → OtherLeaf3 ℓ)

def midCovCount (ℓ : Fin 8) (v bd r : Nat) : Nat :=
  (Finset.univ.filter fun t : MidCfg ℓ v bd r =>
    tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true).card

theorem mbivMidSpec_eq_sum (v bd : Nat) (mask : Fin 8) :
    mbivMidSpec v bd mask.val =
      ∑ w : Fin MID_N,
        ((cntSameTbl.getD w.val #[]).getD mask.val 0) ^ v *
        ((cntOtherTbl.getD w.val #[]).getD mask.val 0) ^ bd := by
  unfold mbivMidSpec
  have hfold : ∀ (n : Nat) (f : Nat → Nat),
      (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  rw [hfold, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem midCovCount_ie (ℓ : Fin 8) (v bd r : Nat) :
    (midCovCount ℓ v bd r : Int) =
      ((mbivMidSpec v bd 0 : Int) * qExtNum r 0 + (mbivMidSpec v bd 3 : Int) * qExtNum r 3 +
       (mbivMidSpec v bd 5 : Int) * qExtNum r 5 + (mbivMidSpec v bd 6 : Int) * qExtNum r 6) -
      ((mbivMidSpec v bd 1 : Int) * qExtNum r 1 + (mbivMidSpec v bd 2 : Int) * qExtNum r 2 +
       (mbivMidSpec v bd 4 : Int) * qExtNum r 4 + (mbivMidSpec v bd 7 : Int) * qExtNum r 7) := by
  have hcnt : ∀ (α : Type) [Fintype α] (P : α → Bool),
      ((Finset.univ.filter fun x => P x = true).card : Int) = ∑ x : α, if P x then (1 : Int) else 0 := by
    intro α _ P; rw [Finset.sum_boole]
  rw [midCovCount, hcnt]
  have hsum_ie : (∑ t : MidCfg ℓ v bd r, if tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true then (1 : Int) else 0) =
      ∑ t : MidCfg ℓ v bd r,
        (((if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 0 then (1 : Int) else 0) +
          (if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 3 then 1 else 0) +
          (if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 5 then 1 else 0) +
          (if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 6 then 1 else 0)) -
         ((if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 1 then 1 else 0) +
          (if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 2 then 1 else 0) +
          (if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 4 then 1 else 0) +
          (if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1) (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) 7 then 1 else 0))) :=
    Finset.sum_congr rfl fun t _ => ie3_masks _ _ _
  rw [hsum_ie, Finset.sum_sub_distrib]
  have hmask : ∀ (m : Fin 8),
      (∑ t : MidCfg ℓ v bd r,
        if failMaskBool (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 0)
                        (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 1)
                        (tupleCoversMidReq ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 2) m.val then (1 : Int) else 0) =
      (mbivMidSpec v bd m.val : Int) * qExtNum r m.val := by
    intro m
    rw [Fintype.sum_prod_type]
    have hinner : ∀ w : Fin MID_N,
        (∑ p : (Fin v → Fin MID_N) × (Fin bd → OtherLeaf3 ℓ × Fin MID_N) × (Fin r → OtherLeaf3 ℓ),
          if failMaskBool (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 0)
                          (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 1)
                          (tupleCoversMidReq ℓ w p.1 p.2.1 p.2.2 2) m.val then (1 : Int) else 0) =
        ((((cntSameTbl.getD w.val #[]).getD m.val 0) ^ v *
          ((cntOtherTbl.getD w.val #[]).getD m.val 0) ^ bd : Nat) : Int) * qExtNum r m.val := by
      intro w
      rw [← hcnt, card_failMask_mid_eq ℓ w v bd r m]
    simp_rw [hinner, ← Finset.sum_mul, ← Nat.cast_sum, ← mbivMidSpec_eq_sum v bd m]
  simp only [Finset.sum_add_distrib]
  have h0 := hmask ⟨0, by decide⟩; have h1 := hmask ⟨1, by decide⟩
  have h2 := hmask ⟨2, by decide⟩; have h3 := hmask ⟨3, by decide⟩
  have h4 := hmask ⟨4, by decide⟩; have h5 := hmask ⟨5, by decide⟩
  have h6 := hmask ⟨6, by decide⟩; have h7 := hmask ⟨7, by decide⟩
  linarith

def probMidCov (ℓ : Fin 8) (m v r : Nat) : ℚ :=
  (midCovCount ℓ v (m - v) r : ℚ) / ((40 * 40 ^ v * 280 ^ (m - v) * 7 ^ r : Nat) : ℚ)

theorem midCovCount_le_den (ℓ : Fin 8) (v bd r : Nat) :
    midCovCount ℓ v bd r ≤ 40 * 40 ^ v * 280 ^ bd * 7 ^ r := by
  unfold midCovCount
  calc (Finset.univ.filter _).card
      ≤ Fintype.card (MidCfg ℓ v bd r) := Finset.card_le_univ _
    _ = 40 * 40 ^ v * 280 ^ bd * 7 ^ r := by
        unfold MidCfg
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, card_otherLeaf3 ℓ]
        unfold MID_N; ring

theorem probMidCov_nonneg (ℓ : Fin 8) (m v r : Nat) : 0 ≤ probMidCov ℓ m v r := by
  unfold probMidCov; positivity

theorem probMidCov_le_one (ℓ : Fin 8) (m v r : Nat) : probMidCov ℓ m v r ≤ 1 := by
  unfold probMidCov
  rw [div_le_one (by positivity)]
  exact_mod_cast midCovCount_le_den ℓ v (m - v) r

/-- Extract per-`(m, v, r)` verification from `checkLmRow m v = true`. -/
private theorem checkLmRow_loop_spec (m v : Nat) :
    ∀ (r0 : Nat) (qRows : List (List Nat)) (lmRest : List Nat),
      checkLmRow.loop (mbivMidSpec v (m - v) 0) (mbivMidSpec v (m - v) 1)
        (mbivMidSpec v (m - v) 2) (mbivMidSpec v (m - v) 3)
        (mbivMidSpec v (m - v) 4) (mbivMidSpec v (m - v) 5)
        (mbivMidSpec v (m - v) 6) (mbivMidSpec v (m - v) 7)
        (40 * 40 ^ v * 280 ^ (m - v)) r0 (7 ^ r0) qRows lmRest = true →
      ∀ k, k < qRows.length →
        let qr := qRows.getD k []
        let lv := lmRest.getD k SCALE_160
        let posSum := mbivMidSpec v (m - v) 0 * qr.getD 0 0 + mbivMidSpec v (m - v) 3 * qr.getD 3 0 +
                      mbivMidSpec v (m - v) 5 * qr.getD 5 0 + mbivMidSpec v (m - v) 6 * qr.getD 6 0
        let negSum := mbivMidSpec v (m - v) 1 * qr.getD 1 0 + mbivMidSpec v (m - v) 2 * qr.getD 2 0 +
                      mbivMidSpec v (m - v) 4 * qr.getD 4 0 + mbivMidSpec v (m - v) 7 * qr.getD 7 0
        posSum <<< 160 ≤ (negSum <<< 160) + lv * (40 * 40 ^ v * 280 ^ (m - v) * 7 ^ (r0 + k)) ∧
        lv ≤ SCALE_160 := by
  intro r0 qRows
  induction qRows generalizing r0 with
  | nil => intro _ _ k hk; simp at hk
  | cons qr qrs ih =>
    intro lmRest hloop k hk
    cases lmRest with
    | nil => simp [checkLmRow.loop] at hloop
    | cons lv lvs =>
      simp only [checkLmRow.loop, Bool.and_eq_true, decide_eq_true_eq] at hloop
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        exact hloop.1
      | succ k' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
        simp only [List.getD_cons_succ, show r0 + (k' + 1) = (r0 + 1) + k' by omega]
        have hpow : 7 ^ r0 * 7 = 7 ^ (r0 + 1) := by rw [pow_succ]
        rw [hpow] at hloop
        exact ih (r0 + 1) lvs hloop.2 k' hk

theorem qExtTbl_length : qExtTbl.length = 21 := by decide

theorem qExtTbl_getD_eq (r mask : Nat) (hr : r ≤ 20) (hm : mask < 8) :
    ((qExtTbl.getD r []).getD mask 0 : Int) = qExtNum r mask := by
  have h1 := List.all_eq_true.mp qExtTbl_ok r (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 mask (List.mem_range.mpr hm)
  simpa using h2

theorem checkLmRow_of_le (m v : Nat) (hm : m ≤ MID_M_CAP) (hv : v ≤ m) :
    checkLmRow m v = true := by
  unfold MID_M_CAP at hm
  by_cases h1 : m < 9
  · exact List.all_eq_true.mp (List.all_eq_true.mp checkLmAll_0_8 m (List.mem_range.mpr h1)) v
      (List.mem_range.mpr (by omega))
  · by_cases h2 : m < 14
    · have hk : m - 9 < 5 := by omega
      have hrow := List.all_eq_true.mp checkLmAll_9_13 (m - 9) (List.mem_range.mpr hk)
      have heq : m - 9 + 9 = m := by omega
      dsimp only at hrow; rw [heq] at hrow
      exact List.all_eq_true.mp hrow v (List.mem_range.mpr (by omega))
    · have hk : m - 14 < 3 := by omega
      have hrow := List.all_eq_true.mp checkLmAll_14_16 (m - 14) (List.mem_range.mpr hk)
      have heq : m - 14 + 14 = m := by omega
      dsimp only at hrow; rw [heq] at hrow
      exact List.all_eq_true.mp hrow v (List.mem_range.mpr (by omega))

/-- **Main LocalMid Theorem**: for ALL `ℓ : Fin 8`, ALL `m v r` with `v ≤ m`,
    `probMidCov ℓ m v r ≤ lm160 m v r / 2^160`. -/
theorem probMidCov_le_lm160 (ℓ : Fin 8) (m v r : Nat) (hvm : v ≤ m) :
    probMidCov ℓ m v r ≤ (lm160 m v r : ℚ) / (SCALE_160 : ℚ) := by
  by_cases hmr : m ≤ MID_M_CAP ∧ r ≤ MID_R_CAP
  · rcases hmr with ⟨hm, hr⟩
    have hchk : checkLmRow m v = true := checkLmRow_of_le m v hm hvm
    have hspec := checkLmRow_loop_spec m v 0 qExtTbl ((lm160ByM m).getD v []) hchk r
      (by rw [qExtTbl_length]; unfold MID_R_CAP at hr; omega)
    dsimp only at hspec
    have hlm : lm160 m v r = ((lm160ByM m).getD v []).getD r SCALE_160 := by
      unfold lm160; rw [if_pos ⟨hm, hvm, hr⟩]
    have hnat := hspec.1
    rw [Nat.zero_add, ← hlm] at hnat
    have hshift : ∀ n : Nat, n <<< 160 = n * SCALE_160 := fun n => by rw [Nat.shiftLeft_eq]; rfl
    rw [hshift, hshift] at hnat
    have hq0 := qExtTbl_getD_eq r 0 hr (by decide)
    have hq1 := qExtTbl_getD_eq r 1 hr (by decide)
    have hq2 := qExtTbl_getD_eq r 2 hr (by decide)
    have hq3 := qExtTbl_getD_eq r 3 hr (by decide)
    have hq4 := qExtTbl_getD_eq r 4 hr (by decide)
    have hq5 := qExtTbl_getD_eq r 5 hr (by decide)
    have hq6 := qExtTbl_getD_eq r 6 hr (by decide)
    have hq7 := qExtTbl_getD_eq r 7 hr (by decide)
    have hie := midCovCount_ie ℓ v (m - v) r
    have hcnt_le : midCovCount ℓ v (m - v) r * SCALE_160 ≤
        lm160 m v r * (40 * 40 ^ v * 280 ^ (m - v) * 7 ^ r) := by
      zify at hnat ⊢
      rw [← hq0, ← hq1, ← hq2, ← hq3, ← hq4, ← hq5, ← hq6, ← hq7] at hie
      rw [hie, sub_mul]
      linarith
    unfold probMidCov
    rw [div_le_div_iff₀ (by positivity) (by unfold SCALE_160; positivity)]
    exact_mod_cast hcnt_le
  · have hlm : lm160 m v r = SCALE_160 := by
      unfold lm160; rw [if_neg]; intro h; exact hmr ⟨h.1, h.2.2⟩
    rw [hlm, div_self (by unfold SCALE_160; positivity)]
    exact probMidCov_le_one ℓ m v r

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
