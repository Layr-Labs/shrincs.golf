import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Local Owner-Tree Coverage Table for Wave B `Bgs4_S1_H37_b0_2998`

Proves the exact inclusion-exclusion local coverage counts `ieLocalSum m v` for
`(L = 6, t = 64, c = [2, 3, 4, 4, 5, 4, 5], E = 11, N = 4604)` across all 15 pairs
`1 ≤ m ≤ 6, 1 ≤ v ≤ min(m, 3)` with zero `sorry`, zero `bv_decide`, zero `native_decide`,
and zero floating-point arithmetic.

Kernel performance design:
- Reindexes `(e, S)` by `g : Fin 7 → Fin 6` (`S = supp g`), collapsing `616,192` `(e, S)`
  pairs into `1,947` internal nodes + `5,243` leaf-parent nodes via left-to-right pure-`Nat`
  DP carrying `(dpFree, dpA, accD)` and leaf-parent collapse at `idx = 6`.
- Splits into 15 `(g0, g1)` slices via abstract-function unfolding lemmas (`bgsStep_idx0`,
  `bgsStep_idx1`), eliminating duplicate kernel replay in CI's comparator.
-/

namespace ShrincsGolfCandidate.Bgs4.BgsLocal

open scoped BigOperators

/-! ### 1. Locked BGS-CC Code Parameters & Owner-Tree Predicate -/

def BGS_L : Nat := 6
def BGS_T : Nat := 64
def BGS_E : Nat := 11
def BGS_N : Nat := 4604

def bgsCapNat : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 4 => 5
  | 6 => 5
  | _ => 4

def bgsCap (j : Fin 7) : Nat := bgsCapNat j.val

abbrev BgsDigits := Fin 7 → Fin 6

def bgsSum (u : BgsDigits) : Nat := ∑ j : Fin 7, (u j).val

def validBgs : Finset BgsDigits :=
  Finset.univ.filter fun u : BgsDigits => (∀ j : Fin 7, (u j).val ≤ bgsCap j) ∧ bgsSum u = BGS_E

theorem mem_validBgs {u : BgsDigits} :
    u ∈ validBgs ↔ (∀ j : Fin 7, (u j).val ≤ bgsCap j) ∧ bgsSum u = BGS_E := by
  simp [validBgs]

/-- Leaves `a, b ∈ Fin 64` share their root-to-depth-`j` tree prefix (`j = 0..6`). -/
def sharesPrefix (j : Nat) (a b : Fin 64) : Prop :=
  a.val / 2 ^ (6 - j) = b.val / 2 ^ (6 - j)

instance (j : Nat) (a b : Fin 64) : Decidable (sharesPrefix j a b) := by
  unfold sharesPrefix; infer_instance

/-- Leaves `a, b ∈ Fin 64` diverge at tree depth `j ∈ Fin 6` (`j = 0`: root split, `j = 5`: sibling leaf). -/
def divergesAt (j : Fin 6) (a b : Fin 64) : Prop :=
  sharesPrefix j.val a b ∧ ¬ sharesPrefix (j.val + 1) a b

instance (j : Fin 6) (a b : Fin 64) : Decidable (divergesAt j a b) := by
  unfold divergesAt; infer_instance

def otherLeaves (target : Fin 64) : Finset (Fin 64) :=
  Finset.univ.erase target

theorem card_otherLeaves (target : Fin 64) : (otherLeaves target).card = 63 := by
  simp [otherLeaves]

/-- Prior `(a, x)` covers requirement `i ∈ Fin 7` of target `(ℓ*, e)` in an owner tree:
    - `i < 6`: sibling edge at depth `i + 1` (opened outright if diverging at `i`, or via chain if sharing depth `i + 1`).
    - `i = 6`: leaf guard chain (opened only at the target leaf `a = ℓ*` with `e 6 ≤ x 6`). -/
def priorCoversReq (target prior : Fin 64 × BgsDigits) (i : Fin 7) : Prop :=
  if hi : i.val < 6 then
    divergesAt ⟨i.val, hi⟩ prior.1 target.1 ∨
      (sharesPrefix (i.val + 1) prior.1 target.1 ∧ (target.2 i).val ≤ (prior.2 i).val)
  else
    prior.1 = target.1 ∧ (target.2 i).val ≤ (prior.2 i).val

instance (target prior : Fin 64 × BgsDigits) (i : Fin 7) : Decidable (priorCoversReq target prior i) := by
  unfold priorCoversReq; infer_instance

private theorem sharesPrefix_mono {k j : Nat} {a b : Fin 64}
    (hk : k ≤ j) (hj : j ≤ 6) (h : sharesPrefix j a b) : sharesPrefix k a b := by
  unfold sharesPrefix at h ⊢
  have hsub : 6 - k = (6 - j) + (j - k) := by omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem sharesPrefix_of_divergesAt_lt (a target : Fin 64) (j i : Fin 6)
    (h : divergesAt j a target) (hlt : i.val < j.val) : sharesPrefix (i.val + 1) a target :=
  sharesPrefix_mono (by omega) (by omega) h.1

theorem not_sharesPrefix_of_divergesAt_gt (a target : Fin 64) (j i : Fin 6)
    (h : divergesAt j a target) (hgt : j.val < i.val) : ¬ sharesPrefix (i.val + 1) a target :=
  fun hsp => h.2 (sharesPrefix_mono (by omega) (by omega) hsp)

theorem not_divergesAt_of_ne (a target : Fin 64) (j i : Fin 6)
    (hj : divergesAt j a target) (hne : i ≠ j) : ¬ divergesAt i a target := by
  intro hi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hi.2 (sharesPrefix_mono (by omega) (by omega) hj.1)
  · exact hj.2 (sharesPrefix_mono (by omega) (by omega) hi.1)

theorem divergesAt_mem_otherLeaves {target a : Fin 64} {j : Fin 6}
    (h : divergesAt j a target) : a ∈ otherLeaves target := by
  simp only [otherLeaves, Finset.mem_erase, Finset.mem_univ, and_true]
  intro heq; subst heq; exact h.2 rfl

theorem exists_unique_divergesAt (target a : Fin 64) (hne : a ≠ target) :
    ∃! j : Fin 6, divergesAt j a target := by
  have h0 : sharesPrefix 0 a target := by
    unfold sharesPrefix; have := a.isLt; have := target.isLt; omega
  have h6 : ¬ sharesPrefix 6 a target := by
    unfold sharesPrefix; intro h; apply hne; exact Fin.ext (by simpa using h)
  have mkU : ∀ j : Fin 6, divergesAt j a target → ∃! j' : Fin 6, divergesAt j' a target :=
    fun j hj => ⟨j, hj, fun j' hj' => by_contra fun hne' => not_divergesAt_of_ne a target j j' hj hne' hj'⟩
  by_cases h1 : sharesPrefix 1 a target
  · by_cases h2 : sharesPrefix 2 a target
    · by_cases h3 : sharesPrefix 3 a target
      · by_cases h4 : sharesPrefix 4 a target
        · by_cases h5 : sharesPrefix 5 a target
          · exact mkU ⟨5, by decide⟩ ⟨h5, h6⟩
          · exact mkU ⟨4, by decide⟩ ⟨h4, h5⟩
        · exact mkU ⟨3, by decide⟩ ⟨h3, h4⟩
      · exact mkU ⟨2, by decide⟩ ⟨h2, h3⟩
    · exact mkU ⟨1, by decide⟩ ⟨h1, h2⟩
  · exact mkU ⟨0, by decide⟩ ⟨h0, h1⟩

theorem card_divergesAt (target : Fin 64) (j : Fin 6) :
    (Finset.univ.filter fun a : Fin 64 => divergesAt j a target).card = 2 ^ (5 - j.val) := by
  let s := 2 ^ (5 - j.val)
  have hsPos : 0 < s := Nat.two_pow_pos _
  have h2s : 2 ^ (6 - j.val) = s * 2 := by
    have : 6 - j.val = (5 - j.val) + 1 := by omega
    rw [this, pow_succ]
  let q := target.val / s
  let sib := if q % 2 = 0 then q + 1 else q - 1
  have hiff : ∀ a : Fin 64, divergesAt j a target ↔ a.val / s = sib := by
    intro a
    unfold divergesAt sharesPrefix
    rw [show 6 - (j.val + 1) = 5 - j.val by omega, h2s, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    show (a.val / s / 2 = q / 2 ∧ a.val / s ≠ q) ↔ a.val / s = sib
    have aux : ∀ x y : Nat, (x / 2 = y / 2 ∧ x ≠ y) ↔ x = if y % 2 = 0 then y + 1 else y - 1 := by
      intro x y; split_ifs <;> omega
    exact aux (a.val / s) q
  have hbound : ∀ r : Fin s, sib * s + r.val < 64 := by
    intro r
    have hqLt : (sib + 1) * s ≤ 64 := by
      have hdiv : q < 64 / s := by
        have ht := target.isLt
        exact Nat.div_lt_of_lt_mul (by
          have : s ∣ 64 := by
            have : 64 = 2 ^ 6 := rfl
            rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
          rw [Nat.mul_div_cancel' this]; exact ht)
      have hdivEven : (64 / s) % 2 = 0 := by
        have : 64 / s = 2 ^ (j.val + 1) := by
          have h64 : 64 = 2 ^ (j.val + 1) * s := by
            change 2 ^ 6 = 2 ^ (j.val + 1) * 2 ^ (5 - j.val)
            rw [← pow_add, show j.val + 1 + (5 - j.val) = 6 by omega]
          rw [h64, Nat.mul_div_cancel _ hsPos]
        rw [this, pow_succ]; omega
      have aux2 : ∀ y m : Nat, y < m → m % 2 = 0 → (if y % 2 = 0 then y + 1 else y - 1) < m := by
        intro y m h1 h2; split_ifs <;> omega
      have hsibLt : sib < 64 / s := aux2 q (64 / s) hdiv hdivEven
      have hmul : s * (64 / s) = 64 := Nat.mul_div_cancel' (by
        change 2 ^ (5 - j.val) ∣ 2 ^ 6; exact Nat.pow_dvd_pow 2 (by omega))
      nlinarith
    have hr := r.isLt; nlinarith
  rw [show (2 ^ (5 - j.val) : Nat) = (Finset.univ : Finset (Fin s)).card by simp [s]]
  symm
  apply Finset.card_bij (fun (r : Fin s) _ => (⟨sib * s + r.val, hbound r⟩ : Fin 64))
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    rw [Nat.mul_comm sib s, Nat.mul_add_div hsPos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  · intro r1 _ r2 _ heq
    have hv := congrArg Fin.val heq; simp only at hv
    exact Fin.ext (by omega)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at ha
    refine ⟨⟨a.val % s, Nat.mod_lt _ hsPos⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [← ha, Nat.mul_comm (a.val / s) s, Nat.div_add_mod]

/-- Number of valid codewords `x` with `x_i < e_i` for all `i ∈ S`. -/
def A_count (e : BgsDigits) (S : Finset (Fin 7)) : Nat :=
  (validBgs.filter fun x : BgsDigits => ∀ i ∈ S, (x i).val < (e i).val).card

/-- Number of `(otherLeaf, codeword)` pairs failing every requirement in `S`. -/
def D_count (e : BgsDigits) (S : Finset (Fin 7)) : Nat :=
  ∑ j : Fin 6, if (⟨j.val, by omega⟩ : Fin 7) ∈ S then 0
    else 2 ^ (5 - j.val) * A_count e (S.filter fun i : Fin 7 => i.val < j.val)

/-- Exact inclusion-exclusion numerator for `(m, v)` in one owner tree. -/
def ieLocalSum (m v : Nat) : Int :=
  ∑ e ∈ validBgs, ∑ S : Finset (Fin 7),
    (-1 : Int) ^ S.card * (A_count e S : Int) ^ v * (D_count e S : Int) ^ (m - v)

theorem A_count_eq_card_sameFailing (target : Fin 64) (e : BgsDigits) (S : Finset (Fin 7)) :
    (validBgs.filter fun x : BgsDigits => ∀ i ∈ S, ¬ priorCoversReq (target, e) (target, x) i).card =
      A_count e S := by
  unfold A_count
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
  unfold priorCoversReq
  by_cases hi : i.val < 6
  · simp only [hi, ↓reduceDIte]
    have hnd : ¬ divergesAt ⟨i.val, hi⟩ target target := fun h => h.2 rfl
    have hsp : sharesPrefix (i.val + 1) target target := rfl
    simp only [hnd, false_or, hsp, true_and, not_le]
  · simp only [hi, ↓reduceDIte, true_and, not_le]

theorem D_count_eq_card_otherFailing (target : Fin 64) (e : BgsDigits) (S : Finset (Fin 7)) :
    ((otherLeaves target ×ˢ validBgs).filter fun p => ∀ i ∈ S, ¬ priorCoversReq (target, e) p i).card =
      D_count e S := by
  let F : Fin 6 → Finset (Fin 64 × BgsDigits) := fun j =>
    ((Finset.univ.filter fun a : Fin 64 => divergesAt j a target) ×ˢ validBgs).filter
      fun p => ∀ i ∈ S, ¬ priorCoversReq (target, e) p i
  have hpart : ((otherLeaves target ×ˢ validBgs).filter fun p => ∀ i ∈ S, ¬ priorCoversReq (target, e) p i) =
      Finset.univ.biUnion F := by
    ext ⟨a, x⟩
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ha, hx⟩, hfail⟩
      have hne : a ≠ target := (Finset.mem_erase.mp ha).1
      rcases exists_unique_divergesAt target a hne with ⟨j, hj, _⟩
      exact ⟨j, ⟨hj, hx⟩, hfail⟩
    · rintro ⟨j, ⟨hj, hx⟩, hfail⟩
      exact ⟨⟨divergesAt_mem_otherLeaves hj, hx⟩, hfail⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) F := by
    intro j1 _ j2 _ hne
    change Disjoint (F j1) (F j2); rw [Finset.disjoint_left]
    intro ⟨a, x⟩ h1 h2
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    exact not_divergesAt_of_ne a target j1 j2 h1.1.1 hne.symm h2.1.1
  rw [hpart, Finset.card_biUnion hdisj]
  unfold D_count
  apply Finset.sum_congr rfl
  intro j _
  let j7 : Fin 7 := ⟨j.val, by omega⟩
  by_cases hjS : j7 ∈ S
  · rw [if_pos hjS]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨a, x⟩ hmem hfail
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hcov : priorCoversReq (target, e) (a, x) j7 := by
      unfold priorCoversReq
      simp only [j7, j.isLt, ↓reduceDIte]
      exact Or.inl hmem.1
    exact hfail j7 hjS hcov
  · rw [if_neg hjS]
    have heqF : F j = (Finset.univ.filter fun a : Fin 64 => divergesAt j a target) ×ˢ
        (validBgs.filter fun x : BgsDigits => ∀ i ∈ S.filter (fun i : Fin 7 => i.val < j.val), (x i).val < (e i).val) := by
      ext ⟨a, x⟩
      simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hdiv, hx⟩, hfail⟩
        refine ⟨hdiv, hx, fun i hi => ?_⟩
        obtain ⟨hiS, hilt⟩ := hi
        have hi6 : i.val < 6 := by omega
        have hnf := hfail i hiS
        unfold priorCoversReq at hnf
        simp only [hi6, ↓reduceDIte, not_or, not_and, not_le] at hnf
        exact hnf.2 (sharesPrefix_of_divergesAt_lt a target j ⟨i.val, hi6⟩ hdiv hilt)
      · rintro ⟨hdiv, hx, hlt⟩
        refine ⟨⟨hdiv, hx⟩, fun i hiS hcov => ?_⟩
        unfold priorCoversReq at hcov
        by_cases hi6 : i.val < 6
        · simp only [hi6, ↓reduceDIte] at hcov
          rcases lt_trichotomy i.val j.val with hilt | hieq | higt
          · rcases hcov with hdi | ⟨_, hle⟩
            · exact not_divergesAt_of_ne a target j ⟨i.val, hi6⟩ hdiv (Fin.ne_of_val_ne (by dsimp only; omega)) hdi
            · have := hlt i ⟨hiS, hilt⟩; omega
          · have : i = j7 := Fin.ext hieq
            exact hjS (this ▸ hiS)
          · rcases hcov with hdi | ⟨hsp, _⟩
            · exact not_divergesAt_of_ne a target j ⟨i.val, hi6⟩ hdiv (Fin.ne_of_val_ne (by dsimp only; omega)) hdi
            · exact not_sharesPrefix_of_divergesAt_gt a target j ⟨i.val, hi6⟩ hdiv higt hsp
        · simp only [hi6, ↓reduceDIte] at hcov
          exact (Finset.mem_erase.mp (divergesAt_mem_otherLeaves hdiv)).1 hcov.1
    rw [heqF, Finset.card_product, card_divergesAt target j]
    rfl

/-! ### 2. `Acc15` Pure-`Nat` Kernel Evaluator & 15-Slice Abstract-Lemma Decomposition -/

structure Acc15 where
  a11 : Nat
  a21 : Nat
  a22 : Nat
  a31 : Nat
  a32 : Nat
  a33 : Nat
  a41 : Nat
  a42 : Nat
  a43 : Nat
  a51 : Nat
  a52 : Nat
  a53 : Nat
  a61 : Nat
  a62 : Nat
  a63 : Nat
  deriving DecidableEq

def Acc15.get (a : Acc15) : Nat → Nat → Nat
  | 1, 1 => a.a11
  | 2, 1 => a.a21
  | 2, 2 => a.a22
  | 3, 1 => a.a31
  | 3, 2 => a.a32
  | 3, 3 => a.a33
  | 4, 1 => a.a41
  | 4, 2 => a.a42
  | 4, 3 => a.a43
  | 5, 1 => a.a51
  | 5, 2 => a.a52
  | 5, 3 => a.a53
  | 6, 1 => a.a61
  | 6, 2 => a.a62
  | 6, 3 => a.a63
  | _, _ => 0

def Acc15.add (a b : Acc15) : Acc15 :=
  ⟨a.a11 + b.a11, a.a21 + b.a21, a.a22 + b.a22,
   a.a31 + b.a31, a.a32 + b.a32, a.a33 + b.a33,
   a.a41 + b.a41, a.a42 + b.a42, a.a43 + b.a43,
   a.a51 + b.a51, a.a52 + b.a52, a.a53 + b.a53,
   a.a61 + b.a61, a.a62 + b.a62, a.a63 + b.a63⟩

theorem Acc15.get_add (a b : Acc15) (m v : Nat) :
    (a.add b).get m v = a.get m v + b.get m v := by
  match m, v with
  | 1, 1 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3
  | 4, 1 | 4, 2 | 4, 3 | 5, 1 | 5, 2 | 5, 3
  | 6, 1 | 6, 2 | 6, 3 => rfl
  | 0, _ | 1, 0 | 1, _ + 2 | 2, 0 | 2, _ + 3
  | 3, 0 | 3, _ + 4 | 4, 0 | 4, _ + 4 | 5, 0 | 5, _ + 4
  | 6, 0 | 6, _ + 4 | _ + 7, _ => simp [Acc15.get]

def addPair (p q : Acc15 × Acc15) : Acc15 × Acc15 :=
  (p.1.add q.1, p.2.add q.2)

def pairDiff (p : Acc15 × Acc15) (m v : Nat) : Int :=
  (p.1.get m v : Int) - (p.2.get m v : Int)

theorem pairDiff_add (p q : Acc15 × Acc15) (m v : Nat) :
    pairDiff (addPair p q) m v = pairDiff p m v + pairDiff q m v := by
  simp only [pairDiff, addPair, Acc15.get_add, Nat.cast_add]; ring

def mkLeafAcc (w1 w2 w3 D : Nat) : Acc15 :=
  let d1 := D
  let d2 := d1 * D
  let d3 := d2 * D
  let d4 := d3 * D
  let d5 := d4 * D
  ⟨w1,
   w1 * d1, w2,
   w1 * d2, w2 * d1, w3,
   w1 * d3, w2 * d2, w3 * d1,
   w1 * d4, w2 * d3, w3 * d2,
   w1 * d5, w2 * d4, w3 * d3⟩

theorem mkLeafAcc_get (w1 w2 w3 D m v : Nat)
    (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (mkLeafAcc w1 w2 w3 D).get m v =
      (if v = 1 then w1 else if v = 2 then w2 else w3) * D ^ (m - v) := by
  interval_cases m <;> interval_cases v <;>
    simp only [mkLeafAcc, Acc15.get, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;> ring

def sumDown (dp : List Nat) (s : Nat) : Nat → Nat
  | 0 => dp.getD s 0
  | k + 1 => dp.getD s 0 + (match s with | 0 => 0 | s' + 1 => sumDown dp s' k)

def convWinGo (cap : Nat) (dp : List Nat) (s : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 => sumDown dp s cap :: convWinGo cap dp (s + 1) rem

def convWin (cap : Nat) (dp : List Nat) : List Nat :=
  convWinGo cap dp 0 12

def dotList : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

def initDp : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def sufTableAux : Nat → List Nat
  | 0 => initDp
  | n + 1 => convWin (bgsCapNat (6 - n)) (sufTableAux n)

/-- Static suffix DP table for coordinates `j..6` (`j = 0..7`). -/
def sufTable (j : Nat) : List Nat := sufTableAux (7 - j)

def sufRev (j : Nat) : List Nat := (sufTable j).reverse

/-- Precomputed concrete `sufRev 0..5` lists so kernel evaluation never recomputes `sufTable`. -/
def sufRevFast : Nat → List Nat
  | 0 => [4604, 3770, 2875, 2033, 1325, 789, 424, 202, 83, 28, 7, 1]
  | 1 => [1785, 1556, 1263, 951, 661, 421, 243, 125, 56, 21, 6, 1]
  | 2 => [504, 486, 435, 360, 275, 193, 123, 70, 35, 15, 5, 1]
  | 3 => [92, 105, 110, 105, 92, 74, 54, 35, 20, 10, 4, 1]
  | 4 => [10, 15, 20, 23, 24, 23, 20, 15, 10, 6, 3, 1]
  | _ => [0, 0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1]

private theorem sufRevFast_eq (j : Nat) (hj : j ≤ 5) : sufRevFast j = sufRev j := by
  interval_cases j <;> rfl

def sumFlipLoop (rem : Nat) (dpFree : List Nat) (ps0 ps1 ps2 ps3 ps4 : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, w1, w2, w3 => (w1, w2, w3)
  | val + 1, w1, w2, w3 =>
    let mv := dpFree.getD (rem - (val + 1)) 0
    let av := match val with
      | 0 => ps0 | 1 => ps1 | 2 => ps2 | 3 => ps3 | _ => ps4
    let a1 := mv * av
    let a2 := a1 * av
    let a3 := a2 * av
    sumFlipLoop rem dpFree ps0 ps1 ps2 ps3 ps4 val (w1 + a1) (w2 + a2) (w3 + a3)

def bgsLeaf (rem : Nat) (parity : Bool) (dpFree dpA : List Nat) (accD : Nat) : Acc15 × Acc15 :=
  let ps0 := dpA.getD 11 0
  let ps1 := ps0 + dpA.getD 10 0
  let ps2 := ps1 + dpA.getD 9 0
  let ps3 := ps2 + dpA.getD 8 0
  let ps4 := ps3 + dpA.getD 7 0
  let ps5 := ps4 + dpA.getD 6 0
  let mult0 := sumDown dpFree rem 5
  let wS1 := mult0 * ps5
  let wS2 := wS1 * ps5
  let wS3 := wS2 * ps5
  let (wF1, wF2, wF3) := sumFlipLoop rem dpFree ps0 ps1 ps2 ps3 ps4 (min 5 rem) 0 0 0
  let sameAcc := mkLeafAcc wS1 wS2 wS3 accD
  let flipAcc := mkLeafAcc wF1 wF2 wF3 accD
  if parity then (flipAcc, sameAcc) else (sameAcc, flipAcc)

def bgsBranch (recFn : Nat → Bool → List Nat → List Nat → Nat → Acc15 × Acc15)
    (rem : Nat) (parity : Bool) (dpFree dpA : List Nat) (accD : Nat)
    (lo : Nat) : Nat → Acc15 × Acc15 → Acc15 × Acc15
  | 0, acc => acc
  | n + 1, acc =>
    let sub := recFn (rem - lo) (!parity) dpFree (convWin (lo - 1) dpA) accD
    bgsBranch recFn rem parity dpFree dpA accD (lo + 1) n (addPair acc sub)

def bgsStep (recFn : Nat → Bool → List Nat → List Nat → Nat → Acc15 × Acc15)
    (idx rem : Nat) (parity : Bool) (dpFree dpA : List Nat) (accD : Nat) : Acc15 × Acc15 :=
  let c := bgsCapNat idx
  let addD := dotList dpA (sufRevFast idx) * 2 ^ (5 - idx)
  let acc0 := recFn rem parity (convWin c dpFree) (convWin c dpA) (accD + addD)
  bgsBranch recFn rem parity dpFree dpA accD 1 (min c rem) acc0

def bgsRecAux : Nat → Nat → Bool → List Nat → List Nat → Nat → Acc15 × Acc15
  | 0, rem, parity, dpFree, dpA, accD => bgsLeaf rem parity dpFree dpA accD
  | k + 1, rem, parity, dpFree, dpA, accD =>
    bgsStep (bgsRecAux k) (5 - k) rem parity dpFree dpA accD

def bgsTotal : Acc15 × Acc15 := bgsRecAux 6 11 false initDp initDp 0

def applyCoord (idx g : Nat) (st : Nat × Bool × List Nat × List Nat × Nat) :
    Nat × Bool × List Nat × List Nat × Nat :=
  let (rem, parity, dpFree, dpA, accD) := st
  if g = 0 then
    let c := bgsCapNat idx
    (rem, parity, convWin c dpFree, convWin c dpA, accD + dotList dpA (sufRevFast idx) * 2 ^ (5 - idx))
  else
    (rem - g, !parity, dpFree, convWin (g - 1) dpA, accD)

def bgsSlice (g0 g1 : Nat) : Acc15 × Acc15 :=
  let (rem, parity, dpFree, dpA, accD) := applyCoord 1 g1 (applyCoord 0 g0 (11, false, initDp, initDp, 0))
  bgsRecAux 4 rem parity dpFree dpA accD

private theorem bgsRecAux_succ (k rem : Nat) (parity : Bool) (dpFree dpA : List Nat) (accD : Nat) :
    bgsRecAux (k + 1) rem parity dpFree dpA accD =
      bgsStep (bgsRecAux k) (5 - k) rem parity dpFree dpA accD := rfl

private theorem bgsStep_idx0 (f : Nat → Bool → List Nat → List Nat → Nat → Acc15 × Acc15) :
    bgsStep f 0 11 false initDp initDp 0 =
      addPair (addPair
        (f 11 false (convWin 2 initDp) (convWin 2 initDp) (0 + dotList initDp (sufRevFast 0) * 32))
        (f 10 true initDp (convWin 0 initDp) 0))
        (f 9 true initDp (convWin 1 initDp) 0) := rfl

private theorem bgsStep_idx1 (f : Nat → Bool → List Nat → List Nat → Nat → Acc15 × Acc15)
    (rem : Nat) (hrem : min 3 rem = 3) (parity : Bool) (dpFree dpA : List Nat) (accD : Nat) :
    bgsStep f 1 rem parity dpFree dpA accD =
      addPair (addPair (addPair
        (f rem parity (convWin 3 dpFree) (convWin 3 dpA) (accD + dotList dpA (sufRevFast 1) * 16))
        (f (rem - 1) (!parity) dpFree (convWin 0 dpA) accD))
        (f (rem - 2) (!parity) dpFree (convWin 1 dpA) accD))
        (f (rem - 3) (!parity) dpFree (convWin 2 dpA) accD) := by
  unfold bgsStep; dsimp only; rw [show bgsCapNat 1 = 3 from rfl, hrem]; rfl

private theorem bgsTotal_eq_sum_slices :
    bgsTotal =
      (addPair (addPair (addPair (addPair (addPair (bgsSlice 0 0) (bgsSlice 0 1)) (bgsSlice 0 2)) (bgsSlice 0 3)) (addPair (addPair (addPair (bgsSlice 1 0) (bgsSlice 1 1)) (bgsSlice 1 2)) (bgsSlice 1 3))) (addPair (addPair (addPair (bgsSlice 2 0) (bgsSlice 2 1)) (bgsSlice 2 2)) (bgsSlice 2 3))) := by
  unfold bgsTotal
  rw [bgsRecAux_succ, show 5 - 5 = 0 from rfl, bgsStep_idx0]
  rw [bgsRecAux_succ, bgsRecAux_succ, bgsRecAux_succ, show 5 - 4 = 1 from rfl,
      bgsStep_idx1 _ 11 rfl, bgsStep_idx1 _ 10 rfl, bgsStep_idx1 _ 9 rfl]
  rfl

set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_0_0 : bgsSlice 0 0 = (⟨48320587, 13102731953208, 139905990009, 3577601332988812782, 39198970338586238, 534922094150143, 982991026870479919823046, 11030253640702593087616, 152411305124240809278, 271622895028091953058607739218, 3115502238031543504403868944, 43529884354995141842977344, 75437164309721621931940297138653078, 882850146749651147303064173489596, 12457999396434218527904157740172⟩, ⟨48063273, 12929501173622, 126773650755, 3498194656743433154, 34554598088682130, 403916276146005, 951487168691861840614928, 9457892658721849999974, 110572828216449677096, 260054976625558512202028078126, 2598723298598600681546082616, 30378354933572204044673384, 71391153691416308511082501555740992, 716592929619563675287258011649290, 8374006348277748240875587269710⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_0_1 : bgsSlice 0 1 = (⟨3627087, 589165305435, 2873620749, 95840782625403195, 469285383421607, 2740675853517, 15612537886252715392977, 76723090316650906803, 448318481723060679, 2546727903608277148225237599, 12556822673210889354504305, 73408073393408707048767, 415961844185582441372580348778785, 2057222366125190322318892578495, 12031379159216447500311346797⟩, ⟨3652188, 596739232211, 3353255266, 97679239278968535, 557880881547221, 4125449120544, 16016519474153846024585, 92905799230055475265, 691680527370681533, 2630536502629609892409768939, 15486010094303362332457343, 116022785862486541145961, 432706438231075682403430962673481, 2583464013970867557096034981549, 19470074968340075391774141815⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_0_2 : bgsSlice 0 2 = (⟨5317104, 936831956420, 7977546756, 165786378288520484, 1417201932222292, 14352889768716, 29457795517476139295246, 252613651027130111600, 2556417458252062442, 5253904828089451802766459056, 45170004052914590316184990, 456699942301124471560154, 940298270756113962148767422817110, 8100635854155591046407015974444, 81820001541742312278337798052⟩, ⟨5384721, 961297998765, 9670945721, 172532345851023253, 1780601076420165, 23037116394369, 31115458376505284661189, 328687526523581271017, 4292711981104432263, 5635862880151620107548192933, 60809021201941595735551569, 800798645181917944787011, 1024758963475180987201874690653725, 11271692766514079389599447900065, 149530892048973886461203355003⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_0_3 : bgsSlice 0 3 = (⟨5242560, 984538481795, 10870113246, 186259917608272977, 2060257753148079, 26918742978744, 35472292891847653701401, 392757316850633383837, 5117634004299026351, 6795817436213148572595572709, 75270038929424642900806005, 978005378605723363037145, 1308867891910524146704073923870625, 14494503369995775168573518116897, 187797528135115366255284183233⟩, ⟨5365995, 1030365632207, 13930797213, 199566442131055389, 2781161801585853, 47294989136229, 38941179289691174148389, 557257223449261192979, 9569970716069798945, 7646741405016450072623281281, 111988265557810905844751415, 1939183212440471939584803, 1509613886742713184277779287274317, 22559930565620424035272658110271, 393386140562530767504011977007⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_1_0 : bgsSlice 1 0 = (⟨5558440, 263629367823, 5539046492, 12841808025721121, 269030526779667, 6653893138030, 638854948814020285167, 13324121317239310861, 325575737490869631, 32307057574291527165900761, 670472105721706872042159, 16204776200973317268365, 1654705008718928561049356168103, 34174135603201781894984457373, 818094636193409446963655571⟩, ⟨5609112, 272842616393, 6457529054, 13697010730400861, 337885971800243, 9914424306456, 703913284359240162311, 17960635957599508715, 535015393237948991, 36798143091290017314957257, 965129809192545298878341, 29084878225456655470103, 1947603571756343853529557334103, 52250992674772853690391534575, 1588960526196129855475093325⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_1_1 : bgsSlice 1 1 = (⟨382575, 2263344703, 130620031, 15624617492957, 910981506991, 59211371877, 112265472303915763, 6695741196080589, 434368321490161, 820766817216896699957, 49879024678276134871, 3249355593642037979, 6059105919780990831413803, 373606210073785543171869, 24432926026299349618321⟩, ⟨377523, 2039346909, 102295579, 12783830402145, 575549558683, 33240416253, 84665666636574867, 3623222075574047, 189528653646705, 576933400439307511749, 24021016329220888021, 1194298391730901917, 4002633210469914483861819, 163772041949109398053595, 7915027339671808405287⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_1_2 : bgsSlice 1 2 = (⟨580944, 6910066604, 402761464, 94787581421808, 5600796150618, 364971753672, 1347182590651254746, 81356677532435002, 5300415139552778, 19439617138018064327796, 1194439062995129480268, 78124386660419977962, 282885007528171930634709554, 17611416976349440078493110, 1155786668722641756187988⟩, ⟨567516, 6038683773, 299243638, 74381890456337, 3297212398529, 189025582686, 967792020421269687, 40706564259189613, 2108583936288957, 12954446442886141195037, 529556708966549081123, 26038290718937891009, 176537344929783533469780183, 7086433696927314302149705, 338426618900730208542471⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_1_3 : bgsSlice 1 3 = (⟨593277, 10438662204, 615545697, 208735268871546, 12518768018148, 818073316497, 4302085483739596782, 263351541836567730, 17234768215137444, 89803355680227588717942, 5583275717744551440390, 366692130021627073266, 1887839130505401454186408494, 118736119057965075051239838, 7819994231677423062396774⟩, ⟨569361, 8731979056, 424337697, 154842600600226, 6702057747746, 378857429655, 2900369710608515140, 118902906958423600, 6053831834930566, 55885091760609815682874, 2224388460906587228606, 107348577576706058872, 1096228690387635904541513596, 42816133375538864294828488, 2005266936237190996981222⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_2_0 : bgsSlice 2 0 = (⟨7793646, 693671650035, 14501283370, 63366649308723027, 1318006430308247, 32378792228502, 5908619893947838813143, 122145701722810872771, 2962412280406787319, 559843413140374106289112947, 11501060344348164489308027, 275733708590849816491551, 53710392417871029226868525234055, 1096918823573176530333682638387, 26034436569842523395112642843⟩, ⟨7916014, 727500146791, 17567808936, 68913561578325347, 1734327062929043, 51475118987140, 6674195027374691617771, 173611916004282696163, 5225172843800511223, 656764129048583380986687155, 17543675792752927562567915, 533611469753655324812099, 65369170636719746520077033488651, 1784211258984129447681641855659, 54712442239884802734355969219⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_2_1 : bgsSlice 2 1 = (⟨580944, 6910066604, 402761464, 94787581421808, 5600796150618, 364971753672, 1347182590651254746, 81356677532435002, 5300415139552778, 19439617138018064327796, 1194439062995129480268, 78124386660419977962, 282885007528171930634709554, 17611416976349440078493110, 1155786668722641756187988⟩, ⟨567516, 6038683773, 299243638, 74381890456337, 3297212398529, 189025582686, 967792020421269687, 40706564259189613, 2108583936288957, 12954446442886141195037, 529556708966549081123, 26038290718937891009, 176537344929783533469780183, 7086433696927314302149705, 338426618900730208542471⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_2_2 : bgsSlice 2 2 = (⟨795386, 18769651486, 1107087126, 503343263926714, 30193502853786, 1973154925694, 13912426241747025760, 851777805540435882, 55744782897611740, 389467169782957575634534, 24217100130392597025360, 1590523997626529281480, 10979849994754370365312709416, 690653436425803765759993278, 45487073399540735348559430⟩, ⟨763996, 15719312882, 764777292, 373843807712486, 16201419951880, 916603657294, 9391048601208110462, 385478747329600284, 19645257973289540, 242667907685597718630902, 9670969894512949979788, 467191200949932910952, 6383662291236170500930636262, 249640853195876480426280924, 11703807716733062675557664⟩) := by decide +kernel
set_option maxRecDepth 200000 in set_option maxHeartbeats 2000000 in
private theorem eval_slice_2_3 : bgsSlice 2 3 = (⟨729948, 25180595369, 1509262188, 969263160035593, 59182358294845, 3883231102056, 38231066302217295971, 2377030745247489669, 156325664527757825, 1523300686810970249440357, 95967094062832032314575, 6329428883810703188929, 61034381475708022567646646659, 3882323186988117541968234609, 256593722177986339956277835⟩, ⟨680679, 19830109979, 940560327, 667672322657581, 28051889270175, 1555570388733, 23749761298313096537, 943079273343225569, 46896773549169419, 868984132182597097468849, 33463507001855125251501, 1574220959629532682829, 32368180366122565406167455929, 1222129420582349804775819509, 55733081673449652055427945⟩) := by decide +kernel

def totalPos : Acc15 := ⟨79522498, 16641041101686, 185835638592, 4103583410318624012, 44846759567441136, 625430702341120, 1070140380217499597654748, 11891479091125943117362, 164062003500653718426, 286813537937930863624089170672, 3260798842364225136052590162, 45338382377227594859920904, 78157731887900154383872875962119236, 908638328608286716811640746881006, 12766813073272401262861396595004⟩
def totalNeg : Acc15 := ⟨79517894, 16576644916361, 180584445116, 4051941162655491651, 41804580224290197, 543025697148050, 1044976495573263686065553, 10629848257164855346839, 130964382237916664195, 276662873708453980689132650139, 2805561843054393555301799361, 33799257956654178228809949, 74425589959222425271747986150193241, 754846008140374538139485685313335, 8992764985548265463860361263139⟩
def exactNumAcc : Acc15 := ⟨4604, 64396185325, 5251193476, 51642247663132361, 3042179343150939, 82405005193070, 25163884644235911589195, 1261630833961087770523, 33097621262737054231, 10150664229476882934956520533, 455236999309831580750790801, 11539124420573416631110955, 3732141928677729112124889811925995, 153792320467912178672155061567671, 3774048087724135799001035331865⟩

private theorem eval_bgsTotal : bgsTotal = (totalPos, totalNeg) := by
  rw [bgsTotal_eq_sum_slices,
    eval_slice_0_0, eval_slice_0_1, eval_slice_0_2, eval_slice_0_3, eval_slice_1_0, eval_slice_1_1, eval_slice_1_2, eval_slice_1_3, eval_slice_2_0, eval_slice_2_1, eval_slice_2_2, eval_slice_2_3]
  rfl

private theorem pairDiff_total_eq_exact (m v : Nat)
    (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    pairDiff bgsTotal m v = (exactNumAcc.get m v : Int) := by
  rw [eval_bgsTotal]
  interval_cases m <;> interval_cases v <;> decide

/-! ### 3. DP Correctness (`convWin`, `sufTable`, `dotList`) -/

def codeCount (k : Nat) (caps : Fin k → Nat) (s : Nat) : Nat :=
  (Finset.univ.filter fun u : Fin k → Fin 6 =>
    (∀ i : Fin k, (u i).val ≤ caps i) ∧ (∑ i : Fin k, (u i).val) = s).card

private theorem sumDown_eq_sum (dp : List Nat) :
    ∀ k s, sumDown dp s k = ∑ d ∈ Finset.range (min k s + 1), dp.getD (s - d) 0 := by
  intro k
  induction k with
  | zero => intro s; simp [sumDown]
  | succ k ih =>
    intro s
    cases s with
    | zero => simp [sumDown]
    | succ s =>
      simp only [sumDown, ih s]
      have hmin : min (k + 1) (s + 1) = min k s + 1 := by omega
      conv_rhs => rw [hmin, Finset.sum_range_succ', Nat.sub_zero]
      have hsh : (∑ d ∈ Finset.range (min k s + 1), dp.getD (s - d) 0) =
          ∑ d ∈ Finset.range (min k s + 1), dp.getD (s + 1 - (d + 1)) 0 :=
        Finset.sum_congr rfl fun d _ => by congr 1; omega
      rw [hsh, Nat.add_comm]

private theorem convWinGo_length (cap : Nat) (dp : List Nat) :
    ∀ n s, (convWinGo cap dp s n).length = n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro s; simp [convWinGo, ih]

private theorem convWinGo_getD (cap : Nat) (dp : List Nat) :
    ∀ n s i, i < n → (convWinGo cap dp s n).getD i 0 = sumDown dp (s + i) cap := by
  intro n; induction n with
  | zero => intro _ _ hi; omega
  | succ n ih =>
    intro s i hi
    cases i with
    | zero => simp [convWinGo]
    | succ i =>
      simp only [convWinGo, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [← List.getD_eq_getElem?_getD, ih (s + 1) i (by omega), show s + 1 + i = s + (i + 1) by omega]

private theorem convWin_length (cap : Nat) (dp : List Nat) : (convWin cap dp).length = 12 :=
  convWinGo_length cap dp 12 0

private theorem convWin_getD (cap : Nat) (dp : List Nat) (s : Nat) (hs : s ≤ 11) :
    (convWin cap dp).getD s 0 = ∑ d ∈ Finset.range (min cap s + 1), dp.getD (s - d) 0 := by
  unfold convWin
  rw [convWinGo_getD cap dp 12 0 s (by omega), Nat.zero_add, sumDown_eq_sum]

private theorem codeCount_zero (caps : Fin 0 → Nat) (s : Nat) :
    codeCount 0 caps s = if s = 0 then 1 else 0 := by
  unfold codeCount
  by_cases hs : s = 0
  · subst hs
    have h1 : (Finset.univ.filter fun u : Fin 0 → Fin 6 =>
        (∀ i : Fin 0, (u i).val ≤ caps i) ∧ (∑ i : Fin 0, (u i).val) = 0) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; exact ⟨fun i => Fin.elim0 i, by simp⟩
    rw [h1, Finset.card_singleton]; rfl
  · rw [if_neg hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ h; simp only [Fin.sum_univ_zero] at h; exact hs h.2.symm

private theorem codeCount_succ (k : Nat) (caps : Fin (k + 1) → Nat) (hcap : caps (Fin.last k) ≤ 5) (s : Nat) :
    codeCount (k + 1) caps s =
      ∑ d ∈ Finset.range (min (caps (Fin.last k)) s + 1),
        codeCount k (fun i => caps i.castSucc) (s - d) := by
  unfold codeCount
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → Fin 6 =>
      (∀ i : Fin (k + 1), (u i).val ≤ caps i) ∧ (∑ i : Fin (k + 1), (u i).val) = s),
      (u (Fin.last k)).val ∈ Finset.range (min (caps (Fin.last k)) s + 1) := by
    intro u hu
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
    have hleC : (u (Fin.last k)).val ≤ caps (Fin.last k) := h1 (Fin.last k)
    have hleS : (u (Fin.last k)).val ≤ s := by
      rw [← h2, Fin.sum_univ_castSucc]; omega
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro d hd
  have hdLt : d < min (caps (Fin.last k)) s + 1 := Finset.mem_range.mp hd
  have hd6 : d < 6 := by omega
  apply Finset.card_bij (fun u _ => (fun i : Fin k => u i.castSucc))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨⟨h1, h2⟩, hlast⟩ := hu
    rw [Fin.sum_univ_castSucc, hlast] at h2
    exact ⟨fun i => h1 i.castSucc, by omega⟩
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    funext i; refine Fin.lastCases ?_ (fun j => congrFun heq j) i
    exact Fin.ext (hu1.2.trans hu2.2.symm)
  · intro u0 hu0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0
    refine ⟨Fin.snoc (α := fun _ => Fin 6) u0 ⟨d, hd6⟩, ?_, by funext j; simp only [Fin.snoc_castSucc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun i => ?_, ?_⟩, by simp only [Fin.snoc_last]⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; omega
      · simp only [Fin.snoc_castSucc]; exact hu0.1 j
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega

private theorem codeCount_split (k1 k2 : Nat) (caps : Fin (k1 + k2) → Nat) (s : Nat) :
    codeCount (k1 + k2) caps s =
      ∑ a ∈ Finset.range (s + 1),
        codeCount k1 (fun i => caps ⟨i.val, by omega⟩) a *
        codeCount k2 (fun j => caps ⟨k1 + j.val, by omega⟩) (s - a) := by
  unfold codeCount
  let preSum : (Fin (k1 + k2) → Fin 6) → Nat := fun u => ∑ i : Fin k1, (u ⟨i.val, by omega⟩).val
  have hsplit : ∀ u : Fin (k1 + k2) → Fin 6,
      (∑ i : Fin (k1 + k2), (u i).val) = preSum u + ∑ j : Fin k2, (u ⟨k1 + j.val, by omega⟩).val := by
    intro u
    let g : Nat → Nat := fun i => if h : i < k1 + k2 then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin (k1 + k2), (u i).val) = ∑ i ∈ Finset.range (k1 + k2), g i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp [g]
    have hp : preSum u = ∑ i ∈ Finset.range k1, g i := by
      unfold preSum; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp [g, show i.val < k1 + k2 by omega]
    have hs : (∑ j : Fin k2, (u ⟨k1 + j.val, by omega⟩).val) = ∑ j ∈ Finset.range k2, g (k1 + j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => g (k1 + j)) k2]
      exact Finset.sum_congr rfl fun j _ => by simp [g, show k1 + j.val < k1 + k2 by omega]
    rw [hl, hp, hs, Finset.sum_range_add]
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k1 + k2) → Fin 6 =>
      (∀ i, (u i).val ≤ caps i) ∧ (∑ i, (u i).val) = s), preSum u ∈ Finset.range (s + 1) := by
    intro u hu
    have hsu := (Finset.mem_filter.mp hu).2.2
    have hsp := hsplit u
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  have haLe : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Finset.card_product]
  apply Finset.card_bij (fun u _ =>
    ((fun i : Fin k1 => u ⟨i.val, by omega⟩), (fun j : Fin k2 => u ⟨k1 + j.val, by omega⟩)))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    have hsp := hsplit u
    exact ⟨⟨fun i => hu.1.1 ⟨i.val, by omega⟩, hu.2⟩,
           ⟨fun j => hu.1.1 ⟨k1 + j.val, by omega⟩, by omega⟩⟩
  · intro u1 _ u2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext i
    by_cases hi : i.val < k1
    · exact congrFun h1 ⟨i.val, hi⟩
    · have h := congrFun h2 ⟨i.val - k1, by omega⟩
      have hidx : (⟨k1 + (i.val - k1), by omega⟩ : Fin (k1 + k2)) = i := Fin.ext (by dsimp only; omega)
      simpa [hidx] using h
  · intro ⟨u1, u2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let u : Fin (k1 + k2) → Fin 6 := fun i =>
      if h : i.val < k1 then u1 ⟨i.val, h⟩ else u2 ⟨i.val - k1, by omega⟩
    refine ⟨u, ?_, Prod.ext (by funext i; simp [u, i.isLt])
        (by funext j; simp only [u, show ¬ (k1 + j.val < k1) by omega, ↓reduceDIte]; congr 1; exact Fin.ext (by simp))⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpre : preSum u = a := by
      have : preSum u = ∑ i : Fin k1, (u1 i).val :=
        Finset.sum_congr rfl fun i _ => by simp [u, i.isLt]
      rw [this]; exact hp.1.2
    have hsuf : (∑ j : Fin k2, (u ⟨k1 + j.val, by omega⟩).val) = s - a := by
      have : (∑ j : Fin k2, (u ⟨k1 + j.val, by omega⟩).val) = ∑ j : Fin k2, (u2 j).val :=
        Finset.sum_congr rfl fun j _ => by
          simp only [u, show ¬ (k1 + j.val < k1) by omega, ↓reduceDIte]
          congr 2; exact Fin.ext (by simp)
      rw [this]; exact hp.2.2
    have hsp := hsplit u
    refine ⟨⟨fun i => ?_, by omega⟩, hpre⟩
    by_cases hi : i.val < k1
    · simp only [u, hi, ↓reduceDIte]; exact hp.1.1 ⟨i.val, hi⟩
    · simp only [u, hi, ↓reduceDIte]
      have hidx : (⟨k1 + (i.val - k1), by omega⟩ : Fin (k1 + k2)) = i := Fin.ext (by dsimp only; omega)
      simpa [hidx] using hp.2.1 ⟨i.val - k1, by omega⟩

private theorem codeCount_congr_len {k1 k2 : Nat} (hk : k1 = k2)
    (c1 : Fin k1 → Nat) (c2 : Fin k2 → Nat)
    (hc : ∀ i : Fin k1, c1 i = c2 ⟨i.val, hk ▸ i.isLt⟩) (s : Nat) :
    codeCount k1 c1 s = codeCount k2 c2 s := by
  subst hk
  have : c1 = c2 := funext fun i => hc i
  rw [this]

private theorem codeCount_cons (k : Nat) (caps : Fin (k + 1) → Nat) (hcap : caps 0 ≤ 5) (s : Nat) :
    codeCount (k + 1) caps s =
      ∑ d ∈ Finset.range (min (caps 0) s + 1),
        codeCount k (fun i => caps i.succ) (s - d) := by
  have hrev : codeCount (k + 1) caps s = codeCount (k + 1) (fun i => caps (Fin.rev i)) s := by
    unfold codeCount
    apply Finset.card_bij (fun u _ => fun i => u (Fin.rev i))
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      refine ⟨fun i => hu.1 (Fin.rev i), ?_⟩
      rw [← hu.2]; exact Equiv.sum_comp Fin.revPerm (fun i => (u i).val)
    · intro u1 _ u2 _ h; funext i; simpa using congrFun h (Fin.rev i)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨fun i => u (Fin.rev i), ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => by simpa using hu.1 (Fin.rev i), ?_⟩
      rw [← hu.2]; exact Equiv.sum_comp Fin.revPerm (fun i => (u i).val)
  rw [hrev, codeCount_succ k (fun i => caps (Fin.rev i)) (by simpa using hcap) s]
  simp only [Fin.rev_last]
  apply Finset.sum_congr rfl; intro d _
  unfold codeCount
  apply Finset.card_bij (fun u _ => fun i => u (Fin.rev i))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨fun i => ?_, ?_⟩
    · have := hu.1 (Fin.rev i); simpa [Fin.rev_castSucc] using this
    · rw [← hu.2]; exact Equiv.sum_comp Fin.revPerm (fun i => (u i).val)
  · intro u1 _ u2 _ h; funext i; simpa using congrFun h (Fin.rev i)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨fun i => u (Fin.rev i), ?_, by funext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => ?_, ?_⟩
    · have := hu.1 (Fin.rev i); simpa [Fin.rev_castSucc] using this
    · rw [← hu.2]; exact Equiv.sum_comp Fin.revPerm (fun i => (u i).val)

private theorem initDp_getD (s : Nat) (hs : s ≤ 11) :
    initDp.getD s 0 = if s = 0 then 1 else 0 := by
  interval_cases s <;> rfl

private theorem sum_fin6_eq_range (f : Fin 6 → Int) :
    (∑ x : Fin 6, f x) = ∑ x ∈ Finset.range 6, if hx : x < 6 then f ⟨x, hx⟩ else 0 := by
  have h1 : (∑ x : Fin 6, f x) = ∑ x : Fin 6, if hx : x.val < 6 then f ⟨x.val, hx⟩ else 0 :=
    Finset.sum_congr rfl fun x _ => by simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun x => if hx : x < 6 then f ⟨x, hx⟩ else 0) 6]

private theorem bgsCapNat_le_five (j : Nat) : bgsCapNat j ≤ 5 := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | _ + 7 => show 4 ≤ 5; decide

private theorem sufTableAux_spec : ∀ (n : Nat), n ≤ 7 →
    (sufTableAux n).length = 12 ∧
    ∀ s ≤ 11, (sufTableAux n).getD s 0 = codeCount n (fun i : Fin n => bgsCapNat (7 - n + i.val)) s := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨rfl, fun s hs => ?_⟩
    rw [codeCount_zero, sufTableAux, initDp_getD s hs]
  | succ n ih =>
    intro hn
    have ⟨_, hih⟩ := ih (by omega)
    refine ⟨convWin_length _ _, fun s hs => ?_⟩
    unfold sufTableAux
    rw [convWin_getD _ _ s hs]
    have hcap0 : bgsCapNat (7 - (n + 1) + (0 : Fin (n + 1)).val) ≤ 5 := bgsCapNat_le_five _
    rw [codeCount_cons n (fun i : Fin (n + 1) => bgsCapNat (7 - (n + 1) + i.val)) hcap0 s]
    have h0 : bgsCapNat (7 - (n + 1) + (0 : Fin (n + 1)).val) = bgsCapNat (6 - n) := by
      congr 1; simp
    rw [h0]
    apply Finset.sum_congr rfl; intro d hd
    rw [hih (s - d) (by omega)]
    apply codeCount_congr_len rfl
    intro i; congr 1; simp; omega

theorem card_validBgs : validBgs.card = BGS_N := by
  have h1 : validBgs.card = codeCount 7 (fun i : Fin 7 => bgsCapNat (7 - 7 + i.val)) 11 := by
    unfold validBgs codeCount bgsSum BGS_E bgsCap
    apply congrArg Finset.card; ext u; simp
  rw [h1, ← (sufTableAux_spec 7 (le_rfl)).2 11 (le_rfl)]
  rfl

private theorem dotList_eq_sum : ∀ (a b : List Nat) (n : Nat),
    a.length = n → b.length = n →
    dotList a b = ∑ i ∈ Finset.range n, a.getD i 0 * b.getD i 0 := by
  intro a
  induction a with
  | nil =>
    intro b n ha hb
    cases n with
    | zero => simp [dotList]
    | succ _ => simp at ha
  | cons x xs ih =>
    intro b n ha hb
    cases b with
    | nil => simp at ha hb; omega
    | cons y ys =>
      cases n with
      | zero => simp at ha
      | succ n =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp only [dotList, Finset.sum_range_succ', Nat.add_comm (x * y)]
        rw [ih ys n ha hb]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem sufRev_dot_eq (idx : Nat) (hidx : idx ≤ 6) (capsPre : Fin idx → Nat) (dpA : List Nat)
    (hlen : dpA.length = 12) (hdp : ∀ s ≤ 11, dpA.getD s 0 = codeCount idx capsPre s) :
    dotList dpA (sufRev idx) =
      codeCount 7 (fun i : Fin 7 => if h : i.val < idx then capsPre ⟨i.val, h⟩ else bgsCap i) 11 := by
  have hsuf := sufTableAux_spec (7 - idx) (by omega)
  have hlenR : (sufRev idx).length = 12 := by simp [sufRev, sufTable, hsuf.1]
  rw [dotList_eq_sum dpA (sufRev idx) 12 hlen hlenR]
  have hcc : codeCount 7 (fun i : Fin 7 => if h : i.val < idx then capsPre ⟨i.val, h⟩ else bgsCap i) 11 =
      codeCount (idx + (7 - idx)) (fun i : Fin (idx + (7 - idx)) =>
        if h : i.val < idx then capsPre ⟨i.val, h⟩ else bgsCap ⟨i.val, by omega⟩) 11 :=
    codeCount_congr_len (by omega) _ _ (fun i => by
      by_cases h : i.val < idx <;> simp [h]) 11
  rw [hcc, codeCount_split idx (7 - idx) _ 11]
  apply Finset.sum_congr rfl; intro a ha
  have ha11 : a ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [hdp a ha11]
  have hgetRev : (sufRev idx).getD a 0 = (sufTable idx).getD (11 - a) 0 := by
    unfold sufRev
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [sufTable, hsuf.1]; omega)]
    congr 2; rw [sufTable, hsuf.1]
  rw [hgetRev, sufTable, hsuf.2 (11 - a) (by omega)]
  congr 1
  · apply codeCount_congr_len rfl; intro i; simp [i.isLt]
  · apply codeCount_congr_len rfl; intro j
    simp only [show ¬ (idx + j.val < idx) by omega, ↓reduceDIte, bgsCap]
    congr 1; omega

/-! ### 4. Proof that `bgsRecAux` Computes Exact `ieLocalSum` -/

/-- Support size `#{i | g i > 0}` for `g : Fin 7 → Fin 6`. -/
def suppCard (g : BgsDigits) : Nat :=
  (Finset.univ.filter fun i : Fin 7 => 0 < (g i).val).card

/-- `multFn g`: number of valid codewords `e` matching `g` on all nonzero coordinates of `g`. -/
def multFn (g : BgsDigits) : Nat :=
  codeCount 7 (fun i : Fin 7 => if (g i).val = 0 then bgsCap i else 0) (11 - bgsSum g)

/-- `AFn g`: `codeCount` of codewords with `x_i < g_i` on `supp g`. -/
def AFn (g : BgsDigits) : Nat :=
  codeCount 7 (fun i : Fin 7 => if (g i).val = 0 then bgsCap i else (g i).val - 1) 11

/-- `DFn g`: weighted prefix count for off-leaf priors failing `supp g`. -/
def DFn (g : BgsDigits) : Nat :=
  ∑ j : Fin 6, if (g ⟨j.val, by omega⟩).val = 0 then
    2 ^ (5 - j.val) * codeCount 7 (fun i : Fin 7 =>
      if i.val < j.val ∧ (g i).val ≠ 0 then (g i).val - 1 else bgsCap i) 11
  else 0

private def gTerm (m v : Nat) (g : BgsDigits) : Int :=
  if (∀ j : Fin 7, (g j).val ≤ bgsCap j) ∧ bgsSum g ≤ 11 then
    (-1 : Int) ^ suppCard g * (multFn g : Int) * (AFn g : Int) ^ v * (DFn g : Int) ^ (m - v)
  else 0

private theorem sumFlipLoop_spec (rem : Nat) (dpFree dpA : List Nat) (_hdpA : dpA.length = 12)
    (_hdpF : dpFree.length = 12) :
    ∀ (lim w1 w2 w3 : Nat), lim ≤ 5 →
      let ps := fun t => ∑ d ∈ Finset.range (t + 1), dpA.getD (11 - d) 0
      let res := sumFlipLoop rem dpFree (ps 0) (ps 1) (ps 2) (ps 3) (ps 4) lim w1 w2 w3
      res.1 = w1 + ∑ val ∈ Finset.range lim, dpFree.getD (rem - (val + 1)) 0 * ps val ∧
      res.2.1 = w2 + ∑ val ∈ Finset.range lim, dpFree.getD (rem - (val + 1)) 0 * (ps val) ^ 2 ∧
      res.2.2 = w3 + ∑ val ∈ Finset.range lim, dpFree.getD (rem - (val + 1)) 0 * (ps val) ^ 3 := by
  intro lim
  induction lim with
  | zero => intro w1 w2 w3 _; simp [sumFlipLoop]
  | succ lim ih =>
    intro w1 w2 w3 hlim
    have hps : ∀ (k : Nat), k < 5 → (match k with
        | 0 => ∑ d ∈ Finset.range (0 + 1), dpA.getD (11 - d) 0
        | 1 => ∑ d ∈ Finset.range (1 + 1), dpA.getD (11 - d) 0
        | 2 => ∑ d ∈ Finset.range (2 + 1), dpA.getD (11 - d) 0
        | 3 => ∑ d ∈ Finset.range (3 + 1), dpA.getD (11 - d) 0
        | _ => ∑ d ∈ Finset.range (4 + 1), dpA.getD (11 - d) 0) =
        ∑ d ∈ Finset.range (k + 1), dpA.getD (11 - d) 0 := by
      intro k hk; interval_cases k <;> rfl
    dsimp only
    unfold sumFlipLoop
    dsimp only
    rw [hps lim (by omega)]
    rcases ih _ _ _ (by omega) with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, Finset.sum_range_succ (fun val => dpFree.getD (rem - (val + 1)) 0 * ∑ d ∈ Finset.range (val + 1), dpA.getD (11 - d) 0) lim]; ring
    · rw [h2, Finset.sum_range_succ (fun val => dpFree.getD (rem - (val + 1)) 0 * (∑ d ∈ Finset.range (val + 1), dpA.getD (11 - d) 0) ^ 2) lim]; ring
    · rw [h3, Finset.sum_range_succ (fun val => dpFree.getD (rem - (val + 1)) 0 * (∑ d ∈ Finset.range (val + 1), dpA.getD (11 - d) 0) ^ 3) lim]; ring

private theorem bgsLeaf_spec (gPre : Fin 6 → Fin 6)
    (hcapPre : ∀ i : Fin 6, (gPre i).val ≤ bgsCap ⟨i.val, by omega⟩)
    (hsumPre : ∑ i : Fin 6, (gPre i).val ≤ 11)
    (rem : Nat) (hrem : rem = 11 - ∑ i : Fin 6, (gPre i).val)
    (parity : Bool) (hpar : parity = decide ((Finset.univ.filter fun i : Fin 6 => 0 < (gPre i).val).card % 2 = 1))
    (dpFree dpA : List Nat) (hFlen : dpFree.length = 12) (hAlen : dpA.length = 12)
    (hdpF : ∀ s ≤ 11, dpFree.getD s 0 =
      codeCount 6 (fun i : Fin 6 => if (gPre i).val = 0 then bgsCap ⟨i.val, by omega⟩ else 0) s)
    (hdpA : ∀ s ≤ 11, dpA.getD s 0 =
      codeCount 6 (fun i : Fin 6 => if (gPre i).val = 0 then bgsCap ⟨i.val, by omega⟩ else (gPre i).val - 1) s)
    (accD : Nat)
    (haccD : accD = ∑ j : Fin 6, if (gPre j).val = 0 then
      2 ^ (5 - j.val) * codeCount 7 (fun i : Fin 7 =>
        if h : i.val < j.val then
          if (gPre ⟨i.val, by omega⟩).val ≠ 0 then (gPre ⟨i.val, by omega⟩).val - 1 else bgsCap i
        else bgsCap i) 11 else 0)
    (m v : Nat) (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    pairDiff (bgsLeaf rem parity dpFree dpA accD) m v =
      ∑ g6 : Fin 6, gTerm m v (Fin.snoc (α := fun _ => Fin 6) gPre g6) := by
  let kPre := (Finset.univ.filter fun i : Fin 6 => 0 < (gPre i).val).card
  have hsignPre : (if parity then (-1 : Int) else 1) = (-1 : Int) ^ kPre := by
    rw [hpar]
    rcases Nat.even_or_odd' kPre with ⟨t, ht | ht⟩
    · have h0 : kPre % 2 = 0 := by omega
      rw [h0, ht, pow_mul]; norm_num
    · have h1 : kPre % 2 = 1 := by omega
      rw [h1, ht, pow_succ, pow_mul]; norm_num
  -- Identify `DFn (snoc gPre g6) = accD` for every `g6`!
  have hDFn : ∀ g6 : Fin 6, DFn (Fin.snoc (α := fun _ => Fin 6) gPre g6) = accD := by
    intro g6
    rw [haccD]; unfold DFn
    apply Finset.sum_congr rfl; intro j _
    have hgj : (Fin.snoc (α := fun _ => Fin 6) gPre g6 ⟨j.val, by omega⟩) = gPre j := by
      change Fin.snoc (α := fun _ => Fin 6) gPre g6 j.castSucc = gPre j
      rw [Fin.snoc_castSucc]
    rw [hgj]
    split_ifs with h0
    · congr 1; apply codeCount_congr_len rfl; intro i
      by_cases hilt : i.val < j.val
      · have hi6 : i.val < 6 := by omega
        have hgi : Fin.snoc (α := fun _ => Fin 6) gPre g6 i = gPre ⟨i.val, hi6⟩ := by
          change Fin.snoc (α := fun _ => Fin 6) gPre g6 (Fin.castSucc ⟨i.val, hi6⟩) = gPre ⟨i.val, hi6⟩
          rw [Fin.snoc_castSucc]
        simp [hilt, hgi]
      · simp [hilt]
    · rfl
  -- Identify `suppCard (snoc gPre g6) = kPre + (if g6 > 0 then 1 else 0)`
  have hsupp : ∀ g6 : Fin 6, suppCard (Fin.snoc (α := fun _ => Fin 6) gPre g6) =
      kPre + (if 0 < g6.val then 1 else 0) := by
    intro g6
    unfold suppCard
    have hsplit : (Finset.univ.filter fun i : Fin 7 => 0 < (Fin.snoc (α := fun _ => Fin 6) gPre g6 i).val) =
        ((Finset.univ.filter fun i : Fin 6 => 0 < (gPre i).val).image Fin.castSucc) ∪
        (if 0 < g6.val then {Fin.last 6} else ∅) := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · split_ifs with hpos
        · simp only [Fin.snoc_last, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, or_true, iff_true]
          exact hpos
        · simp only [Fin.snoc_last, Finset.mem_union, Finset.mem_image, Finset.notMem_empty,
            or_false, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_ne_last,
            and_false, exists_false, iff_false]
          exact hpos
      · split_ifs
        · simp only [Fin.snoc_castSucc, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_inj, exists_eq_right,
            Fin.castSucc_ne_last, or_false]
        · simp
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Fin.castSucc_injective 6)]
    · split_ifs <;> simp [kPre]
    · rw [Finset.disjoint_left]; intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      split_ifs at hy with hpos
      · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hy)
      · exact (Finset.notMem_empty _ hy).elim
  -- Identify `AFn` and `multFn` for `g6 = 0` vs `g6 > 0`
  have hpsEq : ∀ t ≤ 5,
      (∑ d ∈ Finset.range (t + 1), dpA.getD (11 - d) 0) =
        codeCount 7 (Fin.snoc (α := fun _ => Nat)
          (fun i : Fin 6 => if (gPre i).val = 0 then bgsCap ⟨i.val, by omega⟩ else (gPre i).val - 1) t) 11 := by
    intro t ht
    rw [codeCount_succ 6 _ (by simp only [Fin.snoc_last]; omega) 11]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, show min t 11 = t by omega]
    apply Finset.sum_congr rfl; intro d hd
    rw [hdpA (11 - d) (by omega)]
  have hA0 : AFn (Fin.snoc (α := fun _ => Fin 6) gPre 0) =
      ∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0 := by
    rw [hpsEq 5 (le_rfl)]; unfold AFn
    apply codeCount_congr_len rfl; intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show (⟨(Fin.last 6).val, by omega⟩ : Fin 7) = Fin.last 6 from rfl]
      simp only [Fin.snoc_last, Fin.val_zero, ↓reduceIte, bgsCap, Fin.val_last, bgsCapNat]
    · rw [show (⟨j.castSucc.val, by omega⟩ : Fin 7) = j.castSucc from rfl]
      simp only [Fin.snoc_castSucc]; rfl
  have hAval : ∀ (g6 : Fin 6), 0 < g6.val →
      AFn (Fin.snoc (α := fun _ => Fin 6) gPre g6) =
        ∑ d ∈ Finset.range g6.val, dpA.getD (11 - d) 0 := by
    intro g6 hpos
    have ht : g6.val - 1 ≤ 5 := by omega
    rw [show g6.val = (g6.val - 1) + 1 by omega, hpsEq (g6.val - 1) ht]; unfold AFn
    apply codeCount_congr_len rfl; intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show (⟨(Fin.last 6).val, by omega⟩ : Fin 7) = Fin.last 6 from rfl]
      simp only [Fin.snoc_last, show g6.val ≠ 0 by omega, ↓reduceIte]
    · rw [show (⟨j.castSucc.val, by omega⟩ : Fin 7) = j.castSucc from rfl]
      simp only [Fin.snoc_castSucc]; rfl
  have hM0 : multFn (Fin.snoc (α := fun _ => Fin 6) gPre 0) = sumDown dpFree rem 5 := by
    rw [sumDown_eq_sum]; unfold multFn bgsSum
    have hsum : (∑ j : Fin 7, (Fin.snoc (α := fun _ => Fin 6) gPre 0 j).val) = ∑ j : Fin 6, (gPre j).val := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, add_zero]
    have hlast5 : (if (Fin.snoc (α := fun _ => Fin 6) gPre 0 (Fin.last 6)).val = 0 then bgsCap (Fin.last 6) else 0) = 5 := by
      rw [Fin.snoc_last]; simp [bgsCap, bgsCapNat]
    rw [hsum, ← hrem, codeCount_succ 6 _ (by rw [hlast5]) rem, hlast5]
    apply Finset.sum_congr rfl; intro d hd
    rw [hdpF (rem - d) (by omega)]
    apply codeCount_congr_len rfl; intro i
    simp only [Fin.snoc_castSucc]; rfl
  have hMval : ∀ (g6 : Fin 6), 0 < g6.val → g6.val ≤ rem →
      multFn (Fin.snoc (α := fun _ => Fin 6) gPre g6) = dpFree.getD (rem - g6.val) 0 := by
    intro g6 hpos hle
    unfold multFn bgsSum
    have hsum : (∑ j : Fin 7, (Fin.snoc (α := fun _ => Fin 6) gPre g6 j).val) = (∑ j : Fin 6, (gPre j).val) + g6.val := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hlast0 : (if (Fin.snoc (α := fun _ => Fin 6) gPre g6 (Fin.last 6)).val = 0 then bgsCap (Fin.last 6) else 0) = 0 := by
      rw [Fin.snoc_last]; simp [show g6.val ≠ 0 by omega]
    rw [hsum, show 11 - ((∑ j : Fin 6, (gPre j).val) + g6.val) = rem - g6.val by omega,
        codeCount_succ 6 _ (by rw [hlast0]; decide) (rem - g6.val), hlast0]
    simp only [Nat.zero_min, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    rw [hdpF (rem - g6.val) (by omega)]
    apply codeCount_congr_len rfl; intro i
    simp only [Fin.snoc_castSucc]; rfl
  -- Split RHS `∑ g6 : Fin 6` into `g6 = 0` and `g6 ∈ 1..min 5 rem` (and `g6 > rem` = 0)
  have hrhs : (∑ g6 : Fin 6, gTerm m v (Fin.snoc (α := fun _ => Fin 6) gPre g6)) =
      (-1 : Int) ^ kPre *
        ((multFn (Fin.snoc (α := fun _ => Fin 6) gPre 0) : Int) *
          (AFn (Fin.snoc (α := fun _ => Fin 6) gPre 0) : Int) ^ v * (accD : Int) ^ (m - v) -
        ∑ val ∈ Finset.range (min 5 rem),
          (dpFree.getD (rem - (val + 1)) 0 : Int) *
          ((∑ d ∈ Finset.range (val + 1), dpA.getD (11 - d) 0 : Nat) : Int) ^ v * (accD : Int) ^ (m - v)) := by
    rw [sum_fin6_eq_range (fun g6 => gTerm m v (Fin.snoc (α := fun _ => Fin 6) gPre g6))]
    rw [Finset.sum_range_succ']
    have h0ok : (∀ j : Fin 7, (Fin.snoc (α := fun _ => Fin 6) gPre 0 j).val ≤ bgsCap j) ∧
        bgsSum (Fin.snoc (α := fun _ => Fin 6) gPre 0) ≤ 11 := by
      constructor
      · intro j; refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last, Fin.val_zero]; exact Nat.zero_le _
        · simp only [Fin.snoc_castSucc]; exact hcapPre i
      · unfold bgsSum; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, add_zero]; omega
    have hterm0 : gTerm m v (Fin.snoc (α := fun _ => Fin 6) gPre 0) =
        (-1 : Int) ^ kPre *
          ((multFn (Fin.snoc (α := fun _ => Fin 6) gPre 0) : Int) *
            (AFn (Fin.snoc (α := fun _ => Fin 6) gPre 0) : Int) ^ v * (accD : Int) ^ (m - v)) := by
      unfold gTerm; rw [if_pos h0ok, hsupp 0, hDFn 0]; simp [mul_assoc]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, hterm0]
    have hsplit5 : (5 : Nat) = min 5 rem + (5 - min 5 rem) := by omega
    conv_lhs => arg 1; rw [hsplit5, Finset.sum_range_add]
    have htail0 : (∑ x ∈ Finset.range (5 - min 5 rem),
        if hx : min 5 rem + x + 1 < 6 then
          gTerm m v (Fin.snoc (α := fun _ => Fin 6) gPre ⟨min 5 rem + x + 1, hx⟩)
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hxLt : x < 5 - min 5 rem := Finset.mem_range.mp hx
      split_ifs with h6
      · unfold gTerm; apply if_neg; rintro ⟨_, hle⟩
        unfold bgsSum at hle; rw [Fin.sum_univ_castSucc] at hle
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hle; omega
      · rfl
    rw [htail0, add_zero, add_comm, mul_sub]
    congr 1
    rw [← neg_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro val hval
    have hvalLt : val < min 5 rem := Finset.mem_range.mp hval
    have h6 : val + 1 < 6 := by omega
    rw [dif_pos h6]
    let g6 : Fin 6 := ⟨val + 1, h6⟩
    have hok : (∀ j : Fin 7, (Fin.snoc (α := fun _ => Fin 6) gPre g6 j).val ≤ bgsCap j) ∧
        bgsSum (Fin.snoc (α := fun _ => Fin 6) gPre g6) ≤ 11 := by
      constructor
      · intro j; refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last, bgsCap, Fin.val_last, bgsCapNat, g6]; omega
        · simp only [Fin.snoc_castSucc]; exact hcapPre i
      · unfold bgsSum; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, g6]; omega
    unfold gTerm
    rw [if_pos hok, hsupp g6, hDFn g6, hMval g6 (by simp [g6]) (by simp [g6]; omega), hAval g6 (by simp [g6])]
    simp only [g6, Nat.zero_lt_succ, ↓reduceIte, pow_succ]
    ring
  rw [hrhs]
  -- Evaluate LHS `pairDiff (bgsLeaf ...)`
  unfold bgsLeaf
  have hps0 : dpA.getD 11 0 = ∑ d ∈ Finset.range 1, dpA.getD (11 - d) 0 := by simp
  have hps1 : dpA.getD 11 0 + dpA.getD 10 0 = ∑ d ∈ Finset.range 2, dpA.getD (11 - d) 0 := by
    simp [Finset.sum_range_succ]
  have hps2 : dpA.getD 11 0 + dpA.getD 10 0 + dpA.getD 9 0 = ∑ d ∈ Finset.range 3, dpA.getD (11 - d) 0 := by
    simp [Finset.sum_range_succ]
  have hps3 : dpA.getD 11 0 + dpA.getD 10 0 + dpA.getD 9 0 + dpA.getD 8 0 = ∑ d ∈ Finset.range 4, dpA.getD (11 - d) 0 := by
    simp [Finset.sum_range_succ]
  have hps4 : dpA.getD 11 0 + dpA.getD 10 0 + dpA.getD 9 0 + dpA.getD 8 0 + dpA.getD 7 0 =
      ∑ d ∈ Finset.range 5, dpA.getD (11 - d) 0 := by
    simp [Finset.sum_range_succ]
  have hps5 : dpA.getD 11 0 + dpA.getD 10 0 + dpA.getD 9 0 + dpA.getD 8 0 + dpA.getD 7 0 + dpA.getD 6 0 =
      ∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0 := by
    simp [Finset.sum_range_succ]
  dsimp only
  rw [hps5, hps4, hps3, hps2, hps1, hps0]
  have hfl := sumFlipLoop_spec rem dpFree dpA hAlen hFlen (min 5 rem) 0 0 0 (Nat.min_le_left 5 rem)
  rcases hfl with ⟨hfl1, hfl2, hfl3⟩
  simp only [Nat.zero_add] at hfl1 hfl2 hfl3
  set res := sumFlipLoop rem dpFree _ _ _ _ _ (min 5 rem) 0 0 0
  have hpd : pairDiff (if parity then (mkLeafAcc res.1 res.2.1 res.2.2 accD, mkLeafAcc (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) accD)
      else (mkLeafAcc (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) accD, mkLeafAcc res.1 res.2.1 res.2.2 accD)) m v =
      (if parity then (-1 : Int) else 1) *
        (((mkLeafAcc (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0))
            (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0))
            (sumDown dpFree rem 5 * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0) * (∑ d ∈ Finset.range 6, dpA.getD (11 - d) 0)) accD).get m v : Int) -
         ((mkLeafAcc res.1 res.2.1 res.2.2 accD).get m v : Int)) := by
    cases parity <;> simp [pairDiff]
  rw [hpd, hsignPre, mkLeafAcc_get _ _ _ _ m v hm hm6 hv hv3 hvm, mkLeafAcc_get _ _ _ _ m v hm hm6 hv hv3 hvm, hM0, hA0]
  congr 1
  interval_cases v
  · simp only [↓reduceIte, pow_one, hfl1, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Finset.sum_mul]
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, hfl2, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Finset.sum_mul]
    congr 1; ring
  · simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, hfl3, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Finset.sum_mul]
    congr 1; ring

private theorem bgsBranch_spec (recFn : Nat → Bool → List Nat → List Nat → Nat → Acc15 × Acc15)
    (rem : Nat) (parity : Bool) (dpFree dpA : List Nat) (accD : Nat) (m v : Nat) :
    ∀ (n lo : Nat) (acc : Acc15 × Acc15),
      pairDiff (bgsBranch recFn rem parity dpFree dpA accD lo n acc) m v =
        pairDiff acc m v +
          ∑ i ∈ Finset.range n,
            pairDiff (recFn (rem - (lo + i)) (!parity) dpFree (convWin (lo + i - 1) dpA) accD) m v := by
  intro n
  induction n with
  | zero => intro lo acc; simp [bgsBranch]
  | succ n ih =>
    intro lo acc
    simp only [bgsBranch, ih (lo + 1), pairDiff_add, Finset.sum_range_succ', Nat.add_zero]
    have hsh : (∑ i ∈ Finset.range n, pairDiff (recFn (rem - (lo + 1 + i)) (!parity) dpFree (convWin (lo + 1 + i - 1) dpA) accD) m v) =
        ∑ i ∈ Finset.range n, pairDiff (recFn (rem - (lo + (i + 1))) (!parity) dpFree (convWin (lo + (i + 1) - 1) dpA) accD) m v :=
      Finset.sum_congr rfl fun i _ => by rw [show lo + 1 + i = lo + (i + 1) by omega]
    rw [hsh]; ring

private theorem bgsRecAux_spec (m v : Nat) (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    ∀ (remCoords idx : Nat) (hrc : idx + remCoords = 6)
      (gPre : Fin idx → Fin 6)
      (_ : ∀ i : Fin idx, (gPre i).val ≤ bgsCap ⟨i.val, by omega⟩)
      (_ : ∑ i : Fin idx, (gPre i).val ≤ 11)
      (rem : Nat) (_ : rem = 11 - ∑ i : Fin idx, (gPre i).val)
      (parity : Bool) (_ : parity = decide ((Finset.univ.filter fun i : Fin idx => 0 < (gPre i).val).card % 2 = 1))
      (dpFree dpA : List Nat) (_ : dpFree.length = 12) (_ : dpA.length = 12)
      (_ : ∀ s ≤ 11, dpFree.getD s 0 =
        codeCount idx (fun i => if (gPre i).val = 0 then bgsCap ⟨i.val, by omega⟩ else 0) s)
      (_ : ∀ s ≤ 11, dpA.getD s 0 =
        codeCount idx (fun i => if (gPre i).val = 0 then bgsCap ⟨i.val, by omega⟩ else (gPre i).val - 1) s)
      (accD : Nat)
      (_ : accD = ∑ j : Fin idx, if (gPre j).val = 0 then
        2 ^ (5 - j.val) * codeCount 7 (fun i : Fin 7 =>
          if h : i.val < j.val then
            if (gPre ⟨i.val, by omega⟩).val ≠ 0 then (gPre ⟨i.val, by omega⟩).val - 1 else bgsCap i
          else bgsCap i) 11 else 0),
      pairDiff (bgsRecAux remCoords rem parity dpFree dpA accD) m v =
        ∑ gExt : Fin (remCoords + 1) → Fin 6,
          gTerm m v (fun i : Fin 7 =>
            if h : i.val < idx then gPre ⟨i.val, h⟩ else gExt ⟨i.val - idx, by omega⟩) := by
  intro remCoords
  induction remCoords with
  | zero =>
    intro idx hrc gPre hcapPre hsumPre rem hrem parity hpar dpFree dpA hFlen hAlen hdpF hdpA accD haccD
    have hidx6 : idx = 6 := by omega
    subst hidx6
    simp only [bgsRecAux]
    rw [bgsLeaf_spec gPre hcapPre hsumPre rem hrem parity hpar dpFree dpA hFlen hAlen hdpF hdpA accD haccD m v hm hm6 hv hv3 hvm]
    let e1 : (Fin 1 → Fin 6) ≃ Fin 6 := {
      toFun := fun f => f 0
      invFun := fun x _ => x
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl
    }
    symm
    refine Fintype.sum_equiv e1 _ _ fun gExt => ?_
    apply congrArg (gTerm m v); funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, e1, Equiv.coe_fn_mk, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      exact congrArg gExt (Fin.ext rfl)
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc, j.isLt, ↓reduceDIte]
  | succ k ih =>
    intro idx hrc gPre hcapPre hsumPre rem hrem parity hpar dpFree dpA hFlen hAlen hdpF hdpA accD haccD
    have hidxEq : 5 - k = idx := by omega
    simp only [bgsRecAux, hidxEq, bgsStep, bgsBranch_spec]
    have hsplitExt : ∀ (F : (Fin (k + 2) → Fin 6) → Int),
        (∑ gExt : Fin (k + 2) → Fin 6, F gExt) =
          ∑ x : Fin 6, ∑ gTail : Fin (k + 1) → Fin 6, F (Fin.cons (α := fun _ => Fin 6) x gTail) := by
      intro F
      rw [← Fintype.sum_prod_type']
      let eSplit : (Fin (k + 2) → Fin 6) ≃ Fin 6 × (Fin (k + 1) → Fin 6) := {
        toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons (α := fun _ => Fin 6) p.1 p.2
        left_inv := fun f => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => Prod.ext (by simp) (by funext j; simp)
      }
      exact Fintype.sum_equiv eSplit _ _ fun f => by
        dsimp only [eSplit, Equiv.coe_fn_mk]
        apply congrArg F; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hsplitExt]
    have hbranch : ∀ (x : Fin 6), x.val ≤ bgsCapNat idx → x.val ≤ rem →
        let rem' := rem - x.val
        let par' := if x.val = 0 then parity else !parity
        let dpF' := if x.val = 0 then convWin (bgsCapNat idx) dpFree else dpFree
        let dpA' := if x.val = 0 then convWin (bgsCapNat idx) dpA else convWin (x.val - 1) dpA
        let accD' := if x.val = 0 then accD + dotList dpA (sufRevFast idx) * 2 ^ (5 - idx) else accD
        pairDiff (bgsRecAux k rem' par' dpF' dpA' accD') m v =
          ∑ gTail : Fin (k + 1) → Fin 6,
            gTerm m v (fun i : Fin 7 =>
              if h : i.val < idx then gPre ⟨i.val, h⟩
              else (Fin.cons (α := fun _ => Fin 6) x gTail) ⟨i.val - idx, by omega⟩) := by
      intro x hxCap hxRem
      let gPre' : Fin (idx + 1) → Fin 6 := Fin.snoc (α := fun _ => Fin 6) gPre x
      have hcap' : ∀ i : Fin (idx + 1), (gPre' i).val ≤ bgsCap ⟨i.val, by omega⟩ := by
        intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [gPre', Fin.snoc_last, bgsCap, Fin.val_last]; exact hxCap
        · simp only [gPre', Fin.snoc_castSucc, Fin.val_castSucc]; exact hcapPre j
      have hsum' : (∑ i : Fin (idx + 1), (gPre' i).val) = (∑ i : Fin idx, (gPre i).val) + x.val := by
        rw [Fin.sum_univ_castSucc]; simp only [gPre', Fin.snoc_castSucc, Fin.snoc_last]
      have hcard' : (Finset.univ.filter fun i : Fin (idx + 1) => 0 < (gPre' i).val).card =
          (Finset.univ.filter fun i : Fin idx => 0 < (gPre i).val).card + (if x.val = 0 then 0 else 1) := by
        have hsp : (Finset.univ.filter fun i : Fin (idx + 1) => 0 < (gPre' i).val) =
            ((Finset.univ.filter fun i : Fin idx => 0 < (gPre i).val).image Fin.castSucc) ∪
            (if x.val = 0 then ∅ else {Fin.last idx}) := by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i
          · split_ifs with hx0
            · simp only [gPre', Fin.snoc_last, Finset.mem_union, Finset.mem_image,
                Finset.notMem_empty, or_false, Finset.mem_filter, Finset.mem_univ,
                true_and, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
              omega
            · simp only [gPre', Fin.snoc_last, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
                Finset.mem_filter, Finset.mem_univ, true_and, or_true, iff_true]
              omega
          · split_ifs
            · simp [gPre']
            · simp only [gPre', Fin.snoc_castSucc, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
                Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_inj, exists_eq_right,
                Fin.castSucc_ne_last, or_false]
        rw [hsp, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Fin.castSucc_injective idx)]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro a ha hb
          rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
          split_ifs at hb with hx0
          · exact (Finset.notMem_empty _ hb).elim
          · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hb)
      have hpar' : (if x.val = 0 then parity else !parity) =
          decide ((Finset.univ.filter fun i : Fin (idx + 1) => 0 < (gPre' i).val).card % 2 = 1) := by
        rw [hcard', hpar]
        by_cases hx0 : x.val = 0
        · simp [hx0]
        · simp only [hx0, ↓reduceIte]
          cases hmod : (Finset.univ.filter fun i : Fin idx => 0 < (gPre i).val).card % 2 with
          | zero =>
            have h1 : ((Finset.univ.filter fun i : Fin idx => 0 < (gPre i).val).card + 1) % 2 = 1 := by omega
            rw [h1]; rfl
          | succ r =>
            have hr0 : r = 0 := by omega
            subst hr0
            have h0 : ((Finset.univ.filter fun i : Fin idx => 0 < (gPre i).val).card + 1) % 2 = 0 := by omega
            rw [h0]; rfl
      have hdpF' : ∀ s ≤ 11, (if x.val = 0 then convWin (bgsCapNat idx) dpFree else dpFree).getD s 0 =
          codeCount (idx + 1) (fun i => if (gPre' i).val = 0 then bgsCap ⟨i.val, by omega⟩ else 0) s := by
        intro s hs
        have hcapLast : (if (gPre' (Fin.last idx)).val = 0 then
            bgsCap ⟨(Fin.last idx).val, by omega⟩ else 0) ≤ 5 := by
          split_ifs
          · exact bgsCapNat_le_five _
          · exact Nat.zero_le 5
        rw [codeCount_succ idx _ hcapLast s]
        simp only [gPre', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
        by_cases hx0 : x.val = 0
        · simp only [hx0, ↓reduceIte, convWin_getD _ _ s hs, bgsCap]
          apply Finset.sum_congr rfl; intro d hd; exact hdpF (s - d) (by omega)
        · simp only [hx0, ↓reduceIte, Nat.zero_min, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
          exact hdpF s hs
      have hdpA' : ∀ s ≤ 11, (if x.val = 0 then convWin (bgsCapNat idx) dpA else convWin (x.val - 1) dpA).getD s 0 =
          codeCount (idx + 1) (fun i => if (gPre' i).val = 0 then bgsCap ⟨i.val, by omega⟩ else (gPre' i).val - 1) s := by
        intro s hs
        have hcapLast : (if (gPre' (Fin.last idx)).val = 0 then
            bgsCap ⟨(Fin.last idx).val, by omega⟩ else (gPre' (Fin.last idx)).val - 1) ≤ 5 := by
          split_ifs
          · exact bgsCapNat_le_five _
          · omega
        rw [codeCount_succ idx _ hcapLast s]
        simp only [gPre', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
        by_cases hx0 : x.val = 0
        · simp only [hx0, ↓reduceIte, convWin_getD _ _ s hs, bgsCap]
          apply Finset.sum_congr rfl; intro d hd; exact hdpA (s - d) (by omega)
        · simp only [hx0, ↓reduceIte, convWin_getD _ _ s hs]
          apply Finset.sum_congr rfl; intro d hd; exact hdpA (s - d) (by omega)
      have haccD' : (if x.val = 0 then accD + dotList dpA (sufRevFast idx) * 2 ^ (5 - idx) else accD) =
          ∑ j : Fin (idx + 1), if (gPre' j).val = 0 then
            2 ^ (5 - j.val) * codeCount 7 (fun i : Fin 7 =>
              if h : i.val < j.val then
                if (gPre' ⟨i.val, by omega⟩).val ≠ 0 then (gPre' ⟨i.val, by omega⟩).val - 1 else bgsCap i
              else bgsCap i) 11 else 0 := by
        rw [Fin.sum_univ_castSucc]
        have hprefEq : (∑ j : Fin idx, if (gPre' j.castSucc).val = 0 then
            2 ^ (5 - j.castSucc.val) * codeCount 7 (fun i : Fin 7 =>
              if h : i.val < j.castSucc.val then
                if (gPre' ⟨i.val, by omega⟩).val ≠ 0 then (gPre' ⟨i.val, by omega⟩).val - 1 else bgsCap i
              else bgsCap i) 11 else 0) = accD := by
          rw [haccD]
          apply Finset.sum_congr rfl; intro j _
          simp only [gPre', Fin.snoc_castSucc, Fin.val_castSucc]
          split_ifs with h0
          · congr 1; apply codeCount_congr_len rfl; intro i
            by_cases hilt : i.val < j.val
            · have hiIdx : i.val < idx := by omega
              have hgi : Fin.snoc (α := fun _ => Fin 6) gPre x ⟨i.val, by omega⟩ = gPre ⟨i.val, hiIdx⟩ := by
                change Fin.snoc (α := fun _ => Fin 6) gPre x (Fin.castSucc ⟨i.val, hiIdx⟩) = gPre ⟨i.val, hiIdx⟩
                rw [Fin.snoc_castSucc]
              simp [hilt, hgi]
            · simp [hilt]
          · rfl
        rw [hprefEq]
        simp only [gPre', Fin.snoc_last, Fin.val_last]
        by_cases hx0 : x.val = 0
        · simp only [hx0, ↓reduceIte]
          rw [sufRevFast_eq idx (by omega), sufRev_dot_eq idx (by omega) _ dpA hAlen hdpA, Nat.mul_comm]
          congr 2; apply codeCount_congr_len rfl; intro i
          by_cases hiIdx : i.val < idx
          · have hgi : Fin.snoc (α := fun _ => Fin 6) gPre x ⟨i.val, by omega⟩ = gPre ⟨i.val, hiIdx⟩ := by
              change Fin.snoc (α := fun _ => Fin 6) gPre x (Fin.castSucc ⟨i.val, hiIdx⟩) = gPre ⟨i.val, hiIdx⟩
              rw [Fin.snoc_castSucc]
            simp only [hiIdx, ↓reduceDIte, hgi]
            by_cases hg0 : (gPre ⟨i.val, hiIdx⟩).val = 0 <;> simp [hg0]
          · simp [hiIdx]
        · simp [hx0]
      have hFl' : (if x.val = 0 then convWin (bgsCapNat idx) dpFree else dpFree).length = 12 := by
        split_ifs <;> [exact convWin_length _ _; exact hFlen]
      have hAl' : (if x.val = 0 then convWin (bgsCapNat idx) dpA else convWin (x.val - 1) dpA).length = 12 := by
        split_ifs <;> exact convWin_length _ _
      dsimp only
      rw [ih (idx + 1) (by omega) gPre' hcap' (by omega) (rem - x.val) (by omega) _ hpar' _ _ hFl' hAl' hdpF' hdpA' _ haccD']
      apply Finset.sum_congr rfl; intro gTail _
      apply congrArg (gTerm m v); funext i
      by_cases h1 : i.val < idx
      · have h2 : i.val < idx + 1 := by omega
        simp only [h1, h2, ↓reduceDIte, gPre']
        change Fin.snoc (α := fun _ => Fin 6) gPre x (Fin.castSucc ⟨i.val, h1⟩) = gPre ⟨i.val, h1⟩
        rw [Fin.snoc_castSucc]
      · by_cases h2 : i.val = idx
        · have hlt : i.val < idx + 1 := by omega
          simp only [h1, hlt, ↓reduceDIte, gPre']
          have hlast : (⟨i.val, by omega⟩ : Fin (idx + 1)) = Fin.last idx := Fin.ext h2
          have hzero : (⟨i.val - idx, by omega⟩ : Fin (k + 2)) = 0 := Fin.ext (by simp; omega)
          rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
        · have hlt : ¬ (i.val < idx + 1) := by omega
          simp only [h1, hlt, ↓reduceDIte]
          have hsucc : (⟨i.val - idx, by omega⟩ : Fin (k + 2)) = Fin.succ ⟨i.val - (idx + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hsucc, Fin.cons_succ]
    -- Now match LHS `acc0 + ∑_{1..min c rem}` against RHS `∑ x : Fin 6`
    rw [sum_fin6_eq_range (fun x : Fin 6 =>
      ∑ gTail : Fin (k + 1) → Fin 6, gTerm m v (fun i : Fin 7 =>
        if h : i.val < idx then gPre ⟨i.val, h⟩
        else (Fin.cons (α := fun _ => Fin 6) x gTail) ⟨i.val - idx, by omega⟩))]
    rw [Finset.sum_range_succ']
    have hlim5 : min (bgsCapNat idx) rem ≤ 5 :=
      le_trans (Nat.min_le_left _ _) (bgsCapNat_le_five idx)
    have h5sp : (5 : Nat) = min (bgsCapNat idx) rem + (5 - min (bgsCapNat idx) rem) := by omega
    conv_rhs => arg 1; rw [h5sp, Finset.sum_range_add]
    have htail0 : (∑ j ∈ Finset.range (5 - min (bgsCapNat idx) rem),
        if hx : min (bgsCapNat idx) rem + j + 1 < 6 then
          ∑ gTail : Fin (k + 1) → Fin 6, gTerm m v (fun i : Fin 7 =>
            if h : i.val < idx then gPre ⟨i.val, h⟩
            else (Fin.cons (α := fun _ => Fin 6) ⟨min (bgsCapNat idx) rem + j + 1, hx⟩ gTail) ⟨i.val - idx, by omega⟩)
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hjLt : j < 5 - min (bgsCapNat idx) rem := Finset.mem_range.mp hj
      split_ifs with h6
      · apply Finset.sum_eq_zero; intro gTail _
        let g : BgsDigits := fun i : Fin 7 =>
          if h : i.val < idx then gPre ⟨i.val, h⟩
          else (Fin.cons (α := fun _ => Fin 6) ⟨min (bgsCapNat idx) rem + j + 1, h6⟩ gTail) ⟨i.val - idx, by omega⟩
        unfold gTerm; apply if_neg; rintro ⟨hcapG, hsumG⟩
        have hgIdx : (g ⟨idx, by omega⟩).val = min (bgsCapNat idx) rem + j + 1 := by
          simp only [g, lt_self_iff_false, ↓reduceDIte]
          have h0 : (⟨idx - idx, by omega⟩ : Fin (k + 2)) = 0 := Fin.ext (by simp)
          rw [h0, Fin.cons_zero]
        by_cases hcapLt : bgsCapNat idx ≤ rem
        · have := hcapG ⟨idx, by omega⟩
          change (g ⟨idx, by omega⟩).val ≤ bgsCapNat idx at this; omega
        · have hle : (∑ i : Fin idx, (gPre i).val) + (g ⟨idx, by omega⟩).val ≤ bgsSum g := by
            unfold bgsSum
            let S : Finset (Fin 7) := Finset.univ.filter fun i => i.val ≤ idx
            have h1 : ∑ i ∈ S, (g i).val ≤ ∑ i : Fin 7, (g i).val :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            have hSk : S = insert ⟨idx, by omega⟩ (Finset.univ.image fun i : Fin idx => ⟨i.val, by omega⟩) := by
              ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_image, Fin.ext_iff]
              constructor
              · intro hi; by_cases he : i.val = idx
                · exact Or.inl he
                · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
              · rintro (he | ⟨a, ha⟩)
                · omega
                · have := a.isLt; omega
            rw [hSk, Finset.sum_insert (by simp only [Finset.mem_image, Fin.ext_iff]; rintro ⟨a, ha⟩; have := a.isLt; omega),
                Finset.sum_image (fun _ _ _ _ h => Fin.ext (by injection h))] at h1
            have hpreG : (∑ i : Fin idx, (g ⟨i.val, by omega⟩).val) = ∑ i : Fin idx, (gPre i).val :=
              Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
            rw [hpreG] at h1; omega
          change bgsSum g ≤ 11 at hsumG; omega
      · rfl
    rw [htail0, add_zero, add_comm]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    have h0 := hbranch ⟨0, by decide⟩ (Nat.zero_le _) (Nat.zero_le _)
    simp only [Nat.sub_zero, ↓reduceIte] at h0
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl; intro i hi
    have hiLt : i < min (bgsCapNat idx) rem := Finset.mem_range.mp hi
    have h6 : i + 1 < 6 := by omega
    rw [dif_pos h6, show 1 + i = i + 1 by omega]
    have hi' := hbranch ⟨i + 1, h6⟩ (by change i + 1 ≤ bgsCapNat idx; omega) (by change i + 1 ≤ rem; omega)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hi'
    exact hi'

/-- Bridge between `multFn g` and the fiber `{e ∈ validBgs | ∀ i, g i > 0 → e i = g i}`. -/
private theorem multFn_eq_card_fiber (g : BgsDigits)
    (hcap : ∀ j : Fin 7, (g j).val ≤ bgsCap j) (hsum : bgsSum g ≤ 11) :
    multFn g = (validBgs.filter fun e : BgsDigits => ∀ i : Fin 7, 0 < (g i).val → e i = g i).card := by
  unfold multFn codeCount
  apply Finset.card_bij (fun u _ => fun i : Fin 7 => if (g i).val = 0 then u i else g i)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_validBgs] at hu ⊢
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hpos => by simp [Nat.ne_of_gt hpos]⟩
    · split_ifs with h0
      · have := hu.1 i; simp only [h0, ↓reduceIte] at this; exact this
      · exact hcap i
    · unfold bgsSum BGS_E
      have hterm : ∀ i : Fin 7, (if (g i).val = 0 then u i else g i).val = (u i).val + (g i).val := by
        intro i; split_ifs with h0
        · simp [h0]
        · have := hu.1 i; simp only [h0, ↓reduceIte] at this
          have hu0 : (u i).val = 0 := by omega
          simp [hu0]
      simp_rw [hterm, Finset.sum_add_distrib, hu.2]
      unfold bgsSum at hsum ⊢; omega
  · intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    funext i
    by_cases h0 : (g i).val = 0
    · have := congrFun heq i; simp only [h0, ↓reduceIte] at this; exact this
    · have h1 := hu1.1 i; have h2 := hu2.1 i
      simp only [h0, ↓reduceIte] at h1 h2
      exact Fin.ext (by omega)
  · intro e he
    simp only [Finset.mem_filter, mem_validBgs] at he
    refine ⟨fun i => if (g i).val = 0 then e i else 0, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => ?_, ?_⟩
      · split_ifs with h0
        · exact he.1.1 i
        · exact le_rfl
      · have hsplit : ∀ i : Fin 7, (e i).val =
            (if (g i).val = 0 then e i else (0 : Fin 6)).val + (g i).val := by
          intro i; by_cases h0 : (g i).val = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte, Fin.val_zero, zero_add]
            exact congrArg Fin.val (he.2 i (Nat.pos_of_ne_zero h0))
        have htot : bgsSum e = (∑ i : Fin 7, (if (g i).val = 0 then e i else (0 : Fin 6)).val) + bgsSum g := by
          unfold bgsSum; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => hsplit i
        have := he.1.2; unfold BGS_E at this; omega
    · funext i; by_cases h0 : (g i).val = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; exact (he.2 i (Nat.pos_of_ne_zero h0)).symm

private theorem ieLocalSum_eq_sum_g (m v : Nat) (hv : 1 ≤ v) :
    ieLocalSum m v = ∑ g : BgsDigits, gTerm m v g := by
  unfold ieLocalSum
  have hinner : ∀ e ∈ validBgs,
      (∑ S : Finset (Fin 7),
        (-1 : Int) ^ S.card * (A_count e S : Int) ^ v * (D_count e S : Int) ^ (m - v)) =
      ∑ g : BgsDigits,
        if ∀ i : Fin 7, 0 < (g i).val → e i = g i then
          (-1 : Int) ^ suppCard g * (AFn g : Int) ^ v * (DFn g : Int) ^ (m - v)
        else 0 := by
    intro e heV
    obtain ⟨heCap, _⟩ := mem_validBgs.mp heV
    rw [← Finset.sum_filter]
    have hdrop : (∑ S : Finset (Fin 7),
        (-1 : Int) ^ S.card * (A_count e S : Int) ^ v * (D_count e S : Int) ^ (m - v)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 7) => ∀ i ∈ S, 0 < (e i).val),
          (-1 : Int) ^ S.card * (A_count e S : Int) ^ v * (D_count e S : Int) ^ (m - v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
      have hex : ∃ i ∈ S, (e i).val = 0 := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => Nat.pos_of_ne_zero (hall i hi)⟩)
      obtain ⟨i, hiS, hi0⟩ := hex
      have hA0 : A_count e S = 0 := by
        unfold A_count; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hlt; have := hlt i hiS; omega
      rw [hA0, Nat.cast_zero, zero_pow (by omega), mul_zero, zero_mul]
    rw [hdrop]
    refine Finset.sum_bij (fun S _ => fun i : Fin 7 => if i ∈ S then e i else 0) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro i hpos
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte]
      · simp only [hiS, ↓reduceIte, Fin.val_zero] at hpos; omega
    · intro S1 hS1 S2 hS2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
      ext i
      have hi := congrFun heq i
      by_cases h1 : i ∈ S1 <;> by_cases h2 : i ∈ S2
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · simp only [h1, h2, ↓reduceIte] at hi
        have := hS1 i h1; rw [hi] at this; simp at this
      · simp only [h1, h2, ↓reduceIte] at hi
        have := hS2 i h2; rw [← hi] at this; simp at this
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨Finset.univ.filter (fun i : Fin 7 => 0 < (g i).val), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hpos; rw [hg i hpos]; exact hpos
      · funext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hpos
        · exact hg i hpos
        · exact Fin.ext (by omega)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let g : BgsDigits := fun i : Fin 7 => if i ∈ S then e i else 0
      have hS_eq : S = Finset.univ.filter (fun i : Fin 7 => 0 < (g i).val) := by
        ext i; simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte, true_iff]; exact hS i hiS
        · simp [hiS]
      have hagree : ∀ i : Fin 7, 0 < (g i).val → e i = g i := by
        intro i hpos
        have hiS : i ∈ S := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        simp only [g, hiS, ↓reduceIte]
      have hgCap : ∀ i : Fin 7, (g i).val ≤ bgsCap i := by
        intro i; dsimp only [g]; split_ifs
        · exact heCap i
        · exact Nat.zero_le _
      have hA : A_count e S = AFn g := by
        unfold A_count AFn codeCount validBgs BGS_E bgsSum
        apply congrArg Finset.card; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hxCap, hxSum⟩, hlt⟩
          refine ⟨fun i => ?_, hxSum⟩
          by_cases hg0 : (g i).val = 0
          · simp only [hg0, ↓reduceIte]; exact hxCap i
          · simp only [hg0, ↓reduceIte]
            have hiS : i ∈ S := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hg0⟩
            have h1 := hlt i hiS; rw [hagree i (Nat.pos_of_ne_zero hg0)] at h1; omega
        · rintro ⟨hxCap, hxSum⟩
          refine ⟨⟨fun i => ?_, hxSum⟩, fun i hiS => ?_⟩
          · have h1 := hxCap i; by_cases hg0 : (g i).val = 0
            · simpa [hg0] using h1
            · simp only [hg0, ↓reduceIte] at h1; have := hgCap i; omega
          · rw [hS_eq] at hiS; have hpos := (Finset.mem_filter.mp hiS).2
            have h1 := hxCap i; simp only [Nat.ne_of_gt hpos, ↓reduceIte] at h1
            rw [hagree i hpos]; omega
      have hD : D_count e S = DFn g := by
        unfold D_count DFn
        apply Finset.sum_congr rfl; intro j _
        have hjMem : (⟨j.val, by omega⟩ : Fin 7) ∈ S ↔ 0 < (g ⟨j.val, by omega⟩).val := by
          rw [hS_eq]; simp
        by_cases hg0 : (g ⟨j.val, by omega⟩).val = 0
        · have hjN : (⟨j.val, by omega⟩ : Fin 7) ∉ S := by rw [hjMem]; omega
          simp only [hg0, hjN, ↓reduceIte]
          congr 1; unfold A_count codeCount validBgs BGS_E bgsSum
          apply congrArg Finset.card; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hxCap, hxSum⟩, hlt⟩
            refine ⟨fun i => ?_, hxSum⟩
            by_cases hcond : i.val < j.val ∧ (g i).val ≠ 0
            · rw [if_pos hcond]
              have hiS : i ∈ S := by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hcond.2⟩
              have h1 := hlt i ⟨hiS, hcond.1⟩
              rw [hagree i (Nat.pos_of_ne_zero hcond.2)] at h1; omega
            · rw [if_neg hcond]; exact hxCap i
          · rintro ⟨hxCap, hxSum⟩
            refine ⟨⟨fun i => ?_, hxSum⟩, fun i hi => ?_⟩
            · have h1 := hxCap i
              by_cases hcond : i.val < j.val ∧ (g i).val ≠ 0
              · rw [if_pos hcond] at h1; have := hgCap i; omega
              · rw [if_neg hcond] at h1; exact h1
            · obtain ⟨hiS, hilt⟩ := hi
              rw [hS_eq] at hiS; have hpos := (Finset.mem_filter.mp hiS).2
              have h1 := hxCap i
              rw [if_pos ⟨hilt, Nat.ne_of_gt hpos⟩] at h1
              rw [hagree i hpos]; omega
        · have hjY : (⟨j.val, by omega⟩ : Fin 7) ∈ S := hjMem.mpr (Nat.pos_of_ne_zero hg0)
          simp [hg0, hjY]
      change (-1 : Int) ^ S.card * (A_count e S : Int) ^ v * (D_count e S : Int) ^ (m - v) =
        (-1 : Int) ^ suppCard g * (AFn g : Int) ^ v * (DFn g : Int) ^ (m - v)
      rw [hA, hD]; unfold suppCard; rw [← hS_eq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro g _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold gTerm
  by_cases hvalid : (∀ j : Fin 7, (g j).val ≤ bgsCap j) ∧ bgsSum g ≤ 11
  · rw [if_pos hvalid, ← multFn_eq_card_fiber g hvalid.1 hvalid.2]; ring
  · rw [if_neg hvalid]
    have hempty : (validBgs.filter fun e : BgsDigits => ∀ i : Fin 7, 0 < (g i).val → e i = g i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e heV hagree
      apply hvalid
      obtain ⟨heCap, heSum⟩ := mem_validBgs.mp heV
      have hle : ∀ j : Fin 7, (g j).val ≤ (e j).val := by
        intro j; by_cases h0 : (g j).val = 0
        · omega
        · rw [hagree j (Nat.pos_of_ne_zero h0)]
      refine ⟨fun j => le_trans (hle j) (heCap j), ?_⟩
      have hsumLe : bgsSum g ≤ bgsSum e := Finset.sum_le_sum fun j _ => hle j
      unfold BGS_E at heSum; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

theorem ieLocalSum_eq_exact (m v : Nat)
    (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    ieLocalSum m v = (exactNumAcc.get m v : Int) := by
  rw [ieLocalSum_eq_sum_g m v hv, ← pairDiff_total_eq_exact m v hm hm6 hv hv3 hvm]
  unfold bgsTotal
  rw [bgsRecAux_spec m v hm hm6 hv hv3 hvm 6 0 rfl Fin.elim0 (fun i => Fin.elim0 i) (by simp)
      11 (by simp) false (by simp) initDp initDp rfl rfl
      (fun s hs => by rw [codeCount_zero, initDp_getD s hs])
      (fun s hs => by rw [codeCount_zero, initDp_getD s hs])
      0 (by simp)]
  apply Finset.sum_congr rfl; intro g _
  apply congrArg (gTerm m v); funext i; simp

/-! ### 5. Fixed-Point `2^160` Upper-Bound Table (`fUb160`) -/

def SCALE_160 : Nat := 2 ^ 160

/-- Exact ceiling upper-bound table `fUb160 m v` satisfying `f[m][v] ≤ fUb160 m v / 2^160`
    for all `1 ≤ v ≤ m ≤ 6` (clamped to `2^160` for `v > 3` or `m > 6`). -/
def fUb160 : Nat → Nat → Nat
  | 1, 1 => 317441710975435038706273855933163123296249467
  | 2, 1 => 15307806134551769454601824615212292576694856159
  | 2, 2 => 78641426225735132649931610131709879686508049740
  | 3, 1 => 42323549557853355933333197535937112276554717393
  | 3, 2 => 157073279016004037794792242734732584655848356818
  | 3, 3 => 268047423744189487429910607906896280449033802605
  | 4, 1 => 71101500942550756271358902740197228924157028381
  | 4, 2 => 224581473547914087002072066801452566397410588075
  | 4, 3 => 371175210928435244603656171726679249992413048993
  | 5, 1 => 98882555294590026901298452961889059884208354202
  | 5, 2 => 279385151014812350034420257258752852802958586151
  | 5, 3 => 446148229369792088792959879661057548972672468178
  | 6, 1 => 125345141611212503490260562911974404037346368325
  | 6, 2 => 325405248524302987018085961756233353099209705773
  | 6, 3 => 503080961962863234263447549373136579965699829233
  | _, _ => SCALE_160

private theorem exactNum_mul_scale_le_fUb160 (m v : Nat)
    (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    exactNumAcc.get m v * SCALE_160 ≤ fUb160 m v * (BGS_N ^ (m + 1) * 63 ^ (m - v)) := by
  interval_cases m <;> interval_cases v <;> decide

theorem ieLocalSum_div_le_fUb160 (m v : Nat)
    (hm : 1 ≤ m) (hm6 : m ≤ 6) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (ieLocalSum m v : ℚ) / ((BGS_N : ℚ) ^ (m + 1) * (63 : ℚ) ^ (m - v)) ≤
      (fUb160 m v : ℚ) / (SCALE_160 : ℚ) := by
  rw [ieLocalSum_eq_exact m v hm hm6 hv hv3 hvm]
  have hden1 : (0 : ℚ) < (BGS_N : ℚ) ^ (m + 1) * (63 : ℚ) ^ (m - v) := by
    unfold BGS_N; positivity
  have hden2 : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160; positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hnat := exactNum_mul_scale_le_fUb160 m v hm hm6 hv hv3 hvm
  have hq : ((exactNumAcc.get m v * SCALE_160 : Nat) : ℚ) ≤
      ((fUb160 m v * (BGS_N ^ (m + 1) * 63 ^ (m - v)) : Nat) : ℚ) := by exact_mod_cast hnat
  push_cast at hq ⊢
  exact hq

end ShrincsGolfCandidate.Bgs4.BgsLocal

#print axioms ShrincsGolfCandidate.Bgs4.BgsLocal.card_validBgs
#print axioms ShrincsGolfCandidate.Bgs4.BgsLocal.ieLocalSum_eq_exact
#print axioms ShrincsGolfCandidate.Bgs4.BgsLocal.ieLocalSum_div_le_fUb160
