import ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook

/-!
# Wave C-PCW local owner-tree coverage: definitions and kernel-algorithm correctness

The `{0,1}` PCW gate restricts BGS-CC codewords to the `BGS_NK = 5352` ranks with `pcwKeep`.
This file defines the exact inclusion–exclusion numerator `ieLocalSum m v` over the *kept* code and
proves that a kernel-friendly evaluator computes it:

1. **Grouping** (`ieLocalSum_eq_gSum`): the `(codeword, S)` double sum collapses onto grouped digit
   vectors `g` (`g i = e i` on `S`, `0` off `S`) with multiplicity `Mgrp g`.
2. **Spread bitsets**: every kept-codeword predicate is a `Nat` with one `14`-bit field per kept
   codeword; `&&&` is conjunction and `% (2^14 - 1)` is the count (`spreadL_*` lemmas).
3. **DFS** (`dfsL`): a depth-first walk over the grouped vectors sharing prefix conjunctions, with
   leaf-parent collapse on coordinate `6`; `dfsL_getD` identifies each output coordinate with the
   grouped sum (`specSum`) for one `(m, v)`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open scoped BigOperators

set_option linter.constructorNameAsVariable false

/-! ### 1. Owner-tree predicates -/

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

/-! ### 2. PCW-kept code, local counts and the inclusion–exclusion numerator -/

/-- Ranks accepted by the PCW gate. -/
def keptRanks : Finset (Fin BGS_N) := Finset.univ.filter fun r => pcwKeep r.val = true

theorem card_keptRanks : keptRanks.card = BGS_NK := card_pcwKeep

/-- Number of kept codewords `x` with `x_i < e_i` for all `i ∈ S`. -/
def A_count (e : BgsDigits) (S : Finset (Fin 7)) : Nat :=
  (keptRanks.filter fun x => ∀ i ∈ S, (bgsUnrank x i).val < (e i).val).card

/-- Number of `(otherLeaf, kept codeword)` pairs failing every requirement in `S`. -/
def D_count (e : BgsDigits) (S : Finset (Fin 7)) : Nat :=
  ∑ j : Fin 6, if (⟨j.val, by omega⟩ : Fin 7) ∈ S then 0
    else 2 ^ (5 - j.val) * A_count e (S.filter fun i : Fin 7 => i.val < j.val)

/-- Exact inclusion–exclusion numerator for `(m, v)` in one owner tree over the kept code. -/
def ieLocalSum (m v : Nat) : Int :=
  ∑ r ∈ keptRanks, ∑ S : Finset (Fin 7),
    (-1 : Int) ^ S.card * (A_count (bgsUnrank r) S : Int) ^ v * (D_count (bgsUnrank r) S : Int) ^ (m - v)

theorem A_count_eq_card_sameFailing (target : Fin 64) (e : BgsDigits) (S : Finset (Fin 7)) :
    (keptRanks.filter fun x => ∀ i ∈ S, ¬ priorCoversReq (target, e) (target, bgsUnrank x) i).card =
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
    ((otherLeaves target ×ˢ keptRanks).filter fun p =>
        ∀ i ∈ S, ¬ priorCoversReq (target, e) (p.1, bgsUnrank p.2) i).card = D_count e S := by
  let F : Fin 6 → Finset (Fin 64 × Fin BGS_N) := fun j =>
    ((Finset.univ.filter fun a : Fin 64 => divergesAt j a target) ×ˢ keptRanks).filter
      fun p => ∀ i ∈ S, ¬ priorCoversReq (target, e) (p.1, bgsUnrank p.2) i
  have hpart : ((otherLeaves target ×ˢ keptRanks).filter fun p =>
        ∀ i ∈ S, ¬ priorCoversReq (target, e) (p.1, bgsUnrank p.2) i) = Finset.univ.biUnion F := by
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
    have hcov : priorCoversReq (target, e) (a, bgsUnrank x) j7 := by
      unfold priorCoversReq
      simp only [j7, j.isLt, ↓reduceDIte]
      exact Or.inl hmem.1
    exact hfail j7 hjS hcov
  · rw [if_neg hjS]
    have heqF : F j = (Finset.univ.filter fun a : Fin 64 => divergesAt j a target) ×ˢ
        (keptRanks.filter fun x : Fin BGS_N =>
          ∀ i ∈ S.filter (fun i : Fin 7 => i.val < j.val), (bgsUnrank x i).val < (e i).val) := by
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

/-! ### 3. Grouping `(codeword, S)` pairs by `g = e · 1_S` -/

/-- Grid of grouped digit vectors (`g i ∈ [0, c_i]`; `g i = 0` means `i ∉ S`). -/
def gGrid : Finset (Fin 7 → Nat) := Fintype.piFinset fun i => Finset.range (bgsCap i.val + 1)

def gSupp (g : Fin 7 → Nat) : Finset (Fin 7) := Finset.univ.filter fun i => g i ≠ 0

def Agrp (g : Fin 7 → Nat) : Nat :=
  (keptRanks.filter fun x => ∀ i, g i ≠ 0 → (bgsUnrank x i).val < g i).card

def Mgrp (g : Fin 7 → Nat) : Nat :=
  (keptRanks.filter fun x => ∀ i, g i ≠ 0 → (bgsUnrank x i).val = g i).card

def gTrunc (g : Fin 7 → Nat) (j : Nat) : Fin 7 → Nat := fun i => if i.val < j then g i else 0

def Dgrp (g : Fin 7 → Nat) : Nat :=
  ∑ j : Fin 6, if g ⟨j.val, by omega⟩ ≠ 0 then 0 else 2 ^ (5 - j.val) * Agrp (gTrunc g j.val)

def gSum (m v : Nat) : Int :=
  ∑ g ∈ gGrid, (-1 : Int) ^ (gSupp g).card * (Mgrp g : Int) * (Agrp g : Int) ^ v * (Dgrp g : Int) ^ (m - v)

/-- Grouped vector of a `(rank, S)` pair. -/
def gOf (r : Fin BGS_N) (S : Finset (Fin 7)) : Fin 7 → Nat :=
  fun i => if i ∈ S then (bgsUnrank r i).val else 0

private theorem gOf_mem (r : Fin BGS_N) (S : Finset (Fin 7)) : gOf r S ∈ gGrid := by
  simp only [gGrid, Fintype.mem_piFinset, Finset.mem_range]
  intro i; unfold gOf; split_ifs
  · exact Nat.lt_succ_of_le (bgsUnrank_cap r i)
  · omega

private theorem A_count_eq_Agrp (r : Fin BGS_N) (S : Finset (Fin 7))
    (hgood : ∀ i ∈ S, 1 ≤ (bgsUnrank r i).val) : A_count (bgsUnrank r) S = Agrp (gOf r S) := by
  unfold A_count Agrp
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h i hi
    have hiS : i ∈ S := by by_contra hn; exact hi (by simp [gOf, hn])
    simp only [gOf, hiS, ↓reduceIte]; exact h i hiS
  · intro h i hiS
    have := h i (by simp only [gOf, hiS, ↓reduceIte]; have := hgood i hiS; omega)
    simpa [gOf, hiS] using this

private theorem gTrunc_gOf (r : Fin BGS_N) (S : Finset (Fin 7)) (j : Nat) :
    gTrunc (gOf r S) j = gOf r (S.filter fun i : Fin 7 => i.val < j) := by
  funext i
  simp only [gTrunc, gOf, Finset.mem_filter]
  by_cases hij : i.val < j <;> by_cases hiS : i ∈ S <;> simp [hij, hiS]

private theorem D_count_eq_Dgrp (r : Fin BGS_N) (S : Finset (Fin 7))
    (hgood : ∀ i ∈ S, 1 ≤ (bgsUnrank r i).val) : D_count (bgsUnrank r) S = Dgrp (gOf r S) := by
  unfold D_count Dgrp
  apply Finset.sum_congr rfl
  intro j _
  have hiff : (⟨j.val, by omega⟩ : Fin 7) ∈ S ↔ gOf r S ⟨j.val, by omega⟩ ≠ 0 := by
    constructor
    · intro h; simp only [gOf, h, ↓reduceIte]; have := hgood _ h; omega
    · intro h; by_contra hn; exact h (by simp [gOf, hn])
  by_cases hj : (⟨j.val, by omega⟩ : Fin 7) ∈ S
  · rw [if_pos hj, if_pos (hiff.mp hj)]
  · rw [if_neg hj, if_neg (fun h => hj (hiff.mpr h)), gTrunc_gOf,
      A_count_eq_Agrp r _ (fun i hi => hgood i (Finset.mem_filter.mp hi).1)]

private theorem gSupp_gOf (r : Fin BGS_N) (S : Finset (Fin 7))
    (hgood : ∀ i ∈ S, 1 ≤ (bgsUnrank r i).val) : gSupp (gOf r S) = S := by
  ext i
  simp only [gSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; by_contra hn; exact h (by simp [gOf, hn])
  · intro h; simp only [gOf, h, ↓reduceIte]; have := hgood i h; omega

theorem ieLocalSum_eq_gSum (m v : Nat) (hv : 1 ≤ v) : ieLocalSum m v = gSum m v := by
  unfold ieLocalSum gSum
  let T : Fin BGS_N × Finset (Fin 7) → Int := fun p =>
    (-1 : Int) ^ p.2.card * (A_count (bgsUnrank p.1) p.2 : Int) ^ v *
      (D_count (bgsUnrank p.1) p.2 : Int) ^ (m - v)
  let good : Fin BGS_N × Finset (Fin 7) → Prop := fun p => ∀ i ∈ p.2, 1 ≤ (bgsUnrank p.1 i).val
  have h1 : (∑ r ∈ keptRanks, ∑ S : Finset (Fin 7),
      (-1 : Int) ^ S.card * (A_count (bgsUnrank r) S : Int) ^ v * (D_count (bgsUnrank r) S : Int) ^ (m - v)) =
      ∑ p ∈ keptRanks ×ˢ (Finset.univ : Finset (Finset (Fin 7))), T p := by
    rw [Finset.sum_product]
  rw [h1]
  have hgoodOnly : ∀ p ∈ keptRanks ×ˢ (Finset.univ : Finset (Finset (Fin 7))), T p ≠ 0 → good p := by
    intro p _ hT i hi
    by_contra hlt
    apply hT
    have hA : A_count (bgsUnrank p.1) p.2 = 0 := by
      unfold A_count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have := hx i hi; omega
    simp only [T, hA, Nat.cast_zero, zero_pow (by omega : v ≠ 0), mul_zero, zero_mul]
  rw [← Finset.sum_filter_of_ne hgoodOnly]
  have hmaps : ∀ p ∈ (keptRanks ×ˢ (Finset.univ : Finset (Finset (Fin 7)))).filter good,
      gOf p.1 p.2 ∈ gGrid := fun p _ => gOf_mem p.1 p.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro g hg
  set fib := ((keptRanks ×ˢ (Finset.univ : Finset (Finset (Fin 7)))).filter good).filter
    (fun p => gOf p.1 p.2 = g) with hfib
  have hconst : ∀ p ∈ fib, T p =
      (-1 : Int) ^ (gSupp g).card * (Agrp g : Int) ^ v * (Dgrp g : Int) ^ (m - v) := by
    intro p hp
    simp only [hfib, Finset.mem_filter] at hp
    obtain ⟨⟨_, hgd⟩, hpg⟩ := hp
    have hS : p.2.card = (gSupp g).card := by rw [← hpg, gSupp_gOf p.1 p.2 hgd]
    simp only [T]
    rw [A_count_eq_Agrp p.1 p.2 hgd, D_count_eq_Dgrp p.1 p.2 hgd, hpg, hS]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : fib.card = Mgrp g := by
    unfold Mgrp
    refine Finset.card_bij' (fun p _ => p.1) (fun r _ => (r, gSupp g)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [hfib, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨hk, _⟩, _⟩, hpg⟩ := hp
      rw [Finset.mem_filter]
      refine ⟨hk, fun i hi => ?_⟩
      rw [← hpg] at hi ⊢
      have hiS : i ∈ p.2 := by by_contra hn; exact hi (by simp [gOf, hn])
      simp [gOf, hiS]
    · intro r hr
      have hk : r ∈ keptRanks := (Finset.mem_filter.mp hr).1
      have hag : ∀ i, g i ≠ 0 → (bgsUnrank r i).val = g i := (Finset.mem_filter.mp hr).2
      rw [hfib, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hk, Finset.mem_univ (gSupp g)⟩, fun i hi => ?_⟩, ?_⟩
      · have hi' : g i ≠ 0 := (Finset.mem_filter.mp hi).2
        show 1 ≤ (bgsUnrank r i).val
        rw [hag i hi']; omega
      · funext i
        show (if i ∈ gSupp g then (bgsUnrank r i).val else 0) = g i
        by_cases hi : g i = 0
        · have : i ∉ gSupp g := fun h => (Finset.mem_filter.mp h).2 hi
          rw [if_neg this, hi]
        · have : i ∈ gSupp g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [if_pos this, hag i hi]
    · intro p hp
      rw [hfib, Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨_, hgd⟩, hpg⟩ := hp
      show (p.1, gSupp g) = p
      rw [← hpg, gSupp_gOf p.1 p.2 hgd]
    · intro r _; rfl
  rw [hcard]; ring

/-! ### 4. Spread bitsets: one `14`-bit field per kept codeword -/

/-- Little-endian base-`2^14` number with fields `xs`. -/
def spreadL : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 14 * spreadL xs

/-- Field sum of a spread number (exact while the sum is `< 2^14 - 1`). -/
def pop (X : Nat) : Nat := X % 16383

theorem spreadL_mod (xs : List Nat) : spreadL xs % 16383 = xs.sum % 16383 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [spreadL, List.sum_cons]
    rw [show x + 2 ^ 14 * spreadL xs = (x + spreadL xs) + 16383 * spreadL xs by ring,
      Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod]

/-- Bitset of a Boolean predicate over a list (field `1` where it holds). -/
def bitsOf {α : Type} (l : List α) (p : α → Bool) : Nat :=
  spreadL (l.map fun r => if p r then 1 else 0)

theorem pop_bitsOf {α : Type} (l : List α) (p : α → Bool) (hl : l.length < 16383) :
    pop (bitsOf l p) = l.countP p := by
  have hsum : (l.map fun r => if p r then 1 else 0).sum = l.countP p := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [ih (by simp at hl; omega)]
      cases p a <;> simp; omega
  unfold pop bitsOf
  rw [spreadL_mod, hsum, Nat.mod_eq_of_lt (lt_of_le_of_lt (List.countP_le_length) hl)]

private theorem bit_mul_testBit (x y n : Nat) (hx : x ≤ 1) (hy : y ≤ 1) :
    (x * y).testBit n = (x.testBit n && y.testBit n) := by
  interval_cases x <;> interval_cases y <;> simp

private theorem land_field (a b X Y : Nat) (ha : a < 2 ^ 14) (hb : b < 2 ^ 14) (hab : a &&& b < 2 ^ 14) :
    (a + 2 ^ 14 * X) &&& (b + 2 ^ 14 * Y) = (a &&& b) + 2 ^ 14 * (X &&& Y) := by
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab]
  by_cases hn : n < 14
  · simp [hn, Nat.testBit_and]
  · simp [hn, Nat.testBit_and]

theorem bitsOf_land {α : Type} (l : List α) (p q : α → Bool) :
    bitsOf l p &&& bitsOf l q = bitsOf l (fun r => p r && q r) := by
  induction l with
  | nil => simp [bitsOf, spreadL]
  | cons a l ih =>
    simp only [bitsOf, List.map_cons, spreadL] at ih ⊢
    have hb : ∀ b : Bool, (if b = true then 1 else 0) < 2 ^ 14 := fun b => by cases b <;> decide
    have hand : ((if p a = true then 1 else 0) &&& if q a = true then 1 else 0) =
        if (p a && q a) = true then 1 else 0 := by
      rcases Bool.eq_false_or_eq_true (p a) with hp | hp <;>
        rcases Bool.eq_false_or_eq_true (q a) with hq | hq <;> simp [hp, hq]
    rw [land_field _ _ _ _ (hb _) (hb _) (by rw [hand]; exact hb _), ih, hand]

theorem bitsOf_add {α : Type} (l : List α) (p q : α → Bool) (h : ∀ r ∈ l, ¬ (p r = true ∧ q r = true)) :
    bitsOf l p + bitsOf l q = bitsOf l (fun r => p r || q r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [bitsOf, List.map_cons, spreadL] at ih ⊢
    have ha := h a (List.mem_cons_self ..)
    rw [← ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    rcases Bool.eq_false_or_eq_true (p a) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q a) with hq | hq
    · exact absurd ⟨hp, hq⟩ ha
    all_goals (simp [hp, hq]) <;> ring

theorem bitsOf_sub {α : Type} (l : List α) (p q : α → Bool) (h : ∀ r ∈ l, ¬ (p r = true ∧ q r = true)) :
    bitsOf l (fun r => p r || q r) - bitsOf l q = bitsOf l p := by
  rw [← bitsOf_add l p q h, Nat.add_sub_cancel]

private theorem shift_field (a X M : Nat) (ha : a < 2 ^ 14) :
    ((a + 2 ^ 14 * X) >>> 13) &&& (1 + 2 ^ 14 * M) = a / 2 ^ 13 + 2 ^ 14 * ((X >>> 13) &&& M) := by
  have ha2 : a / 2 ^ 13 < 2 ^ 14 := by omega
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm a, Nat.add_comm 1, Nat.add_comm (a / 2 ^ 13),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2 ^ 14),
    Nat.testBit_two_pow_mul_add _ ha2]
  by_cases h0 : n = 0
  · subst h0
    have hd : (a / 2 ^ 13).testBit 0 = a.testBit 13 := by rw [Nat.testBit_div_two_pow]
    simp only [show (13 + 0 < 14) = True by decide, show (0 < 14) = True by decide, ite_true, hd,
      show (1 : Nat).testBit 0 = true by decide, Bool.and_true]
  · by_cases hn : n < 14
    · have h1 : ¬ (13 + n < 14) := by omega
      have h2 : (1 : Nat).testBit n = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)]; rfl
      have h3 : (a / 2 ^ 13).testBit n = false := by
        rw [Nat.testBit_div_two_pow]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hn, h1, ↓reduceIte, h2, h3, Bool.and_false]
    · have h1 : ¬ (13 + n < 14) := by omega
      simp only [hn, h1, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
      congr 2; omega

/-- Threshold extraction: fields `[k ≤ x]` from digit fields `x ≤ 9` (for `k ≤ 10`). -/
theorem spreadL_ge {α : Type} (l : List α) (d : α → Nat) (hd : ∀ r ∈ l, d r ≤ 9) (k : Nat) (hk : k ≤ 10) :
    ((spreadL (l.map d) + (2 ^ 13 - k) * bitsOf l (fun _ => true)) >>> 13) &&& bitsOf l (fun _ => true) =
      bitsOf l (fun r => decide (k ≤ d r)) := by
  induction l with
  | nil => simp [bitsOf, spreadL]
  | cons a l ih =>
    have hda := hd a (List.mem_cons_self ..)
    simp only [bitsOf, List.map_cons, spreadL, if_true] at ih ⊢
    rw [show d a + 2 ^ 14 * spreadL (l.map d) + (2 ^ 13 - k) * (1 + 2 ^ 14 * spreadL (l.map fun _ => 1)) =
        (d a + (2 ^ 13 - k)) + 2 ^ 14 * (spreadL (l.map d) + (2 ^ 13 - k) * spreadL (l.map fun _ => 1)) by ring]
    rw [shift_field _ _ _ (by omega), ih (fun r hr => hd r (List.mem_cons_of_mem _ hr))]
    congr 1
    by_cases hka : k ≤ d a
    · simp only [hka, decide_true, ↓reduceIte]; omega
    · simp only [hka, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### 5. The kept list, digit fields and the precomputed `P`/`Q` table -/

/-- Kept ranks in increasing order. -/
def keptList : List Nat := (List.range BGS_N).filter fun r => pcwMask.testBit r

set_option maxRecDepth 200000 in
theorem keptList_length : keptList.length = 5352 := by decide +kernel

attribute [irreducible] keptList

/-- Digit `i` of codeword rank `r` (`0` outside range). -/
def digNat (r i : Nat) : Nat :=
  if h : r < BGS_N then (if hi : i < 7 then (bgsUnrank ⟨r, h⟩ ⟨i, hi⟩).val else 0) else 0

theorem digNat_le (r i : Nat) : digNat r i ≤ 9 := by
  unfold digNat; split_ifs
  · exact le_trans (bgsUnrank_cap _ _) (bgsCap_le_nine _)
  · omega
  · omega

theorem digNat_fin (x : Fin BGS_N) (i : Fin 7) : digNat x.val i.val = (bgsUnrank x i).val := by
  simp [digNat, x.isLt, i.isLt]

private theorem finset_sum_range_eq_list (n : Nat) (f : Nat → Nat) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

/-- Finset counts over kept ranks are list counts over `keptList`. -/
theorem card_keptRanks_filter (q : Nat → Bool) :
    (keptRanks.filter fun x => q x.val = true).card = keptList.countP q := by
  unfold keptRanks keptList
  rw [Finset.filter_filter, Finset.card_filter, List.countP_filter]
  rw [show (∑ x : Fin BGS_N, if pcwKeep x.val = true ∧ q x.val = true then 1 else 0) =
      ∑ i ∈ Finset.range BGS_N, (if (pcwMask.testBit i && q i) = true then 1 else 0) by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if (pcwMask.testBit i && q i) = true then 1 else 0) BGS_N]
    apply Finset.sum_congr rfl; intro x _
    rw [pcwKeep_eq_testBit x.val (lt_of_lt_of_le x.isLt (by decide))]
    simp [Bool.and_eq_true]]
  rw [finset_sum_range_eq_list]
  generalize List.range BGS_N = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    rcases Bool.eq_false_or_eq_true (pcwMask.testBit a) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (q a) with h2 | h2 <;> simp [h1, h2, Nat.add_comm]

/-- Digit-field table: `dig i = spreadL (digits i of kept codewords)`, `ones = bitsOf true`. -/
structure BTab where
  dig : Nat → Nat
  ones : Nat

def BTab.Valid (tb : BTab) : Prop :=
  tb.ones = bitsOf keptList (fun _ => true) ∧
    ∀ i < 7, tb.dig i = spreadL (keptList.map fun r => digNat r i)

/-- `P k c` = fields `[digit k < c]`. -/
def BTab.P (tb : BTab) (k c : Nat) : Nat :=
  tb.ones - (((tb.dig k + (2 ^ 13 - c) * tb.ones) >>> 13) &&& tb.ones)

/-- `Q k c` = fields `[digit k = c]`. -/
def BTab.Q (tb : BTab) (k c : Nat) : Nat := tb.P k (c + 1) - tb.P k c

theorem BTab.P_eq {tb : BTab} (hv : tb.Valid) {k c : Nat} (hk : k < 7) (hc : c ≤ 10) :
    tb.P k c = bitsOf keptList (fun r => decide (digNat r k < c)) := by
  unfold BTab.P
  rw [hv.1, hv.2 k hk, spreadL_ge keptList (fun r => digNat r k) (fun r _ => digNat_le r k) c hc]
  have h := bitsOf_sub keptList (fun r => decide (digNat r k < c)) (fun r => decide (c ≤ digNat r k))
    (fun r _ h => by simp at h; omega)
  rw [← h]; congr 1; unfold bitsOf; congr 1; apply List.map_congr_left; intro r _
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : digNat r k < c <;> simp [h1] <;> omega

theorem BTab.Q_eq {tb : BTab} (hv : tb.Valid) {k c : Nat} (hk : k < 7) (hc : c ≤ 9) :
    tb.Q k c = bitsOf keptList (fun r => decide (digNat r k = c)) := by
  unfold BTab.Q
  rw [BTab.P_eq hv hk (by omega), BTab.P_eq hv hk (by omega)]
  have h := bitsOf_sub keptList (fun r => decide (digNat r k = c)) (fun r => decide (digNat r k < c))
    (fun r _ h => by simp at h; omega)
  rw [← h]; congr 1; unfold bitsOf; congr 1; apply List.map_congr_left; intro r _
  by_cases h1 : digNat r k < c <;> by_cases h2 : digNat r k = c <;> simp [h1, h2] <;> omega

/-- Precomputed `(P k c, Q k c)` for `k < 7`, `1 ≤ c ≤ c_k`. -/
def mkPQ (tb : BTab) : List (List (Nat × Nat)) :=
  (List.range 7).map fun k => (List.range' 1 (bgsCap k)).map fun c => (tb.P k c, tb.Q k c)

def pqP (pq : List (List (Nat × Nat))) (k c : Nat) : Nat := ((pq.getD k []).getD (c - 1) (0, 0)).1
def pqQ (pq : List (List (Nat × Nat))) (k c : Nat) : Nat := ((pq.getD k []).getD (c - 1) (0, 0)).2

private theorem mkPQ_get (tb : BTab) {k c : Nat} (hk : k < 7) (hc1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    ((mkPQ tb).getD k []).getD (c - 1) (0, 0) = (tb.P k c, tb.Q k c) := by
  have h1 : (mkPQ tb).getD k [] = (List.range' 1 (bgsCap k)).map fun c => (tb.P k c, tb.Q k c) := by
    unfold mkPQ; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2 <;> omega

theorem pqP_mkPQ {tb : BTab} (hv : tb.Valid) {k c : Nat} (hk : k < 7) (hc1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pqP (mkPQ tb) k c = bitsOf keptList (fun r => decide (digNat r k < c)) := by
  unfold pqP; rw [mkPQ_get tb hk hc1 hc]
  exact BTab.P_eq hv hk (by have := bgsCap_le_nine k; omega)

theorem pqQ_mkPQ {tb : BTab} (hv : tb.Valid) {k c : Nat} (hk : k < 7) (hc1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pqQ (mkPQ tb) k c = bitsOf keptList (fun r => decide (digNat r k = c)) := by
  unfold pqQ; rw [mkPQ_get tb hk hc1 hc]
  exact BTab.Q_eq hv hk (le_trans hc (bgsCap_le_nine k))

/-! ### 6. DFS evaluator and its grouped-sum specification -/

/-- Coordinate `k` of a grouped vector (`0` for `k ≥ 7`). -/
def gv (t : Fin 7 → Nat) (k : Nat) : Nat := if h : k < 7 then t ⟨k, h⟩ else 0

def stepA (pq : List (List (Nat × Nat))) (k c Am : Nat) : Nat := if c = 0 then Am else Am &&& pqP pq k c
def stepE (pq : List (List (Nat × Nat))) (k c Em : Nat) : Nat := if c = 0 then Em else Em &&& pqQ pq k c
def stepD (k c Am D : Nat) : Nat := if c = 0 then D + (if k < 6 then 2 ^ (5 - k) * pop Am else 0) else D
def stepS (c : Nat) (sgn : Int) : Int := if c = 0 then sgn else -sgn

def Pt (pq : List (List (Nat × Nat))) : Nat → Nat → Nat → (Fin 7 → Nat) → Nat
  | 0, _, Am, _ => Am
  | n + 1, k, Am, t => Pt pq n (k + 1) (stepA pq k (gv t k) Am) t

def Qt (pq : List (List (Nat × Nat))) : Nat → Nat → Nat → (Fin 7 → Nat) → Nat
  | 0, _, Em, _ => Em
  | n + 1, k, Em, t => Qt pq n (k + 1) (stepE pq k (gv t k) Em) t

def Dt (pq : List (List (Nat × Nat))) : Nat → Nat → Nat → (Fin 7 → Nat) → Nat
  | 0, _, _, _ => 0
  | n + 1, k, Am, t =>
      (if gv t k = 0 ∧ k < 6 then 2 ^ (5 - k) * pop Am else 0) + Dt pq n (k + 1) (stepA pq k (gv t k) Am) t

def nzc : Nat → Nat → (Fin 7 → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, k, t => (if gv t k = 0 then 0 else 1) + nzc n (k + 1) t

/-- Grouped vectors that vanish below coordinate `k`. -/
def Tset (k : Nat) : Finset (Fin 7 → Nat) :=
  Fintype.piFinset fun i => if k ≤ i.val then Finset.range (bgsCap i.val + 1) else {0}

def term (pq : List (List (Nat × Nat))) (n k Am Em D : Nat) (sgn : Int) (m v : Nat) (t : Fin 7 → Nat) : Int :=
  sgn * (-1) ^ nzc n k t * (pop (Qt pq n k Em t) : Int) * (pop (Pt pq n k Am t) : Int) ^ v *
    ((D + Dt pq n k Am t : Nat) : Int) ^ (m - v)

def specSum (pq : List (List (Nat × Nat))) (n k Am Em D : Nat) (sgn : Int) (m v : Nat) : Int :=
  ∑ t ∈ Tset k, term pq n k Am Em D sgn m v t

private theorem Pt_congr (pq : List (List (Nat × Nat))) : ∀ (n k X : Nat) (t t' : Fin 7 → Nat),
    (∀ i, k ≤ i → gv t i = gv t' i) → Pt pq n k X t = Pt pq n k X t'
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, X, t, t', h => by
    simp only [Pt]; rw [h k le_rfl]
    exact Pt_congr pq n (k + 1) _ t t' (fun i hi => h i (by omega))

private theorem Qt_congr (pq : List (List (Nat × Nat))) : ∀ (n k X : Nat) (t t' : Fin 7 → Nat),
    (∀ i, k ≤ i → gv t i = gv t' i) → Qt pq n k X t = Qt pq n k X t'
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, X, t, t', h => by
    simp only [Qt]; rw [h k le_rfl]
    exact Qt_congr pq n (k + 1) _ t t' (fun i hi => h i (by omega))

private theorem Dt_congr (pq : List (List (Nat × Nat))) : ∀ (n k X : Nat) (t t' : Fin 7 → Nat),
    (∀ i, k ≤ i → gv t i = gv t' i) → Dt pq n k X t = Dt pq n k X t'
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, X, t, t', h => by
    simp only [Dt]; rw [h k le_rfl]
    rw [Dt_congr pq n (k + 1) _ t t' (fun i hi => h i (by omega))]

private theorem nzc_congr : ∀ (n k : Nat) (t t' : Fin 7 → Nat),
    (∀ i, k ≤ i → gv t i = gv t' i) → nzc n k t = nzc n k t'
  | 0, _, _, _, _ => rfl
  | n + 1, k, t, t', h => by
    simp only [nzc]; rw [h k le_rfl, nzc_congr n (k + 1) t t' (fun i hi => h i (by omega))]

private theorem gv_update_self (t : Fin 7 → Nat) (k : Nat) (hk : k < 7) (c : Nat) :
    gv (Function.update t ⟨k, hk⟩ c) k = c := by
  simp [gv, hk]

private theorem gv_update_ne (t : Fin 7 → Nat) (k : Nat) (hk : k < 7) (c i : Nat) (hi : i ≠ k) :
    gv (Function.update t ⟨k, hk⟩ c) i = gv t i := by
  unfold gv; split_ifs with h
  · rw [Function.update_of_ne]; intro he; apply hi; exact congrArg Fin.val he
  · rfl

theorem sum_Tset_succ (k : Nat) (hk : k < 7) (f : (Fin 7 → Nat) → Int) :
    ∑ t ∈ Tset k, f t =
      ∑ c ∈ Finset.range (bgsCap k + 1), ∑ t ∈ Tset (k + 1), f (Function.update t ⟨k, hk⟩ c) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun t => (t ⟨k, hk⟩, Function.update t ⟨k, hk⟩ 0))
    (fun p => Function.update p.2 ⟨k, hk⟩ p.1) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Tset, Finset.mem_coe, Fintype.mem_piFinset] at ht
    simp only [Tset, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨by simpa using ht ⟨k, hk⟩, fun i => ?_⟩
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; simp
    · rw [Function.update_of_ne hik]
      have := ht i
      have hne : i.val ≠ k := fun h => hik (Fin.ext h)
      by_cases h1 : k + 1 ≤ i.val
      · simpa [h1, show k ≤ i.val by omega] using this
      · simpa [h1, show ¬ k ≤ i.val by omega] using this
  · intro p hp
    simp only [Tset, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
    simp only [Tset, Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; simpa using hp.1
    · rw [Function.update_of_ne hik]
      have := hp.2 i
      have hne : i.val ≠ k := fun h => hik (Fin.ext h)
      by_cases h1 : k + 1 ≤ i.val
      · simpa [h1, show k ≤ i.val by omega] using this
      · simpa [h1, show ¬ k ≤ i.val by omega] using this
  · intro t _
    simp
  · intro p hp
    simp only [Tset, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
    have h0 : p.2 ⟨k, hk⟩ = 0 := by simpa using hp.2 ⟨k, hk⟩
    ext1
    · simp
    · simp only [Function.update_idem]
      rw [← h0, Function.update_eq_self]
  · intro t _
    simp

theorem sum_Tset_seven (f : (Fin 7 → Nat) → Int) : ∑ t ∈ Tset 7, f t = f (fun _ => 0) := by
  have : Tset 7 = {fun _ => 0} := by
    unfold Tset
    have h : (fun i : Fin 7 => if 7 ≤ i.val then Finset.range (bgsCap i.val + 1) else ({0} : Finset Nat)) =
        fun i => {(fun _ : Fin 7 => (0 : Nat)) i} := by
      funext i; simp [show ¬ 7 ≤ i.val by omega]
    rw [h, Fintype.piFinset_singleton]
  rw [this, Finset.sum_singleton]

theorem specSum_step (pq : List (List (Nat × Nat))) (n k Am Em D : Nat) (sgn : Int) (m v : Nat) (hk : k < 7) :
    specSum pq (n + 1) k Am Em D sgn m v =
      ∑ c ∈ Finset.range (bgsCap k + 1),
        specSum pq n (k + 1) (stepA pq k c Am) (stepE pq k c Em) (stepD k c Am D) (stepS c sgn) m v := by
  unfold specSum
  rw [sum_Tset_succ k hk]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro t' ht'
  have hcoord : ∀ i, k + 1 ≤ i → gv (Function.update t' ⟨k, hk⟩ c) i = gv t' i :=
    fun i hi => gv_update_ne t' k hk c i (by omega)
  unfold term
  simp only [Pt, Qt, Dt, nzc, gv_update_self]
  rw [Pt_congr pq n (k + 1) _ _ t' hcoord, Qt_congr pq n (k + 1) _ _ t' hcoord,
    Dt_congr pq n (k + 1) _ _ t' hcoord, nzc_congr n (k + 1) _ t' hcoord]
  unfold stepS stepD
  by_cases hc : c = 0
  · subst hc; simp only [↓reduceIte, true_and, Nat.zero_add]
    congr 2; push_cast; ring
  · simp only [hc, ↓reduceIte, false_and, Nat.zero_add, pow_add, pow_one]
    ring

private theorem Qt_zero (pq : List (List (Nat × Nat))) : ∀ (n k : Nat) (t : Fin 7 → Nat), Qt pq n k 0 t = 0
  | 0, _, _ => rfl
  | n + 1, k, t => by
    simp only [Qt, stepE]; split_ifs
    · exact Qt_zero pq n (k + 1) t
    · rw [Nat.zero_and]; exact Qt_zero pq n (k + 1) t

theorem specSum_zero (pq : List (List (Nat × Nat))) (n k Am D : Nat) (sgn : Int) (m v : Nat) :
    specSum pq n k Am 0 D sgn m v = 0 := by
  unfold specSum term
  apply Finset.sum_eq_zero; intro t _
  simp [Qt_zero, pop]

/-! #### The list-valued DFS (kernel evaluator) -/

/-- The `27` pairs `(m, v)`, `1 ≤ v ≤ min(m, 3)`, `m ≤ 10`. -/
def PAIRS : List (Nat × Nat) :=
  [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3),
   (6, 1), (6, 2), (6, 3), (7, 1), (7, 2), (7, 3), (8, 1), (8, 2), (8, 3), (9, 1), (9, 2), (9, 3),
   (10, 1), (10, 2), (10, 3)]

def wsel (v : Nat) (w : Int × Int × Int) : Int := if v = 1 then w.1 else if v = 2 then w.2.1 else w.2.2

def accLeaf (w : Int × Int × Int) (D : Nat) : List Int :=
  PAIRS.map fun p => wsel p.2 w * (D : Int) ^ (p.1 - p.2)

def accAdd (a b : List Int) : List Int := List.zipWith (· + ·) a b

/-- One leaf-guard value `c ≥ 1` on coordinate `6`. -/
def leafStep (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) (w : Int × Int × Int) (c : Nat) :
    Int × Int × Int :=
  let E2 := Em &&& pqQ pq 6 c
  if E2 = 0 then w else
    let M : Int := pop E2
    let A : Int := pop (Am &&& pqP pq 6 c)
    (w.1 - sgn * M * A, w.2.1 - sgn * M * A ^ 2, w.2.2 - sgn * M * A ^ 3)

/-- Leaf-parent collapse: `Σ_c sign · mult · A^v` for `v = 1, 2, 3` over coordinate `6`. -/
def leafW (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) : Int × Int × Int :=
  let M0 : Int := pop Em
  let A0 : Int := pop Am
  (List.range' 1 8).foldl (leafStep pq Am Em sgn) (sgn * M0 * A0, sgn * M0 * A0 ^ 2, sgn * M0 * A0 ^ 3)

/-- DFS over coordinates `k .. 6` (`n = 6 - k` levels above the leaf parent). -/
def dfsL (pq : List (List (Nat × Nat))) : Nat → Nat → Nat → Nat → Nat → Int → List Int
  | 0, _, Am, Em, D, sgn => accLeaf (leafW pq Am Em sgn) D
  | n + 1, k, Am, Em, D, sgn =>
      (List.range' 1 (bgsCap k)).foldl
        (fun acc c =>
          let E2 := Em &&& pqQ pq k c
          if E2 = 0 then acc else accAdd acc (dfsL pq n (k + 1) (Am &&& pqP pq k c) E2 D (-sgn)))
        (dfsL pq n (k + 1) Am Em (D + 2 ^ (5 - k) * pop Am) sgn)

private theorem length_accAdd (a b : List Int) (ha : a.length = 27) (hb : b.length = 27) :
    (accAdd a b).length = 27 := by
  simp [accAdd, List.length_zipWith, ha, hb]

private theorem getD_accAdd : ∀ (a b : List Int) (i : Nat), a.length = b.length →
    (accAdd a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], [], _, _ => by simp [accAdd]
  | x :: xs, y :: ys, 0, _ => by simp [accAdd]
  | x :: xs, y :: ys, i + 1, h => by
    have := getD_accAdd xs ys i (by simpa using h)
    simpa [accAdd] using this
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem dfsL_length (pq : List (List (Nat × Nat))) : ∀ (n k Am Em D : Nat) (sgn : Int),
    (dfsL pq n k Am Em D sgn).length = 27
  | 0, _, _, _, _, _ => by simp [dfsL, accLeaf, PAIRS]
  | n + 1, k, Am, Em, D, sgn => by
    simp only [dfsL]
    generalize List.range' 1 (bgsCap k) = l
    have h0 := dfsL_length pq n (k + 1) Am Em (D + 2 ^ (5 - k) * pop Am) sgn
    generalize dfsL pq n (k + 1) Am Em (D + 2 ^ (5 - k) * pop Am) sgn = z at h0 ⊢
    induction l generalizing z with
    | nil => exact h0
    | cons c l ih =>
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact h0
      · exact length_accAdd _ _ h0 (dfsL_length pq n (k + 1) _ _ _ _)

private theorem sum_range_succ_list {M : Type} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ∑ c ∈ Finset.range (n + 1), f c = f 0 + ((List.range' 1 n).map f).sum := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  rw [List.range'_eq_map_range, List.map_map]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp [Function.comp, Nat.add_comm]

private theorem wsel_leafStep (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) (v : Nat)
    (hv : 1 ≤ v ∧ v ≤ 3) (w : Int × Int × Int) (c : Nat) :
    wsel v (leafStep pq Am Em sgn w c) =
      wsel v w - sgn * (pop (Em &&& pqQ pq 6 c) : Int) * (pop (Am &&& pqP pq 6 c) : Int) ^ v := by
  unfold leafStep
  by_cases hE : (Em &&& pqQ pq 6 c) = 0
  · simp only [hE, ↓reduceIte]; simp [pop]
  · simp only [hE, ↓reduceIte]
    rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl <;> simp [wsel]

private theorem wsel_foldl (pq : List (List (Nat × Nat))) (Am Em : Nat) (sgn : Int) (v : Nat)
    (hv : 1 ≤ v ∧ v ≤ 3) : ∀ (l : List Nat) (w : Int × Int × Int),
    wsel v (l.foldl (leafStep pq Am Em sgn) w) =
      wsel v w + (l.map fun c => -sgn * (pop (Em &&& pqQ pq 6 c) : Int) * (pop (Am &&& pqP pq 6 c) : Int) ^ v).sum
  | [], w => by simp
  | c :: l, w => by
    rw [List.foldl_cons, wsel_foldl pq Am Em sgn v hv l, wsel_leafStep pq Am Em sgn v hv]
    simp only [List.map_cons, List.sum_cons]; ring

theorem PAIRS_valid (i : Nat) (hi : i < 27) :
    1 ≤ (PAIRS.getD i (0, 0)).2 ∧ (PAIRS.getD i (0, 0)).2 ≤ 3 ∧
      (PAIRS.getD i (0, 0)).2 ≤ (PAIRS.getD i (0, 0)).1 ∧ (PAIRS.getD i (0, 0)).1 ≤ 10 := by
  interval_cases i <;> decide

private theorem getD_accLeaf (w : Int × Int × Int) (D i : Nat) (hi : i < 27) :
    (accLeaf w D).getD i 0 =
      wsel (PAIRS.getD i (0, 0)).2 w * (D : Int) ^ ((PAIRS.getD i (0, 0)).1 - (PAIRS.getD i (0, 0)).2) := by
  unfold accLeaf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [PAIRS]; omega)]
  rfl

/-- **DFS correctness**: output coordinate `i` is the grouped sum for `(m, v) = PAIRS[i]`. -/
theorem dfsL_getD (pq : List (List (Nat × Nat))) : ∀ (n k : Nat), k + n = 6 →
    ∀ (Am Em D : Nat) (sgn : Int) (i : Nat), i < 27 →
    (dfsL pq n k Am Em D sgn).getD i 0 =
      specSum pq (n + 1) k Am Em D sgn (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2
  | 0, k, hk, Am, Em, D, sgn, i, hi => by
    obtain rfl : k = 6 := by omega
    obtain ⟨hv1, hv3, -, -⟩ := PAIRS_valid i hi
    simp only [dfsL]
    rw [getD_accLeaf _ _ _ hi, specSum_step pq 0 6 Am Em D sgn _ _ (by decide),
      show bgsCap 6 = 8 from rfl, sum_range_succ_list]
    generalize PAIRS.getD i (0, 0) = mv at hv1 hv3 ⊢
    obtain ⟨m, v⟩ := mv
    simp only at hv1 hv3 ⊢
    have hleaf : ∀ c, specSum pq 0 7 (stepA pq 6 c Am) (stepE pq 6 c Em) (stepD 6 c Am D) (stepS c sgn) m v =
        stepS c sgn * (pop (stepE pq 6 c Em) : Int) * (pop (stepA pq 6 c Am) : Int) ^ v * (D : Int) ^ (m - v) := by
      intro c
      unfold specSum; rw [sum_Tset_seven]; unfold term
      have hD : stepD 6 c Am D = D := by simp [stepD]
      simp only [nzc, Pt, Qt, Dt, hD, pow_zero, mul_one, Nat.add_zero]
    simp only [hleaf]
    unfold leafW
    rw [wsel_foldl pq Am Em sgn v ⟨hv1, hv3⟩, add_mul, ← List.sum_map_mul_right]
    congr 1
    · simp only [stepS, stepA, stepE, ↓reduceIte]
      rcases (by omega : v = 1 ∨ v = 2 ∨ v = 3) with h | h | h <;> subst h <;> simp [wsel]
    all_goals
      congr 1; apply List.map_congr_left; intro c hc
      have hc0 : c ≠ 0 := by simp [List.mem_range'] at hc; omega
      simp only [stepS, stepA, stepE, hc0, ↓reduceIte]; ring
  | n + 1, k, hk, Am, Em, D, sgn, i, hi => by
    have hk6 : k < 6 := by omega
    rw [specSum_step pq (n + 1) k Am Em D sgn _ _ (by omega), sum_range_succ_list]
    have hz := dfsL_getD pq n (k + 1) (by omega) Am Em (D + 2 ^ (5 - k) * pop Am) sgn i hi
    have h0 : specSum pq (n + 1) (k + 1) (stepA pq k 0 Am) (stepE pq k 0 Em) (stepD k 0 Am D) (stepS 0 sgn)
        (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 =
          (dfsL pq n (k + 1) Am Em (D + 2 ^ (5 - k) * pop Am) sgn).getD i 0 := by
      rw [hz]; simp [stepA, stepE, stepD, stepS, hk6]
    rw [h0]
    simp only [dfsL]
    have hmem : ∀ c ∈ List.range' 1 (bgsCap k), c ≠ 0 := by
      intro c hc; simp [List.mem_range'] at hc; omega
    have hl0 := dfsL_length pq n (k + 1) Am Em (D + 2 ^ (5 - k) * pop Am) sgn
    generalize List.range' 1 (bgsCap k) = l at hmem ⊢
    generalize dfsL pq n (k + 1) Am Em (D + 2 ^ (5 - k) * pop Am) sgn = z at hl0 ⊢
    induction l generalizing z with
    | nil => simp
    | cons c l ih =>
      have hc0 : c ≠ 0 := hmem c (List.mem_cons_self ..)
      have hmem' : ∀ c ∈ l, c ≠ 0 := fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc')
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hchild : specSum pq (n + 1) (k + 1) (stepA pq k c Am) (stepE pq k c Em) (stepD k c Am D)
          (stepS c sgn) (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 =
          (if (Em &&& pqQ pq k c) = 0 then 0
            else (dfsL pq n (k + 1) (Am &&& pqP pq k c) (Em &&& pqQ pq k c) D (-sgn)).getD i 0) := by
        simp only [stepA, stepE, stepD, stepS, hc0, ↓reduceIte]
        split_ifs with hE
        · rw [hE]; exact specSum_zero _ _ _ _ _ _ _ _
        · rw [dfsL_getD pq n (k + 1) (by omega) _ _ _ _ i hi]
      rw [hchild]
      split_ifs with hE
      · rw [ih hmem' z hl0]; ring
      · have hlc := dfsL_length pq n (k + 1) (Am &&& pqP pq k c) (Em &&& pqQ pq k c) D (-sgn)
        rw [ih hmem' _ (length_accAdd _ _ hl0 hlc), getD_accAdd _ _ _ (by rw [hl0, hlc])]; ring

/-! ### 7. Semantic bridge: the top-level grouped sum is `gSum` -/

def pOK : Nat → Nat → (Fin 7 → Nat) → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, k, t, r => (gv t k == 0 || decide (digNat r k < gv t k)) && pOK n (k + 1) t r

def qOK : Nat → Nat → (Fin 7 → Nat) → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, k, t, r => (gv t k == 0 || decide (digNat r k = gv t k)) && qOK n (k + 1) t r

theorem pOK_iff : ∀ (n k : Nat) (t : Fin 7 → Nat) (r : Nat),
    pOK n k t r = true ↔ ∀ j < n, gv t (k + j) = 0 ∨ digNat r (k + j) < gv t (k + j)
  | 0, _, _, _ => by simp [pOK]
  | n + 1, k, t, r => by
    rw [pOK, Bool.and_eq_true, pOK_iff n (k + 1) t r]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · have := h j (by omega); rwa [show k + 1 + j = k + (j + 1) by omega] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem qOK_iff : ∀ (n k : Nat) (t : Fin 7 → Nat) (r : Nat),
    qOK n k t r = true ↔ ∀ j < n, gv t (k + j) = 0 ∨ digNat r (k + j) = gv t (k + j)
  | 0, _, _, _ => by simp [qOK]
  | n + 1, k, t, r => by
    rw [qOK, Bool.and_eq_true, qOK_iff n (k + 1) t r]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · have := h j (by omega); rwa [show k + 1 + j = k + (j + 1) by omega] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem gv_le_cap (t : Fin 7 → Nat) (ht : t ∈ gGrid) (k : Nat) : gv t k ≤ bgsCap k := by
  unfold gv; split_ifs with hk
  · have := (Fintype.mem_piFinset.mp ht) ⟨k, hk⟩
    simp only [Finset.mem_range] at this; omega
  · omega

theorem Pt_bitsOf (pq : List (List (Nat × Nat))) (l : List Nat)
    (hP : ∀ k c, k < 7 → 1 ≤ c → c ≤ bgsCap k → pqP pq k c = bitsOf l (fun r => decide (digNat r k < c)))
    (t : Fin 7 → Nat) (ht : ∀ k, gv t k ≤ bgsCap k) :
    ∀ (n k : Nat) (p : Nat → Bool), Pt pq n k (bitsOf l p) t = bitsOf l (fun r => p r && pOK n k t r)
  | 0, k, p => by
    rw [Pt]; congr 1; funext r; rw [pOK, Bool.and_true]
  | n + 1, k, p => by
    rw [Pt, stepA]
    by_cases h0 : gv t k = 0
    · rw [if_pos h0, Pt_bitsOf pq l hP t ht n (k + 1) p]
      congr 1; funext r; rw [pOK, h0]; simp
    · have hk7 : k < 7 := by
        by_contra hk; exact h0 (by simp [gv, show ¬ k < 7 by omega])
      have hb : (gv t k == 0) = false := by simp [h0]
      rw [if_neg h0, hP k (gv t k) hk7 (by omega) (ht k), bitsOf_land, Pt_bitsOf pq l hP t ht n (k + 1)]
      congr 1; funext r; rw [pOK, hb, Bool.false_or, Bool.and_assoc]

theorem Qt_bitsOf (pq : List (List (Nat × Nat))) (l : List Nat)
    (hQ : ∀ k c, k < 7 → 1 ≤ c → c ≤ bgsCap k → pqQ pq k c = bitsOf l (fun r => decide (digNat r k = c)))
    (t : Fin 7 → Nat) (ht : ∀ k, gv t k ≤ bgsCap k) :
    ∀ (n k : Nat) (p : Nat → Bool), Qt pq n k (bitsOf l p) t = bitsOf l (fun r => p r && qOK n k t r)
  | 0, k, p => by
    rw [Qt]; congr 1; funext r; rw [qOK, Bool.and_true]
  | n + 1, k, p => by
    rw [Qt, stepE]
    by_cases h0 : gv t k = 0
    · rw [if_pos h0, Qt_bitsOf pq l hQ t ht n (k + 1) p]
      congr 1; funext r; rw [qOK, h0]; simp
    · have hk7 : k < 7 := by
        by_contra hk; exact h0 (by simp [gv, show ¬ k < 7 by omega])
      have hb : (gv t k == 0) = false := by simp [h0]
      rw [if_neg h0, hQ k (gv t k) hk7 (by omega) (ht k), bitsOf_land, Qt_bitsOf pq l hQ t ht n (k + 1)]
      congr 1; funext r; rw [qOK, hb, Bool.false_or, Bool.and_assoc]

theorem Dt_eq_sum (pq : List (List (Nat × Nat))) : ∀ (n k Am : Nat) (t : Fin 7 → Nat),
    Dt pq n k Am t = ∑ j ∈ Finset.range n,
      (if gv t (k + j) = 0 ∧ k + j < 6 then 2 ^ (5 - (k + j)) * pop (Pt pq j k Am t) else 0)
  | 0, _, _, _ => by simp [Dt]
  | n + 1, k, Am, t => by
    rw [Dt, Dt_eq_sum pq n (k + 1), Finset.sum_range_succ', add_comm]
    congr 1
    all_goals first
      | (apply Finset.sum_congr rfl; intro j _; rw [show k + 1 + j = k + (j + 1) by omega]; rfl)
      | simp [Pt]

private theorem pop_keptList (p : Nat → Bool) : pop (bitsOf keptList p) = keptList.countP p :=
  pop_bitsOf keptList p (by rw [keptList_length]; decide)

private theorem countP_pOK (t : Fin 7 → Nat) (j : Nat) (hj : j ≤ 7) :
    keptList.countP (pOK j 0 t) = Agrp (gTrunc t j) := by
  unfold Agrp
  rw [← card_keptRanks_filter]
  apply congrArg Finset.card; apply Finset.filter_congr; intro x _
  rw [pOK_iff]
  constructor
  · intro h i hi
    have hij : i.val < j := by by_contra hn; exact hi (by simp [gTrunc, hn])
    have hgv : gv t i.val = t i := by simp [gv, i.isLt]
    rcases h i.val hij with h1 | h1
    · simp only [Nat.zero_add, hgv] at h1; exact absurd (by simp [gTrunc, hij, h1]) hi
    · simp only [Nat.zero_add, hgv, digNat_fin] at h1; simpa [gTrunc, hij] using h1
  · intro h j' hj'
    have hj7 : j' < 7 := by omega
    have hgv : gv t j' = t ⟨j', hj7⟩ := by simp [gv, hj7]
    simp only [Nat.zero_add, hgv]
    by_cases ht0 : t ⟨j', hj7⟩ = 0
    · exact Or.inl ht0
    · right
      have := h ⟨j', hj7⟩ (by simp [gTrunc, hj', ht0])
      have hd : digNat x.val j' = (bgsUnrank x ⟨j', hj7⟩).val := digNat_fin x ⟨j', hj7⟩
      rw [hd]; simpa [gTrunc, hj'] using this

private theorem countP_qOK (t : Fin 7 → Nat) : keptList.countP (qOK 7 0 t) = Mgrp t := by
  unfold Mgrp
  rw [← card_keptRanks_filter]
  apply congrArg Finset.card; apply Finset.filter_congr; intro x _
  rw [qOK_iff]
  constructor
  · intro h i hi
    have hgv : gv t i.val = t i := by simp [gv, i.isLt]
    rcases h i.val i.isLt with h1 | h1
    · simp only [Nat.zero_add, hgv] at h1; exact absurd h1 hi
    · simp only [Nat.zero_add, hgv, digNat_fin] at h1; exact h1
  · intro h j' hj'
    have hgv : gv t j' = t ⟨j', hj'⟩ := by simp [gv, hj']
    simp only [Nat.zero_add, hgv]
    by_cases ht0 : t ⟨j', hj'⟩ = 0
    · exact Or.inl ht0
    · right
      have := h ⟨j', hj'⟩ ht0
      rw [← digNat_fin] at this; exact this

private theorem gTrunc_seven (t : Fin 7 → Nat) : gTrunc t 7 = t := by
  funext i; simp [gTrunc, i.isLt]

theorem nzc_eq_sum : ∀ (n k : Nat) (t : Fin 7 → Nat),
    nzc n k t = ∑ j ∈ Finset.range n, (if gv t (k + j) = 0 then 0 else 1)
  | 0, _, _ => rfl
  | n + 1, k, t => by
    rw [nzc, nzc_eq_sum n (k + 1), Finset.sum_range_succ', add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _; rw [show k + 1 + j = k + (j + 1) by omega]

private theorem nzc_seven (t : Fin 7 → Nat) : nzc 7 0 t = (gSupp t).card := by
  rw [nzc_eq_sum, gSupp, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun j => if gv t (0 + j) = 0 then 0 else 1) 7]
  apply Finset.sum_congr rfl; intro i _
  have : gv t (0 + i.val) = t i := by simp [gv, i.isLt]
  rw [this]; by_cases h : t i = 0 <;> simp [h]

private theorem Tset_zero : Tset 0 = gGrid := by
  unfold Tset gGrid; simp

theorem gSum_eq_specSum {tb : BTab} (hv : tb.Valid) (m v : Nat) :
    gSum m v = specSum (mkPQ tb) 7 0 tb.ones tb.ones 0 1 m v := by
  unfold gSum specSum
  rw [Tset_zero]
  apply Finset.sum_congr rfl; intro t ht
  have hcap : ∀ k, gv t k ≤ bgsCap k := gv_le_cap t ht
  unfold term
  have hP := fun k c hk h1 h2 => pqP_mkPQ (tb := tb) hv (k := k) (c := c) hk h1 h2
  have hQ := fun k c hk h1 h2 => pqQ_mkPQ (tb := tb) hv (k := k) (c := c) hk h1 h2
  rw [hv.1, Pt_bitsOf _ _ hP t hcap, Qt_bitsOf _ _ hQ t hcap, Dt_eq_sum, nzc_seven]
  simp only [Bool.true_and, pop_keptList, Nat.zero_add, one_mul]
  rw [countP_qOK, countP_pOK t 7 le_rfl, gTrunc_seven]
  have hR : Dgrp t = ∑ j ∈ Finset.range 6, (if gv t j ≠ 0 then 0 else 2 ^ (5 - j) * Agrp (gTrunc t j)) := by
    unfold Dgrp
    rw [← Fin.sum_univ_eq_sum_range (fun j => if gv t j ≠ 0 then 0 else 2 ^ (5 - j) * Agrp (gTrunc t j)) 6]
    apply Finset.sum_congr rfl; intro j _
    simp [gv, show j.val < 7 by omega]
  have hD : (∑ j ∈ Finset.range 7, (if gv t j = 0 ∧ j < 6 then
      2 ^ (5 - j) * pop (Pt (mkPQ tb) j 0 (bitsOf keptList fun _ => true) t) else 0)) = Dgrp t := by
    rw [hR, Finset.sum_range_succ]
    simp only [show ¬ ((6 : Nat) < 6) by decide, and_false, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl; intro j hj
    have hj6 : j < 6 := Finset.mem_range.mp hj
    rw [Pt_bitsOf _ _ hP t hcap, pop_keptList]
    simp only [Bool.true_and]
    rw [countP_pOK t j (by omega)]
    by_cases h0 : gv t j = 0 <;> simp [h0, hj6]
  rw [hD]

/-! ### 8. Two-level slicing of the top-level grouped sum -/

theorem specSum_top_split (pq : List (List (Nat × Nat))) (O : Nat) (m v : Nat) :
    specSum pq 7 0 O O 0 1 m v =
      ∑ c0 ∈ Finset.range (bgsCap 0 + 1), ∑ c1 ∈ Finset.range (bgsCap 1 + 1),
        specSum pq 5 2 (stepA pq 1 c1 (stepA pq 0 c0 O)) (stepE pq 1 c1 (stepE pq 0 c0 O))
          (stepD 1 c1 (stepA pq 0 c0 O) (stepD 0 c0 O 0)) (stepS c1 (stepS c0 1)) m v := by
  rw [specSum_step pq 6 0 _ _ _ _ _ _ (by decide)]
  apply Finset.sum_congr rfl; intro c0 _
  rw [specSum_step pq 5 1 _ _ _ _ _ _ (by decide)]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
