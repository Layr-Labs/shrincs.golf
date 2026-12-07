import ShrincsGolfCandidate.M167_2832.OccOwner
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# `M167_2832` Exact Local Inclusion-Exclusion Core (`OccLocal.lean`)

Provides:
1. Polynomial-coefficient counter `Coeff` (`coeff_geom_prod`) and `card_boundedCW` on `ValidCW sh`.
2. Exact surjection inclusion-exclusion `surjCard_eq_ie` and 4-block non-surjection count
   `card_nonSurj_L4` (`pCrossL4DP` for `u ≤ ZC = 25`).
3. Generic 2-population (`jointGames_card`, for round `r = 11` guarded + `lgt`) and 3-population
   (`jointGames3_card`, for rounds `r = 0..10` guardless Model E) inclusion-exclusion theorems.
4. Bitmask bijection `sum_powerset_eq_range_mask` (`n ∈ {3, 4}`) and exact `enumCW` enumeration
   for `shape0` (`402`), `shapeM` (`212`), and `shapeL` (`171`).
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocal

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

/-! ### 1. Packed Generating-Polynomial Coefficient Counter (`Coeff`) -/

namespace Coeff

def base : Nat := 4294967296
def geom (d : Nat) : Nat := ((1 <<< (32 * d)) - 1) / (base - 1)
def coeff (v x : Nat) : Nat := (x >>> (32 * v)) % base

theorem geom_eq_sum (d : Nat) : geom d = ∑ i : Fin d, base ^ i.val := by
  rw [Fin.sum_univ_eq_sum_range, Nat.geomSum_eq (by decide : 2 ≤ base)]
  simp only [geom, Nat.shiftLeft_eq, one_mul, pow_mul]; rfl

theorem coeff_eq (v x : Nat) : coeff v x = x / base ^ v % base := by
  rw [coeff, Nat.shiftRight_eq_div_pow, pow_mul]; rfl

theorem coeff_sum {α : Type*} (s : Finset α) (f : α → Nat) (v : Nat) (hs : s.card < base) :
    coeff v (∑ a ∈ s, base ^ (f a)) = (s.filter fun a => f a = v).card := by
  classical
  let lo := ∑ a ∈ s, if f a < v then base ^ (f a) else 0
  let mid := (s.filter fun a => f a = v).card
  let hi := ∑ a ∈ s, if v < f a then base ^ (f a - (v + 1)) else 0
  have hb : 0 < base := by decide
  have hpow : 0 < base ^ v := Nat.pow_pos hb
  have hlo : lo < base ^ v := by
    cases v with
    | zero => simp [lo]
    | succ v =>
      calc
        lo ≤ ∑ _a ∈ s, base ^ v := by
          apply Finset.sum_le_sum; intro a _
          split_ifs with ha
          · exact Nat.pow_le_pow_right hb (by omega)
          · exact Nat.zero_le _
        _ = s.card * base ^ v := by simp
        _ < base ^ (v + 1) := by
          rw [pow_succ, Nat.mul_comm (base ^ v)]
          exact Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hb)
  have hx : (∑ a ∈ s, base ^ (f a)) = lo + (mid + hi * base) * base ^ v := by
    dsimp only [lo, mid, hi]
    rw [Finset.card_filter]
    simp only [Nat.add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rcases lt_trichotomy (f a) v with h | h | h
    · simp [h, Nat.ne_of_lt h, Nat.not_lt.mpr (Nat.le_of_lt h)]
    · simp [h]
    · have hx' : f a = f a - (v + 1) + (1 + v) := by omega
      conv_lhs => rw [hx', pow_add, pow_add, pow_one]
      simp [h, Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.mul_assoc]
  have hm : mid < base := lt_of_le_of_lt (Finset.card_filter_le _ _) hs
  rw [hx, coeff_eq, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

theorem coeff_geom_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cap : ι → Nat) (v : Nat) (hs : (∏ i, cap i) < base) :
    coeff v (∏ i, geom (cap i)) =
      (Finset.univ.filter (fun a : ∀ i, Fin (cap i) => ∑ i, (a i).val = v)).card := by
  have hx : (∏ i, geom (cap i)) = ∑ a : ∀ i, Fin (cap i), base ^ (∑ i, (a i).val) := by
    simp_rw [geom_eq_sum]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hx, coeff_sum]
  simpa using hs

end Coeff

/-! ### 2. Bounded-Codeword Counting on `ValidCW sh` & Computable Mask Helpers -/

theorem shape0_small : (∏ i : Fin shape0.m, (shape0.caps i + 1)) < Coeff.base := by decide
theorem shapeM_small : (∏ i : Fin shapeM.m, (shapeM.caps i + 1)) < Coeff.base := by decide
theorem shapeL_small : (∏ i : Fin shapeL.m, (shapeL.caps i + 1)) < Coeff.base := by decide

def finsetOfMask {n : Nat} (mask : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => ((mask &&& (1 <<< i.val)) != 0)

def maskOfFinset {n : Nat} (S : Finset (Fin n)) : Nat :=
  ∑ i ∈ S, 1 <<< i.val

theorem mem_finsetOfMask {n : Nat} (mask : Nat) (i : Fin n) :
    i ∈ finsetOfMask (n := n) mask ↔ ((mask &&& (1 <<< i.val)) != 0) = true := by
  simp [finsetOfMask]

private theorem maskOfFinset_finsetOfMask_3 :
    ∀ m : Fin 8, maskOfFinset (finsetOfMask (n := 3) m.val) = m.val := by decide

private theorem maskOfFinset_finsetOfMask_4 :
    ∀ m : Fin 16, maskOfFinset (finsetOfMask (n := 4) m.val) = m.val := by decide

private theorem finsetOfMask_card_eq_pop_3 :
    ∀ m : Fin 8, (finsetOfMask (n := 3) m.val).card =
      (List.range 3).foldl (fun c i => c + ((m.val >>> i) &&& 1)) 0 := by decide

private theorem finsetOfMask_card_eq_pop_4 :
    ∀ m : Fin 16, (finsetOfMask (n := 4) m.val).card =
      (List.range 4).foldl (fun c i => c + ((m.val >>> i) &&& 1)) 0 := by decide

private theorem maskOfFinset_lt_3 (S : Finset (Fin 3)) : maskOfFinset S < 8 := by
  unfold maskOfFinset
  calc ∑ i ∈ S, (1 <<< i.val)
      ≤ ∑ i : Fin 3, (1 <<< i.val) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ < 8 := by decide

private theorem maskOfFinset_lt_4 (S : Finset (Fin 4)) : maskOfFinset S < 16 := by
  unfold maskOfFinset
  calc ∑ i ∈ S, (1 <<< i.val)
      ≤ ∑ i : Fin 4, (1 <<< i.val) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
    _ < 16 := by decide

def sibBlockFinset (l : Fin 16) (d : Fin 4) : Finset (Fin 16) :=
  Finset.univ.filter fun x => inSibBlock d l x

theorem sibBlock_card : ∀ (l : Fin 16) (d : Fin 4), (sibBlockFinset l d).card = 2 ^ (3 - d.val) := by
  decide

section ClassicalLocal
attribute [local instance] Classical.decEq Classical.propDecidable

noncomputable def boundedCW (sh : BgsShape) (r : Fin sh.m → Nat) : Finset (ValidCW sh) :=
  Finset.univ.filter fun w => ∀ i, (w.val i).val < r i

theorem card_boundedCW (sh : BgsShape)
    (hsmall : (∏ i : Fin sh.m, (sh.caps i + 1)) < Coeff.base)
    (r : Fin sh.m → Nat) (hr : ∀ i, r i ≤ sh.caps i + 1) :
    (boundedCW sh r).card = Coeff.coeff sh.E (∏ i : Fin sh.m, Coeff.geom (r i)) := by
  have small : (∏ i : Fin sh.m, r i) < Coeff.base :=
    lt_of_le_of_lt (Finset.prod_le_prod' fun i _ => hr i) hsmall
  rw [Coeff.coeff_geom_prod r sh.E small]
  refine Finset.card_bij
    (fun w hw i => ⟨(w.val i).val, (Finset.mem_filter.mp hw).2 i⟩) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property.2⟩
  · intro w₁ _ w₂ _ heq
    apply Subtype.ext; funext i; apply Fin.ext
    exact congrArg (fun x : Fin (r i) => x.val) (congrFun heq i)
  · intro a ha
    have hsum : ∑ i : Fin sh.m, (a i).val = sh.E := (Finset.mem_filter.mp ha).2
    have hltE (i : Fin sh.m) : (a i).val < sh.E + 1 := by
      have hle : (a i).val ≤ ∑ j : Fin sh.m, (a j).val :=
        Finset.single_le_sum (f := fun j : Fin sh.m => (a j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let w : ValidCW sh :=
      ⟨fun i => ⟨(a i).val, hltE i⟩,
       ⟨fun i => Nat.le_of_lt_succ (lt_of_lt_of_le (a i).isLt (hr i)), hsum⟩⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (a i).isLt⟩, ?_⟩
    funext i; apply Fin.ext; rfl

/-! ### 3. Surjection Inclusion-Exclusion & 4-Block Cross-Owner `pCrossL4DP` -/

private theorem mem_inf_iff {α ι : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    (s : Finset ι) (f : ι → Finset α) (x : α) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, ih]

/-- Number of surjective functions `Fin r → Fin k`. -/
noncomputable def surjCard (r k : Nat) : Nat :=
  (Finset.univ.filter (fun f : Fin r → Fin k => Function.Surjective f)).card

/-- Computable signed inclusion-exclusion formula for `surjCard r k`. -/
def surjIE (r k : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1), (-1 : Int) ^ j * (k.choose j : Int) * (((k - j) ^ r : Nat) : Int)

theorem surjCard_le_pow (r k : Nat) : surjCard r k ≤ k ^ r := by
  calc surjCard r k ≤ (Finset.univ : Finset (Fin r → Fin k)).card := Finset.card_filter_le _ _
    _ = k ^ r := by simp

theorem surjCard_eq_ie (r k : Nat) : (surjCard r k : Int) = surjIE r k := by
  let bad (y : Fin k) : Finset (Fin r → Fin k) := Finset.univ.filter fun f => ∀ i, f i ≠ y
  have hsurj : Finset.univ.filter (fun f : Fin r → Fin k => Function.Surjective f) =
      Finset.univ.inf (fun y : Fin k => (bad y)ᶜ) := by
    ext f
    rw [Finset.mem_filter, mem_inf_iff]
    simp [bad, Function.Surjective]
  unfold surjCard
  rw [hsurj, Finset.inclusion_exclusion_card_inf_compl]
  have hinf (S : Finset (Fin k)) : (S.inf bad).card = (k - S.card) ^ r := by
    have hmem : S.inf bad = Fintype.piFinset (fun _ : Fin r => (Finset.univ \ S)) := by
      ext f
      simp only [mem_inf_iff, bad, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_sdiff]
      constructor
      · intro h i hi; exact h (f i) hi i rfl
      · intro h y hy i hfi; exact h i (hfi ▸ hy)
    rw [hmem, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp_rw [hinf]
  have hpart : (Finset.univ : Finset (Fin k)).powerset =
      (Finset.range (k + 1)).biUnion (fun j => (Finset.univ : Finset (Fin k)).powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · intro _; exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    · intro _; trivial
  rw [hpart, Finset.sum_biUnion]
  · unfold surjIE
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        (-1 : Int) ^ S.card * (((k - S.card) ^ r : Nat) : Int) =
          (-1 : Int) ^ j * (((k - j) ^ r : Nat) : Int) := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

/-- Computable exact surjection count `surjCard r k` via `List.foldl`. -/
def surjNat (r k : Nat) : Nat :=
  ((List.range (k + 1)).foldl (fun (acc : Int) j =>
    let sg : Int := if j % 2 = 1 then -1 else 1
    acc + sg * (k.choose j : Int) * (((k - j) ^ r : Nat) : Int)) 0).toNat

theorem surjNat_eq (r k : Nat) : surjNat r k = surjCard r k := by
  have hfold : ∀ m,
      (List.range m).foldl (fun (acc : Int) j =>
        let sg : Int := if j % 2 = 1 then -1 else 1
        acc + sg * (k.choose j : Int) * (((k - j) ^ r : Nat) : Int)) 0 =
      ∑ j ∈ Finset.range m, (-1 : Int) ^ j * (k.choose j : Int) * (((k - j) ^ r : Nat) : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]
      dsimp only
      have hsg : (if m % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ m := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · simp [← two_mul, pow_mul]
        · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]
      rw [hsg]
  unfold surjNat
  rw [hfold (k + 1)]
  change (surjIE r k).toNat = surjCard r k
  rw [← surjCard_eq_ie, Int.toNat_natCast]

def nonSurjCnt (r k : Nat) : Nat := k ^ r - surjNat r k

theorem nonSurjCnt_eq (r k : Nat) : nonSurjCnt r k = k ^ r - surjCard r k := by
  unfold nonSurjCnt; rw [surjNat_eq]

theorem card_nonSurj_fin (r k : Nat) :
    (Finset.univ.filter (fun f : Fin r → Fin k => ¬ Function.Surjective f)).card = nonSurjCnt r k := by
  rw [nonSurjCnt_eq]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r → Fin k))) (p := fun f => Function.Surjective f)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
  change surjCard r k + _ = k ^ r at htot
  omega

/-- Pure-`List` 4-block non-surjection DP (`k ∈ {8, 4, 2, 1}`) for fast kernel reduction. -/
def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetNat as n

def pCrossStep (k : Nat) (req : Bool) (uMax : Nat) (dp : List Nat) : List Nat :=
  (List.range (uMax + 1)).map fun tot =>
    ((List.range (tot + 1)).map fun r =>
      listGetNat dp (tot - r) * tot.choose r * (if req then nonSurjCnt r k else k ^ r)).sum

def pCrossL4DP (mask uMax : Nat) : List Nat :=
  let dp0 := (List.range (uMax + 1)).map fun r => if r = 0 then 1 else 0
  let dp1 := pCrossStep 8 ((mask &&& 1) != 0) uMax dp0
  let dp2 := pCrossStep 4 ((mask &&& 2) != 0) uMax dp1
  let dp3 := pCrossStep 2 ((mask &&& 4) != 0) uMax dp2
  pCrossStep 1 ((mask &&& 8) != 0) uMax dp3

theorem listGetNat_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetNat ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length), listGetNat (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj
      cases j with
      | zero => rfl
      | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]
  simp

theorem list_sum_map_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-! ### 4. Bitmasks & 4-Block Cross-Owner Bijection (`card_nonSurj_L4`) -/

theorem finsetOfMask_maskOfFinset_3 (S : Finset (Fin 3)) :
    finsetOfMask (n := 3) (maskOfFinset S) = S := by
  have hinj : Function.Injective (fun m : Fin 8 => finsetOfMask (n := 3) m.val) := by
    intro a b h
    have hm := congrArg maskOfFinset h
    rw [maskOfFinset_finsetOfMask_3 a, maskOfFinset_finsetOfMask_3 b] at hm
    exact Fin.ext hm
  have hsurj : Function.Surjective (fun m : Fin 8 => finsetOfMask (n := 3) m.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩ |>.2
  obtain ⟨m, hm⟩ := hsurj S
  rw [← hm, maskOfFinset_finsetOfMask_3 m]

theorem finsetOfMask_maskOfFinset_4 (S : Finset (Fin 4)) :
    finsetOfMask (n := 4) (maskOfFinset S) = S := by
  have hinj : Function.Injective (fun m : Fin 16 => finsetOfMask (n := 4) m.val) := by
    intro a b h
    have hm := congrArg maskOfFinset h
    rw [maskOfFinset_finsetOfMask_4 a, maskOfFinset_finsetOfMask_4 b] at hm
    exact Fin.ext hm
  have hsurj : Function.Surjective (fun m : Fin 16 => finsetOfMask (n := 4) m.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩ |>.2
  obtain ⟨m, hm⟩ := hsurj S
  rw [← hm, maskOfFinset_finsetOfMask_4 m]

theorem sum_powerset_eq_range_mask {α : Type*} [AddCommMonoid α] (n : Nat) (hn : n = 3 ∨ n = 4)
    (f : Finset (Fin n) → α) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S) =
      ∑ mask ∈ Finset.range (1 <<< n), f (finsetOfMask (n := n) mask) := by
  rcases hn with rfl | rfl
  · refine Finset.sum_bij (fun S _ => maskOfFinset S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_range.mpr (maskOfFinset_lt_3 S)
    · intro S₁ _ S₂ _ h
      rw [← finsetOfMask_maskOfFinset_3 S₁, ← finsetOfMask_maskOfFinset_3 S₂, h]
    · intro m hm
      have hm' : m < 8 := Finset.mem_range.mp hm
      exact ⟨finsetOfMask m, Finset.mem_powerset.mpr (Finset.subset_univ _),
        maskOfFinset_finsetOfMask_3 ⟨m, hm'⟩⟩
    · intro S _; rw [finsetOfMask_maskOfFinset_3 S]
  · refine Finset.sum_bij (fun S _ => maskOfFinset S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_range.mpr (maskOfFinset_lt_4 S)
    · intro S₁ _ S₂ _ h
      rw [← finsetOfMask_maskOfFinset_4 S₁, ← finsetOfMask_maskOfFinset_4 S₂, h]
    · intro m hm
      have hm' : m < 16 := Finset.mem_range.mp hm
      exact ⟨finsetOfMask m, Finset.mem_powerset.mpr (Finset.subset_univ _),
        maskOfFinset_finsetOfMask_4 ⟨m, hm'⟩⟩
    · intro S _; rw [finsetOfMask_maskOfFinset_4 S]

theorem finsetOfMask_card_eq_pop (n : Nat) (hn : n = 3 ∨ n = 4) (mask : Nat) (hm : mask < 1 <<< n) :
    (finsetOfMask (n := n) mask).card =
      (List.range n).foldl (fun c i => c + ((mask >>> i) &&& 1)) 0 := by
  rcases hn with rfl | rfl
  · exact finsetOfMask_card_eq_pop_3 ⟨mask, hm⟩
  · exact finsetOfMask_card_eq_pop_4 ⟨mask, hm⟩

theorem maskOfFinset4_bit (S : Finset (Fin 4)) (d : Fin 4) :
    ((maskOfFinset S &&& (1 <<< d.val)) != 0) = decide (d ∈ S) := by
  have h := mem_finsetOfMask (n := 4) (maskOfFinset S) d
  rw [finsetOfMask_maskOfFinset_4 S] at h
  cases hb : ((maskOfFinset S &&& (1 <<< d.val)) != 0)
  · simp only [hb, Bool.false_eq_true, iff_false] at h
    simp [h]
  · simp only [hb, iff_true] at h
    simp [h]

def crossCoversBlock {U : Type*} (l : Fin 16) (f : U → {x : Fin 16 // x ≠ l}) (d : Fin 4) : Prop :=
  ∀ x : Fin 16, inSibBlock d l x → ∃ i : U, (f i).val = x

private theorem card_split_avoid {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (P : (ι → α ⊕ β) → Prop) (reqB : Bool)
    (hP_loc : ∀ f g : ι → α ⊕ β,
      (∀ i, (f i).isLeft = (g i).isLeft) →
      (∀ i a, f i = Sum.inl a ↔ g i = Sum.inl a) → (P f ↔ P g))
    (cP : Nat → Nat)
    (hP_card : ∀ (sA : Finset ι),
      (Finset.univ.filter (fun g : sA → α =>
        ∀ f : ι → α ⊕ β, (∀ i : sA, f i.val = Sum.inl (g i)) → (∀ i, i ∉ sA → (f i).isRight) → P f)).card = cP sA.card)
    (hB_nonempty : Nonempty β) :
    (Finset.univ.filter (fun f : ι → α ⊕ β =>
      P f ∧ (if reqB then ¬ ∀ b : β, ∃ i, f i = Sum.inr b else True))).card =
      ∑ r ∈ Finset.range (Fintype.card ι + 1),
        cP (Fintype.card ι - r) * (Fintype.card ι).choose r *
          (if reqB then nonSurjCnt r (Fintype.card β) else (Fintype.card β) ^ r) := by
  let pred (f : ι → α ⊕ β) : Prop :=
    P f ∧ (if reqB then ¬ ∀ b : β, ∃ i, f i = Sum.inr b else True)
  let part (f : ι → α ⊕ β) : Finset ι := Finset.univ.filter fun i => (f i).isRight
  have hfib := Finset.card_eq_sum_card_fiberwise (f := part)
    (s := Finset.univ.filter pred) (t := (Finset.univ : Finset (Finset ι)))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [hfib]
  obtain ⟨b0⟩ := hB_nonempty
  have hsingle (sB : Finset ι) :
      ((Finset.univ.filter pred).filter (fun f => part f = sB)).card =
        cP (Fintype.card ι - sB.card) *
          (if reqB then nonSurjCnt sB.card (Fintype.card β) else (Fintype.card β) ^ sB.card) := by
    let sA := Finset.univ \ sB
    have hsA_card : sA.card = Fintype.card ι - sB.card := by
      simp [sA, Finset.card_sdiff_of_subset (Finset.subset_univ sB)]
    let setA := Finset.univ.filter (fun g : sA → α =>
      ∀ f : ι → α ⊕ β, (∀ i : sA, f i.val = Sum.inl (g i)) → (∀ i, i ∉ sA → (f i).isRight) → P f)
    let setB := Finset.univ.filter (fun g : sB → β => if reqB then ¬ Function.Surjective g else True)
    have hcardB : setB.card =
        if reqB then nonSurjCnt sB.card (Fintype.card β) else (Fintype.card β) ^ sB.card := by
      have eI : sB ≃ Fin sB.card := Fintype.equivFinOfCardEq (Fintype.card_coe sB)
      have eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
      cases reqB
      · simp [setB]
      · simp only [setB, ↓reduceIte, ← card_nonSurj_fin sB.card (Fintype.card β)]
        refine Finset.card_bij (fun g _ => eB ∘ g ∘ eI.symm) ?_ ?_ ?_
        · intro g hg; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩
          apply (Finset.mem_filter.mp hg).2; intro y
          obtain ⟨j, hj⟩ := hs (eB y); exact ⟨eI.symm j, eB.injective hj⟩
        · intro g₁ _ g₂ _ heq; funext i
          exact eB.injective (by simpa using congrFun heq (eI i))
        · intro h hh; refine ⟨eB.symm ∘ h ∘ eI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩, ?_⟩
          · apply (Finset.mem_filter.mp hh).2; intro y
            obtain ⟨i, hi⟩ := hs (eB.symm y); exact ⟨eI i, by simpa using congrArg eB hi⟩
          · funext j; simp
    rw [← hsA_card, ← hP_card sA, ← hcardB, ← Finset.card_product]
    let merge (gA : sA → α) (gB : sB → β) : ι → α ⊕ β := fun i =>
      if h : i ∈ sB then Sum.inr (gB ⟨i, h⟩)
      else Sum.inl (gA ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
    refine Finset.card_bij (fun p _ => merge p.1 p.2) ?_ ?_ ?_ |>.symm
    · rintro ⟨gA, gB⟩ hmem
      have hgA := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      have hgB := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
      have hpart : part (merge gA gB) = sB := by
        ext i; simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, merge]
        by_cases h : i ∈ sB <;> simp [h]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, hpart⟩
      · exact hgA (merge gA gB)
          (fun i => by have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2; simp [merge, hi])
          (fun i hi => by
            have hib : i ∈ sB := by by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            simp [merge, hib])
      · cases reqB
        · trivial
        · simp only [↓reduceIte] at hgB ⊢
          intro hcov; apply hgB; intro b
          obtain ⟨i, hi⟩ := hcov b
          by_cases hib : i ∈ sB
          · simp only [merge, dif_pos hib, Sum.inr.injEq] at hi; exact ⟨⟨i, hib⟩, hi⟩
          · simp only [merge, dif_neg hib] at hi; cases hi
    · rintro ⟨gA1, gB1⟩ _ ⟨gA2, gB2⟩ _ heq
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2
        have h := congrFun heq i.val
        simp only [merge, dif_neg hi, Sum.inl.injEq] at h; exact h
      · have h := congrFun heq i.val
        simp only [merge, dif_pos i.property, Sum.inr.injEq] at h; exact h
    · intro f hf
      have hpred := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hpart : part f = sB := (Finset.mem_filter.mp hf).2
      have hL (i : sA) : ∃ a, f i.val = Sum.inl a := by
        have hi : i.val ∉ sB := (Finset.mem_sdiff.mp i.property).2
        cases hfi : f i.val with
        | inl a => exact ⟨a, rfl⟩
        | inr b =>
          exfalso; apply hi; rw [← hpart]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfi]⟩
      have hR (i : sB) : ∃ b, f i.val = Sum.inr b := by
        have hi_mem : i.val ∈ part f := by rw [hpart]; exact i.property
        have hi : (f i.val).isRight = true := (Finset.mem_filter.mp hi_mem).2
        cases hfi : f i.val with
        | inl a => simp [hfi] at hi
        | inr b => exact ⟨b, rfl⟩
      let gA : sA → α := fun i => Classical.choose (hL i)
      let gB : sB → β := fun i => Classical.choose (hR i)
      have hmerge : merge gA gB = f := by
        funext i
        by_cases hib : i ∈ sB
        · simp only [merge, dif_pos hib, gB]; exact (Classical.choose_spec (hR ⟨i, hib⟩)).symm
        · simp only [merge, dif_neg hib, gA]
          exact (Classical.choose_spec (hL ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩⟩)).symm
      refine ⟨(gA, gB), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hmerge⟩
      · intro f' hf'L hf'R
        rw [← hP_loc f f']
        · exact hpred.1
        · intro i
          by_cases hib : i ∈ sB
          · have hi_mem : i ∈ part f := by rw [hpart]; exact hib
            have hr1 : (f i).isRight = true := (Finset.mem_filter.mp hi_mem).2
            have hr2 : (f' i).isRight = true := hf'R i (by simp [sA, hib])
            cases h1 : f i <;> cases h2 : f' i <;> simp_all
          · have hiA : i ∈ sA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩
            have h1 : f i = Sum.inl (gA ⟨i, hiA⟩) := Classical.choose_spec (hL ⟨i, hiA⟩)
            have h2 : f' i = Sum.inl (gA ⟨i, hiA⟩) := hf'L ⟨i, hiA⟩
            simp [h1, h2]
        · intro i a
          by_cases hib : i ∈ sB
          · have hi_mem : i ∈ part f := by rw [hpart]; exact hib
            have hr1 : (f i).isRight = true := (Finset.mem_filter.mp hi_mem).2
            have hr2 : (f' i).isRight = true := hf'R i (by simp [sA, hib])
            cases h1 : f i <;> cases h2 : f' i <;> simp_all
          · have hiA : i ∈ sA := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hib⟩
            have h1 : f i = Sum.inl (gA ⟨i, hiA⟩) := Classical.choose_spec (hL ⟨i, hiA⟩)
            have h2 : f' i = Sum.inl (gA ⟨i, hiA⟩) := hf'L ⟨i, hiA⟩
            rw [h1, h2]
      · cases reqB
        · trivial
        · simp only [↓reduceIte] at hpred ⊢
          intro hsurj; apply hpred.2; intro b
          obtain ⟨i, hi⟩ := hsurj b
          exact ⟨i.val, by rw [← hmerge]; simp [merge, dif_pos i.property, hi]⟩
  simp_rw [hsingle]
  have hpartU : (Finset.univ : Finset (Finset ι)) =
      (Finset.range (Fintype.card ι + 1)).biUnion (fun r => (Finset.univ : Finset ι).powersetCard r) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s), rfl⟩
  rw [hpartU, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ s ∈ (Finset.univ : Finset ι).powersetCard r,
        cP (Fintype.card ι - s.card) * (if reqB then nonSurjCnt s.card (Fintype.card β) else (Fintype.card β) ^ s.card) =
          cP (Fintype.card ι - r) * (if reqB then nonSurjCnt r (Fintype.card β) else (Fintype.card β) ^ r) := by
      intro s hs; rw [(Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
    ring
  · intro i _ j _ hij
    change Disjoint _ _; rw [Finset.disjoint_left]; intro s hsi hsj
    exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

open Classical in
/-- Exact cardinality of cross-owner leaf tuples failing to surject on every `d ∈ S` equals `pCrossL4DP`. -/
theorem card_nonSurj_L4.{u} {U : Type u} [Fintype U] (l : Fin 16)
    (S : Finset (Fin 4)) (uMax : Nat) (hu : Fintype.card U ≤ uMax) :
    (Finset.univ.filter (fun f : U → {x : Fin 16 // x ≠ l} => ∀ d ∈ S, ¬ crossCoversBlock l f d)).card =
      listGetNat (pCrossL4DP (maskOfFinset S) uMax) (Fintype.card U) := by
  let r0 := ((maskOfFinset S &&& 1) != 0)
  let r1 := ((maskOfFinset S &&& 2) != 0)
  let r2 := ((maskOfFinset S &&& 4) != 0)
  let r3 := ((maskOfFinset S &&& 8) != 0)
  let dp0 := (List.range (uMax + 1)).map fun r => if r = 0 then 1 else 0
  let dp1 := pCrossStep 8 r0 uMax dp0
  let dp2 := pCrossStep 4 r1 uMax dp1
  let dp3 := pCrossStep 2 r2 uMax dp2
  let dp4 := pCrossStep 1 r3 uMax dp3
  have hstep_dp (k : Nat) (req : Bool) (dp : List Nat) (n : Nat) (hn : n ≤ uMax) :
      listGetNat (pCrossStep k req uMax dp) n =
        ∑ r ∈ Finset.range (n + 1),
          listGetNat dp (n - r) * n.choose r * (if req then nonSurjCnt r k else k ^ r) := by
    unfold pCrossStep
    rw [listGetNat_map_range (uMax + 1) _ (Nat.lt_succ_of_le hn), list_sum_map_range]
  let P1 {ι : Type u} (f : ι → Empty ⊕ Fin 8) : Prop :=
    if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inr b else True
  let P2 {ι : Type u} (f : ι → (Empty ⊕ Fin 8) ⊕ Fin 4) : Prop :=
    (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inr b else True)
  let P3 {ι : Type u} (f : ι → ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) : Prop :=
    (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
    (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r2 then ¬ ∀ b : Fin 2, ∃ i, f i = Sum.inr b else True)
  let P4 {ι : Type u} (f : ι → (((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1) : Prop :=
    (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
    (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
    (if r2 then ¬ ∀ b : Fin 2, ∃ i, f i = Sum.inl (Sum.inr b) else True) ∧
    (if r3 then ¬ ∀ b : Fin 1, ∃ i, f i = Sum.inr b else True)
  have h1 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P1 (ι := ι))).card = listGetNat dp1 (Fintype.card ι) := by
    rw [hstep_dp 8 r0 dp0 _ hn]
    have h := card_split_avoid (ι := ι) (α := Empty) (β := Fin 8) (fun _ => True) r0
      (fun _ _ _ _ => Iff.rfl) (fun n => listGetNat dp0 n)
      (fun sA => by
        have hs : sA.card ≤ uMax := le_trans (Finset.card_le_univ sA) hn
        rw [show listGetNat dp0 sA.card = if sA.card = 0 then 1 else 0 from
          listGetNat_map_range (uMax + 1) _ (Nat.lt_succ_of_le hs)]
        simp only [imp_true_iff, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_empty, Fintype.card_coe]
        cases sA.card <;> simp)
      ⟨0⟩
    simp only [Fintype.card_fin] at h
    rw [← h]; congr 1; ext f; simp [P1]
  have h2 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P2 (ι := ι))).card = listGetNat dp2 (Fintype.card ι) := by
    rw [hstep_dp 4 r1 dp1 _ hn]
    have h := card_split_avoid (ι := ι) (α := Empty ⊕ Fin 8) (β := Fin 4)
      (fun f => if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inr b) else True) r1
      (fun f g _ hinl => by
        cases hr0 : r0
        · exact Iff.rfl
        · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
            obtain ⟨i, hi⟩ := hcov b <;>
              first | exact ⟨i, (hinl i (Sum.inr b)).mp hi⟩ | exact ⟨i, (hinl i (Sum.inr b)).mpr hi⟩)
      (fun n => listGetNat dp1 n)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hn
        rw [← Fintype.card_coe sA, ← h1 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1]
        constructor
        · intro hall; cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hall ⊢; intro hcov
            let f : ι → (Empty ⊕ Fin 8) ⊕ Fin 4 := fun i =>
              if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr 0
            apply hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
            intro b; obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR; cases hr0 : r0
          · trivial
          · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg; intro b
            obtain ⟨i, hi⟩ := hcov b
            by_cases hia : i ∈ sA
            · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
            · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨0⟩
    simpa [P2] using h
  have h3 {ι : Type u} [Fintype ι] (hn : Fintype.card ι ≤ uMax) :
      (Finset.univ.filter (P3 (ι := ι))).card = listGetNat dp3 (Fintype.card ι) := by
    rw [hstep_dp 2 r2 dp2 _ hn]
    have h := card_split_avoid (ι := ι) (α := (Empty ⊕ Fin 8) ⊕ Fin 4) (β := Fin 2)
      (fun f => (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
                (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inr b) else True)) r2
      (fun f g _ hinl => by
        refine and_congr ?_ ?_
        · cases hr0 : r0
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
        · cases hr1 : r1
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩)
      (fun n => listGetNat dp2 n)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hn
        rw [← Fintype.card_coe sA, ← h2 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P2]
        constructor
        · intro hall
          let f : ι → ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2 := fun i =>
            if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr 0
          have hf := hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
          refine ⟨?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hf ⊢; intro hcov; apply hf.1; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR
          refine ⟨?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg.1; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨0⟩
    simpa [P3, and_assoc] using h
  have h4 : (Finset.univ.filter (P4 (ι := U))).card = listGetNat dp4 (Fintype.card U) := by
    rw [hstep_dp 1 r3 dp3 _ hu]
    have h := card_split_avoid (ι := U) (α := ((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) (β := Fin 1)
      (fun f => (if r0 then ¬ ∀ b : Fin 8, ∃ i, f i = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) else True) ∧
                (if r1 then ¬ ∀ b : Fin 4, ∃ i, f i = Sum.inl (Sum.inl (Sum.inr b)) else True) ∧
                (if r2 then ¬ ∀ b : Fin 2, ∃ i, f i = Sum.inl (Sum.inr b) else True)) r3
      (fun f g _ hinl => by
        refine and_congr ?_ (and_congr ?_ ?_)
        · cases hr0 : r0
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
        · cases hr1 : r1
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩
        · cases hr2 : r2
          · exact Iff.rfl
          · simp only [↓reduceIte]; constructor <;> intro h hcov <;> apply h <;> intro b <;>
              obtain ⟨i, hi⟩ := hcov b <;> first | exact ⟨i, (hinl i _).mp hi⟩ | exact ⟨i, (hinl i _).mpr hi⟩)
      (fun n => listGetNat dp3 n)
      (fun sA => by
        have hs : Fintype.card sA ≤ uMax := by rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ sA) hu
        rw [← Fintype.card_coe sA, ← h3 hs]; congr 1; ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P3]
        constructor
        · intro hall
          let f : U → (((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1 := fun i =>
            if hi : i ∈ sA then Sum.inl (g ⟨i, hi⟩) else Sum.inr 0
          have hf := hall f (fun i => by simp [f, i.property]) (fun i hi => by simp [f, hi])
          refine ⟨?_, ?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hf ⊢; intro hcov; apply hf.1; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2.1; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
          · cases hr2 : r2
            · trivial
            · simp only [hr2, ↓reduceIte] at hf ⊢; intro hcov; apply hf.2.2; intro b
              obtain ⟨i, hi⟩ := hcov b; exact ⟨i.val, by simp [f, i.property, hi]⟩
        · intro hg f hfL hfR
          refine ⟨?_, ?_, ?_⟩
          · cases hr0 : r0
            · trivial
            · simp only [hr0, ↓reduceIte] at hg ⊢; intro hcov; apply hg.1; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr
          · cases hr1 : r1
            · trivial
            · simp only [hr1, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2.1; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr
          · cases hr2 : r2
            · trivial
            · simp only [hr2, ↓reduceIte] at hg ⊢; intro hcov; apply hg.2.2; intro b
              obtain ⟨i, hi⟩ := hcov b
              by_cases hia : i ∈ sA
              · rw [hfL ⟨i, hia⟩] at hi; injection hi with hi'; exact ⟨⟨i, hia⟩, hi'⟩
              · have hr := hfR i hia; rw [hi] at hr; cases hr)
      ⟨0⟩
    simpa [P4, and_assoc] using h
  change _ = listGetNat dp4 (Fintype.card U)
  rw [← h4]
  let eq0 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨0, by decide⟩} ≃ Fin 8 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let eq1 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨1, by decide⟩} ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let eq2 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨2, by decide⟩} ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let eq3 : {x : Fin 16 // x ∈ sibBlockFinset l ⟨3, by decide⟩} ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, sibBlock_card]; decide)
  let T := (((Empty ⊕ Fin 8) ⊕ Fin 4) ⊕ Fin 2) ⊕ Fin 1
  let toT (x : {x : Fin 16 // x ≠ l}) : T :=
    if h0 : inSibBlock ⟨0, by decide⟩ l x.val then
      Sum.inl (Sum.inl (Sum.inl (Sum.inr (eq0 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩))))
    else if h1 : inSibBlock ⟨1, by decide⟩ l x.val then
      Sum.inl (Sum.inl (Sum.inr (eq1 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)))
    else if h2 : inSibBlock ⟨2, by decide⟩ l x.val then
      Sum.inl (Sum.inr (eq2 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩))
    else
      have h3 : inSibBlock ⟨3, by decide⟩ l x.val := by
        obtain ⟨d, hd⟩ := inSibBlock_exists_of_ne l x.val x.property
        fin_cases d
        · exact absurd hd h0
        · exact absurd hd h1
        · exact absurd hd h2
        · exact hd
      Sum.inr (eq3 ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩)
  let ofT : T → {x : Fin 16 // x ≠ l}
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl e))) => Empty.elim e
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr a))) =>
        ⟨(eq0.symm a).val, ne_of_inSibBlock ⟨0, by decide⟩ l _ (Finset.mem_filter.mp (eq0.symm a).property).2⟩
    | Sum.inl (Sum.inl (Sum.inr a)) =>
        ⟨(eq1.symm a).val, ne_of_inSibBlock ⟨1, by decide⟩ l _ (Finset.mem_filter.mp (eq1.symm a).property).2⟩
    | Sum.inl (Sum.inr a) =>
        ⟨(eq2.symm a).val, ne_of_inSibBlock ⟨2, by decide⟩ l _ (Finset.mem_filter.mp (eq2.symm a).property).2⟩
    | Sum.inr a =>
        ⟨(eq3.symm a).val, ne_of_inSibBlock ⟨3, by decide⟩ l _ (Finset.mem_filter.mp (eq3.symm a).property).2⟩
  let hT_eq : Equiv {x : Fin 16 // x ≠ l} T :=
    { toFun := toT, invFun := ofT
      left_inv := fun ⟨x, hx⟩ => by dsimp only [toT]; split_ifs <;> simp [ofT]
      right_inv := fun t => by
        rcases t with (((e | a) | a) | a) | a
        · exact Empty.elim e
        · dsimp only [ofT, toT]
          have h0 := (Finset.mem_filter.mp (eq0.symm a).property).2
          rw [dif_pos h0]
          have hsub : (⟨(eq0.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨0, by decide⟩}) = eq0.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h1 := (Finset.mem_filter.mp (eq1.symm a).property).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l (eq1.symm a).val := fun h0 => by
            have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨1, by decide⟩ l _ h0 h1; cases this
          rw [dif_neg hn0, dif_pos h1]
          have hsub : (⟨(eq1.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨1, by decide⟩}) = eq1.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h2 := (Finset.mem_filter.mp (eq2.symm a).property).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l (eq2.symm a).val := fun h0 => by
            have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨2, by decide⟩ l _ h0 h2; cases this
          have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l (eq2.symm a).val := fun h1 => by
            have := inSibBlock_disjoint ⟨1, by decide⟩ ⟨2, by decide⟩ l _ h1 h2; cases this
          rw [dif_neg hn0, dif_neg hn1, dif_pos h2]
          have hsub : (⟨(eq2.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨2, by decide⟩}) = eq2.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
        · dsimp only [ofT, toT]
          have h3 := (Finset.mem_filter.mp (eq3.symm a).property).2
          have hn0 : ¬ inSibBlock ⟨0, by decide⟩ l (eq3.symm a).val := fun h0 => by
            have := inSibBlock_disjoint ⟨0, by decide⟩ ⟨3, by decide⟩ l _ h0 h3; cases this
          have hn1 : ¬ inSibBlock ⟨1, by decide⟩ l (eq3.symm a).val := fun h1 => by
            have := inSibBlock_disjoint ⟨1, by decide⟩ ⟨3, by decide⟩ l _ h1 h3; cases this
          have hn2 : ¬ inSibBlock ⟨2, by decide⟩ l (eq3.symm a).val := fun h2 => by
            have := inSibBlock_disjoint ⟨2, by decide⟩ ⟨3, by decide⟩ l _ h2 h3; cases this
          rw [dif_neg hn0, dif_neg hn1, dif_neg hn2]
          have hsub : (⟨(eq3.symm a).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩ :
              {x : Fin 16 // x ∈ sibBlockFinset l ⟨3, by decide⟩}) = eq3.symm a := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply] }
  have hr0 : r0 = decide ((⟨0, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨0, by decide⟩
  have hr1 : r1 = decide ((⟨1, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨1, by decide⟩
  have hr2 : r2 = decide ((⟨2, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨2, by decide⟩
  have hr3 : r3 = decide ((⟨3, by decide⟩ : Fin 4) ∈ S) := maskOfFinset4_bit S ⟨3, by decide⟩
  have hiff (f : U → {x : Fin 16 // x ≠ l}) :
      (∀ d ∈ S, ¬ crossCoversBlock l f d) ↔ P4 (hT_eq ∘ f) := by
    have hcov0 : crossCoversBlock l f ⟨0, by decide⟩ ↔
        ∀ b : Fin 8, ∃ i, hT_eq (f i) = Sum.inl (Sum.inl (Sum.inl (Sum.inr b))) := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq0.symm b).val (Finset.mem_filter.mp (eq0.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr b)))) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq0 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    have hcov1 : crossCoversBlock l f ⟨1, by decide⟩ ↔
        ∀ b : Fin 4, ∃ i, hT_eq (f i) = Sum.inl (Sum.inl (Sum.inr b)) := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq1.symm b).val (Finset.mem_filter.mp (eq1.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inl (Sum.inl (Sum.inr b))) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    have hcov2 : crossCoversBlock l f ⟨2, by decide⟩ ↔
        ∀ b : Fin 2, ∃ i, hT_eq (f i) = Sum.inl (Sum.inr b) := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq2.symm b).val (Finset.mem_filter.mp (eq2.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inl (Sum.inr b)) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    have hcov3 : crossCoversBlock l f ⟨3, by decide⟩ ↔
        ∀ b : Fin 1, ∃ i, hT_eq (f i) = Sum.inr b := by
      constructor
      · intro hc b
        obtain ⟨i, hi⟩ := hc (eq3.symm b).val (Finset.mem_filter.mp (eq3.symm b).property).2
        refine ⟨i, ?_⟩
        have h1 : f i = hT_eq.symm (Sum.inr b) := Subtype.ext hi
        rw [h1, Equiv.apply_symm_apply]
      · intro hc x hx
        obtain ⟨i, hi⟩ := hc (eq3 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        refine ⟨i, ?_⟩
        have := congrArg (fun t => (hT_eq.symm t).val) hi
        simp only [Equiv.symm_apply_apply] at this
        simpa [hT_eq, ofT] using this
    simp only [P4, Function.comp, hr0, hr1, hr2, hr3, ← hcov0, ← hcov1, ← hcov2, ← hcov3,
      decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs with hs; exact h _ hs)
    · rintro ⟨h0, h1, h2, h3⟩ d hd
      fin_cases d
      · have hd' : (⟨0, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h0; exact h0
      · have hd' : (⟨1, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h1; exact h1
      · have hd' : (⟨2, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h2; exact h2
      · have hd' : (⟨3, by decide⟩ : Fin 4) ∈ S := hd; rw [if_pos hd'] at h3; exact h3
  refine Finset.card_bij (fun f _ => hT_eq ∘ f) ?_ ?_ ?_
  · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff f).mp (Finset.mem_filter.mp hf).2⟩
  · intro f₁ _ f₂ _ heq; funext i; exact hT_eq.injective (congrFun heq i)
  · intro g hg
    refine ⟨hT_eq.symm ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩, by funext i; simp⟩
    have hcomp : hT_eq ∘ (hT_eq.symm ∘ g) = g := by funext i; simp
    rw [hcomp]; exact (Finset.mem_filter.mp hg).2

/-! ### 5. Exact 2-Population & 3-Population Inclusion-Exclusion -/

section GenericIE
variable {K : Type*} [Fintype K] [DecidableEq K]

open Classical in
noncomputable def allMiss {α : Type*} [Fintype α] (p : α → K → Prop) (S : Finset K) : Finset α :=
  Finset.univ.filter fun a => ∀ i ∈ S, ¬ p a i

open Classical in
noncomputable def jointGames (H O A D : Type*) [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    (a : A → K → Prop) (d : D → K → Prop) : Finset ((H → A) × (O → D)) :=
  Finset.univ.filter fun p => ∀ i : K, (∃ h, a (p.1 h) i) ∨ (∃ o, d (p.2 o) i)

theorem jointGames_card (H O A D : Type*) [Fintype H] [Fintype O] [Fintype A] [Fintype D]
    (a : A → K → Prop) (d : D → K → Prop) :
    ((jointGames H O A D a d).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card * (((allMiss a S).card : Int) ^ Fintype.card H * ((allMiss d S).card : Int) ^ Fintype.card O) := by
  classical
  let bad (i : K) : Finset ((H → A) × (O → D)) :=
    Finset.univ.filter fun x => (∀ h, ¬ a (x.1 h) i) ∧ (∀ o, ¬ d (x.2 o) i)
  have hgame : jointGames H O A D a d = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext p
    simp only [jointGames, mem_inf_iff, Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, true_imp_iff]
    constructor <;> intro h i
    · intro hbad; rcases h i with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact hbad.1 x hx
      · exact hbad.2 y hy
    · by_cases hx : ∃ x, a (p.1 x) i
      · exact Or.inl hx
      · push Not at hx; exact Or.inr (by by_contra hy; push Not at hy; exact h i ⟨hx, hy⟩)
  rw [hgame, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl; intro S _
  have groups : S.inf bad = (Fintype.piFinset (fun _ : H => allMiss a S)) ×ˢ
      (Fintype.piFinset (fun _ : O => allMiss d S)) := by
    ext p
    simp only [mem_inf_iff, bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      allMiss, Fintype.mem_piFinset]
    constructor
    · intro h; exact ⟨fun j i hi => (h i hi).1 j, fun j i hi => (h i hi).2 j⟩
    · rintro ⟨x, y⟩ i hi; exact ⟨fun j => x j i hi, fun j => y j i hi⟩
  simp [groups, Finset.card_product, Fintype.card_piFinset]

open Classical in
noncomputable def jointGames3 (H O U A D C : Type*)
    [Fintype H] [Fintype O] [Fintype U] [Fintype A] [Fintype D] [Fintype C]
    (a : A → K → Prop) (d : D → K → Prop) (c : (U → C) → K → Prop) :
    Finset (((H → A) × (O → D)) × (U → C)) :=
  Finset.univ.filter fun p =>
    ∀ i : K, (∃ h, a (p.1.1 h) i) ∨ (∃ o, d (p.1.2 o) i) ∨ c p.2 i

theorem jointGames3_card (H O U A D C : Type*)
    [Fintype H] [Fintype O] [Fintype U] [Fintype A] [Fintype D] [Fintype C]
    (a : A → K → Prop) (d : D → K → Prop) (c : (U → C) → K → Prop) :
    ((jointGames3 H O U A D C a d c).card : Int) =
      ∑ S ∈ (Finset.univ : Finset K).powerset,
        (-1 : Int) ^ S.card *
          (((allMiss a S).card : Int) ^ Fintype.card H *
           ((allMiss d S).card : Int) ^ Fintype.card O *
           ((Finset.univ.filter (fun f : U → C => ∀ i ∈ S, ¬ c f i)).card : Int)) := by
  classical
  let bad (i : K) : Finset (((H → A) × (O → D)) × (U → C)) :=
    Finset.univ.filter fun x => (∀ h, ¬ a (x.1.1 h) i) ∧ (∀ o, ¬ d (x.1.2 o) i) ∧ ¬ c x.2 i
  have hgame : jointGames3 H O U A D C a d c = Finset.univ.inf (fun i => (bad i)ᶜ) := by
    ext p
    simp only [jointGames3, mem_inf_iff, Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, true_imp_iff]
    constructor <;> intro h i
    · intro hbad; rcases h i with ⟨x, hx⟩ | ⟨y, hy⟩ | hz
      · exact hbad.1 x hx
      · exact hbad.2.1 y hy
      · exact hbad.2.2 hz
    · by_cases hx : ∃ x, a (p.1.1 x) i
      · exact Or.inl hx
      · push Not at hx
        by_cases hy : ∃ y, d (p.1.2 y) i
        · exact Or.inr (Or.inl hy)
        · push Not at hy; exact Or.inr (Or.inr (by by_contra hz; exact h i ⟨hx, hy, hz⟩))
  rw [hgame, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl; intro S _
  have groups : S.inf bad =
      ((Fintype.piFinset (fun _ : H => allMiss a S)) ×ˢ (Fintype.piFinset (fun _ : O => allMiss d S))) ×ˢ
      (Finset.univ.filter (fun f : U → C => ∀ i ∈ S, ¬ c f i)) := by
    ext p
    simp only [mem_inf_iff, bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      allMiss, Fintype.mem_piFinset]
    constructor
    · intro h; exact ⟨⟨fun j i hi => (h i hi).1 j, fun j i hi => (h i hi).2.1 j⟩, fun i hi => (h i hi).2.2⟩
    · rintro ⟨⟨x, y⟩, z⟩ i hi; exact ⟨fun j => x j i hi, fun j => y j i hi, z i hi⟩
  simp [groups, Finset.card_product, Fintype.card_piFinset]

end GenericIE

end ClassicalLocal

/-! ### 6. Direct `ValidCW` Enumeration for Fast Kernel Summation (`N0=402`, `Nm=212`, `Nl=171`) -/

def enumCW4 (c0 c1 c2 c3 E : Nat) : List (List Nat) :=
  (List.range (min c0 E + 1)).flatMap fun d0 =>
    (List.range (min c1 (E - d0) + 1)).flatMap fun d1 =>
      (List.range (min c2 (E - d0 - d1) + 1)).flatMap fun d2 =>
        let d3 := E - d0 - d1 - d2
        if d3 ≤ c3 then [[d0, d1, d2, d3]] else []

def enumCW3 (c0 c1 c2 E : Nat) : List (List Nat) :=
  (List.range (min c0 E + 1)).flatMap fun d0 =>
    (List.range (min c1 (E - d0) + 1)).flatMap fun d1 =>
      let d2 := E - d0 - d1
      if d2 ≤ c2 then [[d0, d1, d2]] else []

def enumCW0 : List (List Nat) := enumCW4 7 9 10 10 12
def enumCWM : List (List Nat) := enumCW4 7 8 8 4 10
def enumCWL : List (List Nat) := enumCW3 10 16 20 21

theorem mem_enumCW4_iff (c0 c1 c2 c3 E : Nat) (l : List Nat) :
    l ∈ enumCW4 c0 c1 c2 c3 E ↔
      ∃ d0 d1 d2 d3, l = [d0, d1, d2, d3] ∧ d0 ≤ c0 ∧ d1 ≤ c1 ∧ d2 ≤ c2 ∧ d3 ≤ c3 ∧ d0 + d1 + d2 + d3 = E := by
  unfold enumCW4
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨d0, h0, d1, h1, d2, h2, h3⟩
    split_ifs at h3 with hc3
    · simp only [List.mem_singleton] at h3
      exact ⟨d0, d1, d2, E - d0 - d1 - d2, h3, by omega, by omega, by omega, hc3, by omega⟩
    · simp at h3
  · rintro ⟨d0, d1, d2, d3, rfl, h0, h1, h2, h3, hs⟩
    refine ⟨d0, by omega, d1, by omega, d2, by omega, ?_⟩
    have hd3 : E - d0 - d1 - d2 = d3 := by omega
    rw [hd3, if_pos h3]
    exact List.mem_singleton.mpr rfl

theorem mem_enumCW3_iff (c0 c1 c2 E : Nat) (l : List Nat) :
    l ∈ enumCW3 c0 c1 c2 E ↔
      ∃ d0 d1 d2, l = [d0, d1, d2] ∧ d0 ≤ c0 ∧ d1 ≤ c1 ∧ d2 ≤ c2 ∧ d0 + d1 + d2 = E := by
  unfold enumCW3
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨d0, h0, d1, h1, h2⟩
    split_ifs at h2 with hc2
    · simp only [List.mem_singleton] at h2
      exact ⟨d0, d1, E - d0 - d1, h2, by omega, by omega, hc2, by omega⟩
    · simp at h2
  · rintro ⟨d0, d1, d2, rfl, h0, h1, h2, hs⟩
    refine ⟨d0, by omega, d1, by omega, ?_⟩
    have hd2 : E - d0 - d1 = d2 := by omega
    rw [hd2, if_pos h2]
    exact List.mem_singleton.mpr rfl

theorem enumCW4_nodup (c0 c1 c2 c3 E : Nat) : (enumCW4 c0 c1 c2 c3 E).Nodup := by
  unfold enumCW4
  rw [List.nodup_flatMap]
  refine ⟨fun d0 _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun d1 _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun d2 _ => by dsimp only; split_ifs <;> simp, ?_⟩
      apply List.nodup_range.imp
      intro a b hab l hla hlb
      dsimp only at hla hlb
      split_ifs at hla <;> split_ifs at hlb <;> simp_all
    · apply List.nodup_range.imp
      intro a b hab l hla hlb
      simp only [List.mem_flatMap] at hla hlb
      obtain ⟨_, _, ha⟩ := hla; obtain ⟨_, _, hb⟩ := hlb
      split_ifs at ha <;> split_ifs at hb <;> simp_all
  · apply List.nodup_range.imp
    intro a b hab l hla hlb
    simp only [List.mem_flatMap] at hla hlb
    obtain ⟨_, _, _, _, ha⟩ := hla; obtain ⟨_, _, _, _, hb⟩ := hlb
    split_ifs at ha <;> split_ifs at hb <;> simp_all

theorem enumCW3_nodup (c0 c1 c2 E : Nat) : (enumCW3 c0 c1 c2 E).Nodup := by
  unfold enumCW3
  rw [List.nodup_flatMap]
  refine ⟨fun d0 _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun d1 _ => by dsimp only; split_ifs <;> simp, ?_⟩
    apply List.nodup_range.imp
    intro a b hab l hla hlb
    dsimp only at hla hlb
    split_ifs at hla <;> split_ifs at hlb <;> simp_all
  · apply List.nodup_range.imp
    intro a b hab l hla hlb
    simp only [List.mem_flatMap] at hla hlb
    obtain ⟨_, _, ha⟩ := hla; obtain ⟨_, _, hb⟩ := hlb
    split_ifs at ha <;> split_ifs at hb <;> simp_all

theorem enumCW0_nodup : enumCW0.Nodup := enumCW4_nodup 7 9 10 10 12
theorem enumCWM_nodup : enumCWM.Nodup := enumCW4_nodup 7 8 8 4 10
theorem enumCWL_nodup : enumCWL.Nodup := enumCW3_nodup 10 16 20 21

private abbrev f40 : Fin 4 := ⟨0, by decide⟩
private abbrev f41 : Fin 4 := ⟨1, by decide⟩
private abbrev f42 : Fin 4 := ⟨2, by decide⟩
private abbrev f43 : Fin 4 := ⟨3, by decide⟩
private abbrev f30 : Fin 3 := ⟨0, by decide⟩
private abbrev f31 : Fin 3 := ⟨1, by decide⟩
private abbrev f32 : Fin 3 := ⟨2, by decide⟩

/-- Sum over `ValidCW shape0` equals list sum over `enumCW0`. -/
theorem sum_validCW0_eq_enum {M : Type*} [AddCommMonoid M] (f : List Nat → M) :
    (∑ w : ValidCW shape0, f [(w.val f40).val, (w.val f41).val, (w.val f42).val, (w.val f43).val]) =
      (enumCW0.map f).sum := by
  rw [← List.sum_toFinset _ enumCW0_nodup]
  refine Finset.sum_bij (fun w _ => [(w.val f40).val, (w.val f41).val, (w.val f42).val, (w.val f43).val]) ?_ ?_ ?_ ?_
  · intro w _
    rw [List.mem_toFinset, enumCW0, mem_enumCW4_iff]
    have hc := w.property.1
    have hs : ∑ j : Fin 4, (w.val j).val = 12 := w.property.2
    rw [Fin.sum_univ_four] at hs
    exact ⟨_, _, _, _, rfl, hc f40, hc f41, hc f42, hc f43, hs⟩
  · intro w₁ _ w₂ _ h
    simp only [List.cons.injEq, and_true] at h
    rcases h with ⟨h0, h1, h2, h3⟩
    apply Subtype.ext; funext i; rcases i with ⟨iv, hiv⟩
    change iv < 4 at hiv
    interval_cases iv <;> apply Fin.ext
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro l hl
    rw [List.mem_toFinset, enumCW0, mem_enumCW4_iff] at hl
    obtain ⟨d0, d1, d2, d3, rfl, h0, h1, h2, h3, hs⟩ := hl
    let w : ValidCW shape0 :=
      ⟨![⟨d0, by show d0 < 13; omega⟩, ⟨d1, by show d1 < 13; omega⟩,
         ⟨d2, by show d2 < 13; omega⟩, ⟨d3, by show d3 < 13; omega⟩],
       ⟨fun i => by
          rcases i with ⟨iv, hiv⟩; change iv < 4 at hiv
          interval_cases iv <;> simp [shape0, cap0] <;> omega,
        by show ∑ i : Fin 4, _ = 12; rw [Fin.sum_univ_four]; exact hs⟩⟩
    exact ⟨w, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Sum over `ValidCW shapeM` equals list sum over `enumCWM`. -/
theorem sum_validCWM_eq_enum {M : Type*} [AddCommMonoid M] (f : List Nat → M) :
    (∑ w : ValidCW shapeM, f [(w.val f40).val, (w.val f41).val, (w.val f42).val, (w.val f43).val]) =
      (enumCWM.map f).sum := by
  rw [← List.sum_toFinset _ enumCWM_nodup]
  refine Finset.sum_bij (fun w _ => [(w.val f40).val, (w.val f41).val, (w.val f42).val, (w.val f43).val]) ?_ ?_ ?_ ?_
  · intro w _
    rw [List.mem_toFinset, enumCWM, mem_enumCW4_iff]
    have hc := w.property.1
    have hs : ∑ j : Fin 4, (w.val j).val = 10 := w.property.2
    rw [Fin.sum_univ_four] at hs
    exact ⟨_, _, _, _, rfl, hc f40, hc f41, hc f42, hc f43, hs⟩
  · intro w₁ _ w₂ _ h
    simp only [List.cons.injEq, and_true] at h
    rcases h with ⟨h0, h1, h2, h3⟩
    apply Subtype.ext; funext i; rcases i with ⟨iv, hiv⟩
    change iv < 4 at hiv
    interval_cases iv <;> apply Fin.ext
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro l hl
    rw [List.mem_toFinset, enumCWM, mem_enumCW4_iff] at hl
    obtain ⟨d0, d1, d2, d3, rfl, h0, h1, h2, h3, hs⟩ := hl
    let w : ValidCW shapeM :=
      ⟨![⟨d0, by show d0 < 11; omega⟩, ⟨d1, by show d1 < 11; omega⟩,
         ⟨d2, by show d2 < 11; omega⟩, ⟨d3, by show d3 < 11; omega⟩],
       ⟨fun i => by
          rcases i with ⟨iv, hiv⟩; change iv < 4 at hiv
          interval_cases iv <;> simp [shapeM, capM] <;> omega,
        by show ∑ i : Fin 4, _ = 10; rw [Fin.sum_univ_four]; exact hs⟩⟩
    exact ⟨w, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Sum over `ValidCW shapeL` equals list sum over `enumCWL`. -/
theorem sum_validCWL_eq_enum {M : Type*} [AddCommMonoid M] (f : List Nat → M) :
    (∑ w : ValidCW shapeL, f [(w.val f30).val, (w.val f31).val, (w.val f32).val]) =
      (enumCWL.map f).sum := by
  rw [← List.sum_toFinset _ enumCWL_nodup]
  refine Finset.sum_bij (fun w _ => [(w.val f30).val, (w.val f31).val, (w.val f32).val]) ?_ ?_ ?_ ?_
  · intro w _
    rw [List.mem_toFinset, enumCWL, mem_enumCW3_iff]
    have hc := w.property.1
    have hs : ∑ j : Fin 3, (w.val j).val = 21 := w.property.2
    rw [Fin.sum_univ_three] at hs
    exact ⟨_, _, _, rfl, hc f30, hc f31, hc f32, hs⟩
  · intro w₁ _ w₂ _ h
    simp only [List.cons.injEq, and_true] at h
    rcases h with ⟨h0, h1, h2⟩
    apply Subtype.ext; funext i; rcases i with ⟨iv, hiv⟩
    change iv < 3 at hiv
    interval_cases iv <;> apply Fin.ext
    · exact h0
    · exact h1
    · exact h2
  · intro l hl
    rw [List.mem_toFinset, enumCWL, mem_enumCW3_iff] at hl
    obtain ⟨d0, d1, d2, rfl, h0, h1, h2, hs⟩ := hl
    let w : ValidCW shapeL :=
      ⟨![⟨d0, by show d0 < 22; omega⟩, ⟨d1, by show d1 < 22; omega⟩,
         ⟨d2, by show d2 < 22; omega⟩],
       ⟨fun i => by
          rcases i with ⟨iv, hiv⟩; change iv < 3 at hiv
          interval_cases iv <;> simp [shapeL, capL] <;> omega,
        by show ∑ i : Fin 3, _ = 21; rw [Fin.sum_univ_three]; exact hs⟩⟩
    exact ⟨w, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

end ShrincsGolfCandidate.M167_2832.OccLocal
