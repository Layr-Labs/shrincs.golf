import ShrincsGolfCandidate.Wct5.WctTripleCountsOdd
import ShrincsGolfCandidate.Wct5.WctTripleCountsEven
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-! Exact dominated-triple cardinality for the radix-20, weight-28 WCT codebook. -/

namespace ShrincsGolfCandidate.Wct5.WctTriples

attribute [-instance] FinEnum.instFintype

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

private theorem expandEmpty (k : Nat) (hk : k ≤ 3) :
    EVal (k + 1) = sumRangeFrom (fun c => slice (k + 1) [c]) 1 19 := by
  unfold EVal slice
  dsimp only [List.foldl_nil, List.foldl_cons, List.sum_nil, List.sum_cons, List.length_nil,
    List.length_cons, Nat.sub_zero, Nat.add_zero, Nat.succ_sub_succ_eq_sub]
  conv_lhs => unfold sumEFast
  have h : ¬ WCT_VC > 19 * (k + 1 + (5 - (k + 1))) := by unfold WCT_VC; omega
  simp only [h, ↓reduceIte, show min 19 WCT_VC = 19 by decide,
    show k + 1 - (0 + 1) = k by omega]

private theorem sumNineteen (f : Nat → Nat) : sumRangeFrom f 1 19 = f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (0))))))))))))))))))) := rfl

private theorem sumCounts3 (f : Nat → Nat)
    (h1 : f 1 = 2554864652)
    (h2 : f 2 = 8185590275)
    (h3 : f 3 = 14516802980)
    (h4 : f 4 = 20005087832)
    (h5 : f 5 = 23815099232)
    (h6 : f 6 = 25666438018)
    (h7 : f 7 = 25670173068)
    (h8 : f 8 = 24172564024)
    (h9 : f 9 = 21621308772)
    (h10 : f 10 = 18466603921)
    (h11 : f 11 = 15105609648)
    (h12 : f 12 = 11855518128)
    (h13 : f 13 = 8930599120)
    (h14 : f 14 = 6450939532)
    (h15 : f 15 = 4459023552)
    (h16 : f 16 = 2939591616)
    (h17 : f 17 = 1839526364)
    (h18 : f 18 = 1085607627)
    (h19 : f 19 = 598874380)
    : sumRangeFrom f 1 19 = 237939822741 := by
  rw [sumNineteen, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

private theorem eval_E3 : EVal 3 = 237939822741 :=
  (expandEmpty 2 (by decide)).trans
    (sumCounts3 (fun c => slice 3 [c])
      count3_1 count3_2 count3_3 count3_4 count3_5 count3_6 count3_7 count3_8 count3_9 count3_10 count3_11 count3_12 count3_13 count3_14 count3_15 count3_16 count3_17 count3_18 count3_19)

private theorem sumCounts4 (f : Nat → Nat)
    (h1 : f 1 = 90295474)
    (h2 : f 2 = 267089110)
    (h3 : f 3 = 437699934)
    (h4 : f 4 = 557625868)
    (h5 : f 5 = 613484128)
    (h6 : f 6 = 610064127)
    (h7 : f 7 = 561114904)
    (h8 : f 8 = 483252448)
    (h9 : f 9 = 392260650)
    (h10 : f 10 = 301075192)
    (h11 : f 11 = 218885470)
    (h12 : f 12 = 150990720)
    (h13 : f 13 = 98833429)
    (h14 : f 14 = 61310790)
    (h15 : f 15 = 35958300)
    (h16 : f 16 = 19864728)
    (h17 : f 17 = 10279724)
    (h18 : f 18 = 4939818)
    (h19 : f 19 = 2173538)
    : sumRangeFrom f 1 19 = 4917198352 := by
  rw [sumNineteen, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

private theorem eval_E4 : EVal 4 = 4917198352 :=
  (expandEmpty 3 (by decide)).trans
    (sumCounts4 (fun c => slice 4 [c])
      count4_1 count4_2 count4_3 count4_4 count4_5 count4_6 count4_7 count4_8 count4_9 count4_10 count4_11 count4_12 count4_13 count4_14 count4_15 count4_16 count4_17 count4_18 count4_19)

/-! ### Prefix-Constrained Counts and Specification of `sumEFast` -/

def prefixCount : (k : Nat) → (Fin k → Fin 20) → Nat → Nat
  | 0, _, a => if a = 0 then 1 else 0
  | k + 1, cs, a => convSpec (cs (Fin.last k)).val (prefixCount k (fun i => cs i.castSucc)) a

theorem card_prefix_eq : ∀ (k : Nat) (cs : Fin k → Fin 20) (a : Nat),
    (Finset.univ.filter fun u : Fin k → Fin 20 =>
      (∀ i : Fin k, (u i).val < (cs i).val) ∧ ∑ i : Fin k, (u i).val = a).card =
      prefixCount k cs a := by
  intro k
  induction k with
  | zero =>
    intro cs a
    cases a <;> simp [prefixCount]
  | succ k ih =>
    intro cs a
    simp only [prefixCount, convSpec]
    let lastVal : (Fin (k + 1) → Fin 20) → Nat := fun u => (u (Fin.last k)).val
    have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin (k + 1) → Fin 20 =>
        (∀ i : Fin (k + 1), (u i).val < (cs i).val) ∧ ∑ i : Fin (k + 1), (u i).val = a),
        lastVal u ∈ Finset.range (cs (Fin.last k)).val := by
      intro u hu
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hu).2.1 (Fin.last k))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdc : d < (cs (Fin.last k)).val := Finset.mem_range.mp hd
    have hd12 : d < 20 := lt_trans hdc (cs (Fin.last k)).isLt
    by_cases hda : d ≤ a
    · simp only [hda, ↓reduceIte, ← ih (fun i => cs i.castSucc) (a - d)]
      apply Finset.card_bij (fun (u : Fin (k + 1) → Fin 20) _ => fun i : Fin k => u i.castSucc)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastVal] at hu ⊢
        rw [Fin.sum_univ_castSucc] at hu
        exact ⟨fun i => hu.1.1 i.castSucc, by omega⟩
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastVal] at hu1 hu2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hu1.2.trans hu2.2.symm)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Fin.snoc v ⟨d, hd12⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, lastVal]
          refine ⟨⟨fun i => Fin.lastCases (by simpa using hdc) (fun j => by simpa using hv.1 j) i,
                  by omega⟩, trivial⟩
        · funext j; simp
    · simp only [hda, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hlast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Fin.sum_univ_castSucc] at hu
      change (u (Fin.last k)).val = d at hlast
      omega

theorem prefixCount_zero_of_exists_zero : ∀ (k : Nat) (cs : Fin k → Fin 20) (a : Nat),
    (∃ i : Fin k, (cs i).val = 0) → prefixCount k cs a = 0 := by
  intro k
  induction k with
  | zero => intro cs a ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    intro cs a ⟨i, hi⟩
    simp only [prefixCount, convSpec]
    refine Fin.lastCases ?_ (fun j hj => ?_) i hi
    · intro hlast; simp [hlast]
    · apply Finset.sum_eq_zero; intro d _
      by_cases hda : d ≤ a
      · simp only [hda, ↓reduceIte]; exact ih _ _ ⟨j, hj⟩
      · simp [hda]

def wConstrained (k : Nat) (cs : Fin k → Fin 20) : Nat :=
  ∑ a ∈ Finset.range (WCT_VC + 1), prefixCount k cs a * dpBounded WCT_WC (5 - k) (WCT_VC - a)

theorem card_constrained_wct (k : Nat) (hk : k ≤ 5) (cs : Fin k → Fin 20) :
    (Finset.univ.filter fun u : WctDigits =>
      wctSum u = WCT_VC ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val).card =
      wConstrained k cs := by
  unfold wConstrained
  let preSum : WctDigits → Nat := fun u => ∑ i : Fin k, (u ⟨i.val, by omega⟩).val
  have hsplit : ∀ u : WctDigits,
      wctSum u = preSum u + ∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u
    unfold wctSum preSum
    have h5 : (5 : Nat) = k + (5 - k) := by omega
    let g : Nat → Nat := fun i => if h : i < 5 then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin 5, (u i).val) = ∑ i ∈ Finset.range 5, g i := by
      have h1 : (∑ i : Fin 5, (u i).val) = ∑ i : Fin 5, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < 5 by omega])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (5 - k), g (k + j) := by
      have h1 : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (5 - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < 5 by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (5 - k)]
    rw [hl, hp, hs, ← Finset.sum_range_add, ← h5]
  have hmaps : ∀ u ∈ Finset.univ.filter (fun u : WctDigits =>
      wctSum u = WCT_VC ∧ ∀ i : Fin k, (u ⟨i.val, by omega⟩).val < (cs i).val),
      preSum u ∈ Finset.range (WCT_VC + 1) := by
    intro u hu
    have hsu := (Finset.mem_filter.mp hu).2.1
    have hsp := hsplit u
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  have haLe : a ≤ WCT_VC := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hdp12 : dpBounded WCT_WC (5 - k) (WCT_VC - a) = dpBounded 20 (5 - k) (WCT_VC - a) := rfl
  rw [hdp12, ← card_prefix_eq k cs a, ← card_fin_sum_eq 20 (by decide) (5 - k) (WCT_VC - a),
      ← Finset.card_product]
  apply Finset.card_bij (fun u _ =>
      (fun i : Fin k => u ⟨i.val, by omega⟩, fun j : Fin (5 - k) => u ⟨k + j.val, by omega⟩))
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
    have hsp := hsplit u
    exact ⟨⟨hu.1.2, hu.2⟩, by omega⟩
  · intro u1 _ u2 _ heq
    funext i
    by_cases hlt : i.val < k
    · exact congrFun (congrArg Prod.fst heq) ⟨i.val, hlt⟩
    · have hj : i.val - k < 5 - k := by omega
      have h := congrFun (congrArg Prod.snd heq) ⟨i.val - k, hj⟩
      simpa [show k + (i.val - k) = i.val by omega] using h
  · intro p hp
    rcases p with ⟨u1, u2⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let u : WctDigits := fun i =>
      if h : i.val < k then u1 ⟨i.val, h⟩ else u2 ⟨i.val - k, by omega⟩
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpre : preSum u = a := by
        unfold preSum
        have heq : (∑ i : Fin k, (u ⟨i.val, by omega⟩).val) = ∑ i : Fin k, (u1 i).val :=
          Finset.sum_congr rfl (fun i _ => by simp [u, i.isLt])
        rw [heq]; exact hp.1.2
      have hsuf : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) = WCT_VC - a := by
        have heq : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (5 - k), (u2 j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hp.2
      have hsp := hsplit u
      refine ⟨⟨by omega, fun i => by simp [u, i.isLt]; exact hp.1.1 i⟩, hpre⟩
    · apply Prod.ext
      · funext i; simp [u, i.isLt]
      · funext j; simp [u, show ¬ (k + j.val < k) by omega]

/-- The finite set of all valid WCT digit vectors (`L_c = 5, w_c = 20, sum = 28`, card = 33485). -/
def validWct : Finset WctDigits :=
  Finset.univ.filter fun u : WctDigits => wctSum u = WCT_VC

theorem mem_validWct {u : WctDigits} : u ∈ validWct ↔ wctSum u = WCT_VC := by
  simp [validWct]

/-- Exact triple count with the first `k` coordinates violating dominance (`t1_i < t3_i ∧ t2_i < t3_i`). -/
def ECard (k : Nat) : Nat :=
  ∑ t3 ∈ validWct,
    (validWct.filter fun t1 => ∀ i : Fin 5, i.val < k → (t1 i).val < (t3 i).val).card *
    (validWct.filter fun t2 => ∀ i : Fin 5, i.val < k → (t2 i).val < (t3 i).val).card

theorem ECard_five : ECard 5 = 0 := by
  unfold ECard
  apply Finset.sum_eq_zero; intro t3 ht3
  have h3 : wctSum t3 = WCT_VC := mem_validWct.mp ht3
  have hempty : (validWct.filter fun t1 => ∀ i : Fin 5, i.val < 5 → (t1 i).val < (t3 i).val).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t1 ht1 hlt
    have h1 : wctSum t1 = WCT_VC := mem_validWct.mp ht1
    have hsumLt : ∑ i : Fin 5, (t1 i).val < ∑ i : Fin 5, (t3 i).val :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i i.isLt)) ⟨0, Finset.mem_univ 0, hlt 0 (by decide)⟩
    unfold wctSum at h1 h3
    omega
  rw [hempty, zero_mul]

theorem ECard_eq_sum_prefix (k : Nat) (hk : k ≤ 5) :
    ECard k = ∑ cs : Fin k → Fin 20,
      (if ∑ i : Fin k, (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC (5 - k) (WCT_VC - ∑ i : Fin k, (cs i).val) *
          wConstrained k cs * wConstrained k cs
       else 0) := by
  unfold ECard
  let getPre : WctDigits → (Fin k → Fin 20) := fun t3 i => t3 ⟨i.val, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := getPre) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro cs _
  have htermEq : ∀ t3 ∈ validWct.filter (fun u => getPre u = cs),
      (validWct.filter fun t1 => ∀ i : Fin 5, i.val < k → (t1 i).val < (t3 i).val).card = wConstrained k cs := by
    intro t3 ht3
    have hpre : ∀ i : Fin k, t3 ⟨i.val, by omega⟩ = cs i := fun i => congrFun (Finset.mem_filter.mp ht3).2 i
    rw [← card_constrained_wct k hk cs]
    congr 1; ext t1
    simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i => by rw [← hpre i]; exact hlt ⟨i.val, by omega⟩ i.isLt⟩
    · rintro ⟨h1, hlt⟩; exact ⟨h1, fun i hi => by have := hlt ⟨i.val, hi⟩; rw [← hpre ⟨i.val, hi⟩] at this; exact this⟩
  have hsumConst : (∑ t3 ∈ validWct.filter (fun u => getPre u = cs),
      (validWct.filter fun t1 => ∀ i : Fin 5, i.val < k → (t1 i).val < (t3 i).val).card *
      (validWct.filter fun t2 => ∀ i : Fin 5, i.val < k → (t2 i).val < (t3 i).val).card) =
      (validWct.filter (fun u => getPre u = cs)).card * (wConstrained k cs * wConstrained k cs) := by
    have hcongr : ∀ t3 ∈ validWct.filter (fun u => getPre u = cs),
        (validWct.filter fun t1 => ∀ i : Fin 5, i.val < k → (t1 i).val < (t3 i).val).card *
        (validWct.filter fun t2 => ∀ i : Fin 5, i.val < k → (t2 i).val < (t3 i).val).card =
        wConstrained k cs * wConstrained k cs := fun t3 ht3 => by rw [htermEq t3 ht3]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [hsumConst, ← mul_assoc]
  have hsplit3 : ∀ u : WctDigits, (∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i) →
      wctSum u = (∑ i : Fin k, (cs i).val) + ∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val := by
    intro u hu
    unfold wctSum
    let g : Nat → Nat := fun i => if h : i < 5 then (u ⟨i, h⟩).val else 0
    have hl : (∑ i : Fin 5, (u i).val) = ∑ i ∈ Finset.range 5, g i := by
      have h1 : (∑ i : Fin 5, (u i).val) = ∑ i : Fin 5, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hp : (∑ i : Fin k, (cs i).val) = ∑ i ∈ Finset.range k, g i := by
      have h1 : (∑ i : Fin k, (cs i).val) = ∑ i : Fin k, g i.val :=
        Finset.sum_congr rfl (fun i _ => by simp [g, show i.val < 5 by omega, hu i])
      rw [h1, Fin.sum_univ_eq_sum_range]
    have hs : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) =
        ∑ j ∈ Finset.range (5 - k), g (k + j) := by
      have h1 : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (5 - k), g (k + j.val) :=
        Finset.sum_congr rfl (fun j _ => by simp [g, show k + j.val < 5 by omega])
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (5 - k)]
    have h5 : (5 : Nat) = k + (5 - k) := by omega
    rw [hl, hp, hs, ← Finset.sum_range_add, ← h5]
  by_cases hsum : ∑ i : Fin k, (cs i).val ≤ WCT_VC
  · rw [if_pos hsum]
    congr 2
    have hdp12 : dpBounded WCT_WC (5 - k) (WCT_VC - ∑ i : Fin k, (cs i).val) =
        dpBounded 20 (5 - k) (WCT_VC - ∑ i : Fin k, (cs i).val) := rfl
    rw [hdp12, ← card_fin_sum_eq 20 (by decide) (5 - k) (WCT_VC - ∑ i : Fin k, (cs i).val)]
    apply Finset.card_bij (fun u _ => fun j : Fin (5 - k) => u ⟨k + j.val, by omega⟩)
    · intro u hu
      simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu ⊢
      have hsp := hsplit3 u (fun i => congrFun hu.2 i)
      omega
    · intro u1 hu1 u2 hu2 heq
      simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and, getPre] at hu1 hu2
      funext i
      by_cases hlt : i.val < k
      · exact (congrFun hu1.2 ⟨i.val, hlt⟩).trans (congrFun hu2.2 ⟨i.val, hlt⟩).symm
      · have h := congrFun heq ⟨i.val - k, by omega⟩
        simpa [show k + (i.val - k) = i.val by omega] using h
    · intro suf hsuf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsuf
      let u : WctDigits := fun i => if h : i.val < k then cs ⟨i.val, h⟩ else suf ⟨i.val - k, by omega⟩
      have hpre : ∀ i : Fin k, u ⟨i.val, by omega⟩ = cs i := fun i => by simp [u, i.isLt]
      refine ⟨u, ?_, by funext j; simp [u, show ¬ (k + j.val < k) by omega]⟩
      simp only [validWct, Finset.mem_filter, Finset.mem_univ, true_and, getPre]
      refine ⟨?_, funext hpre⟩
      rw [hsplit3 u hpre]
      have hs : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) = WCT_VC - ∑ i : Fin k, (cs i).val := by
        have heq : (∑ j : Fin (5 - k), (u ⟨k + j.val, by omega⟩).val) = ∑ j : Fin (5 - k), (suf j).val :=
          Finset.sum_congr rfl (fun j _ => by simp [u, show ¬ (k + j.val < k) by omega])
        rw [heq]; exact hsuf
      omega
  · rw [if_neg hsum]
    have hempty : (validWct.filter (fun u => getPre u = cs)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hpre
      have h3 := mem_validWct.mp hu
      have hsp := hsplit3 u (fun i => congrFun hpre i)
      omega
    rw [hempty, zero_mul, zero_mul]

set_option maxHeartbeats 1600000 in
theorem sumEFast_spec (remCoords : Nat) (hrc : remCoords ≤ 5) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin 20) (dist : List Nat),
      kBase + kRem + remCoords = 5 →
      (∑ i : Fin kBase, (csBase i).val) ≤ WCT_VC →
      dist.length = WCT_VC + 1 →
      (∀ s ≤ WCT_VC, dist.getD s 0 = prefixCount kBase csBase s) →
      sumEFast (wctCntFast remCoords) (wctCntFast remCoords).reverse remCoords
          kRem (WCT_VC - ∑ i : Fin kBase, (csBase i).val) dist =
        ∑ csExt : Fin kRem → Fin 20,
          let cs : Fin (kBase + kRem) → Fin 20 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + kRem), (cs i).val ≤ WCT_VC then
            dpBounded WCT_WC remCoords (WCT_VC - ∑ i : Fin (kBase + kRem), (cs i).val) *
              wConstrained (kBase + kRem) cs * wConstrained (kBase + kRem) cs
          else 0 := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase dist htot hsum hlen hdist
    simp only [sumEFast, Nat.add_zero]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 20)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin kBase => if h : i.val < kBase then csBase ⟨i.val, h⟩ else
        (⟨i.val - kBase, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    have hcsSum : (∑ x : Fin kBase, (if h : x.val < kBase then csBase ⟨x.val, h⟩ else
        (⟨x.val - kBase, by omega⟩ : Fin 0).elim0).val) = ∑ i : Fin kBase, (csBase i).val :=
      Finset.sum_congr rfl (fun x _ => by simp [x.isLt])
    rw [hcsSum, if_pos hsum, hcsFun]
    have hdot : dotList dist (wctCntFast remCoords).reverse = wConstrained kBase csBase := by
      rw [dotList_eq_sum _ _ (by rw [hlen, List.length_reverse, wctCntFast_length]), hlen]
      unfold wConstrained
      apply Finset.sum_congr rfl
      intro a ha
      have haLe : a ≤ WCT_VC := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hdist a haLe, getD_reverse_eq _ a (by rw [wctCntFast_length]; omega),
          wctCntFast_length, show WCT_VC + 1 - 1 - a = WCT_VC - a by omega,
          wctCntFast_spec remCoords (WCT_VC - a) (by omega), show 5 - kBase = remCoords by omega]
    rw [hdot, wctCntFast_spec remCoords _ (by omega)]
  | succ kRem ih =>
    intro csBase dist htot hsum hlen hdist
    set remSum := WCT_VC - ∑ i : Fin kBase, (csBase i).val
    unfold sumEFast
    -- Helper: split `csExt : Fin (kRem + 1) → Fin 20` by its first coordinate `c = csExt 0`
    have hsplitExt : ∀ (f : (Fin (kRem + 1) → Fin 20) → Nat),
        (∑ csExt : Fin (kRem + 1) → Fin 20, f csExt) =
          ∑ c : Fin 20, ∑ csTail : Fin kRem → Fin 20, f (Fin.cons c csTail) := by
      intro f
      rw [← Fintype.sum_prod_type']
      let eSplit : (Fin (kRem + 1) → Fin 20) ≃ Fin 20 × (Fin kRem → Fin 20) := {
        toFun := fun g => (g 0, fun j => g j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => Prod.ext (by simp) (by funext j; simp)
      }
      exact Fintype.sum_equiv eSplit _ _ (fun csExt => by
        dsimp only [eSplit, Equiv.coe_fn_mk]
        congr 1; funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp)
    by_cases hgt : remSum > 19 * (kRem + 1 + remCoords)
    · simp only [hgt, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero; intro csExt _
      set cs : Fin (kBase + (kRem + 1)) → Fin 20 := fun i =>
        if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
      change (if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC then
        dpBounded WCT_WC remCoords (WCT_VC - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
          wConstrained (kBase + (kRem + 1)) cs * wConstrained (kBase + (kRem + 1)) cs else 0) = 0
      by_cases hle : ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC
      · rw [if_pos hle]
        have hcsSum : (∑ i : Fin (kBase + (kRem + 1)), (cs i).val) =
            (∑ i : Fin kBase, (csBase i).val) + ∑ j : Fin (kRem + 1), (csExt j).val := by
          let g : Nat → Nat := fun i => if h : i < kBase + (kRem + 1) then (cs ⟨i, h⟩).val else 0
          have h1 : (∑ i : Fin (kBase + (kRem + 1)), (cs i).val) = ∑ i ∈ Finset.range (kBase + (kRem + 1)), g i := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => by simp [g])
          have h2 : (∑ i : Fin kBase, (csBase i).val) = ∑ i ∈ Finset.range kBase, g i := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => by simp [g, cs, i.isLt, show i.val < kBase + (kRem + 1) by omega])
          have h3 : (∑ j : Fin (kRem + 1), (csExt j).val) = ∑ j ∈ Finset.range (kRem + 1), g (kBase + j) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => g (kBase + j))]
            exact Finset.sum_congr rfl (fun j _ => by simp [g, cs, show ¬ (kBase + j.val < kBase) by omega, show kBase + j.val < kBase + (kRem + 1) by omega])
          rw [h1, h2, h3, ← Finset.sum_range_add]
        have hextLe : ∑ j : Fin (kRem + 1), (csExt j).val ≤ 19 * (kRem + 1) := by
          calc ∑ j : Fin (kRem + 1), (csExt j).val
              ≤ ∑ _ : Fin (kRem + 1), 19 := Finset.sum_le_sum (fun j _ => by have := (csExt j).isLt; omega)
            _ = 19 * (kRem + 1) := by simp [Nat.mul_comm]
        rw [dpBounded_eq_zero_of_gt remCoords _ (by omega)]; simp
      · rw [if_neg hle]
    · simp only [hgt, ↓reduceIte, sumRangeFrom_eq_sum]
      rw [hsplitExt]
      -- Split `c : Fin 20` into `c = 0`, `1 ≤ c ≤ min 19 remSum`, and `c > remSum`
      let fc : Fin 20 → Nat := fun c =>
        ∑ csTail : Fin kRem → Fin 20,
          let cs : Fin (kBase + (kRem + 1)) → Fin 20 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons c csTail : Fin (kRem + 1) → Fin 20) ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC then
            dpBounded WCT_WC remCoords (WCT_VC - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
              wConstrained (kBase + (kRem + 1)) cs * wConstrained (kBase + (kRem + 1)) cs
          else 0
      change _ = ∑ c : Fin 20, fc c
      have hfin12 : (∑ c : Fin 20, fc c) = ∑ c ∈ Finset.range 20, if hc : c < 20 then fc ⟨c, hc⟩ else 0 := by
        have h1 : (∑ c : Fin 20, fc c) = ∑ c : Fin 20, if hc : c.val < 20 then fc ⟨c.val, hc⟩ else 0 :=
          Finset.sum_congr rfl (fun c _ => by simp)
        rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < 20 then fc ⟨c, hc⟩ else 0) 20]
      rw [hfin12, Finset.sum_range_succ']
      -- c = 0 contributes 0 because prefixCount = 0
      have hc0 : fc ⟨0, by decide⟩ = 0 := by
        dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        split_ifs
        · have hw0 : wConstrained (kBase + (kRem + 1)) (fun i =>
              if h : i.val < kBase then csBase ⟨i.val, h⟩
              else (Fin.cons (⟨0, by decide⟩ : Fin 20) csTail : Fin (kRem + 1) → Fin 20) ⟨i.val - kBase, by omega⟩) = 0 := by
            unfold wConstrained
            apply Finset.sum_eq_zero; intro a _
            rw [prefixCount_zero_of_exists_zero _ _ a ⟨⟨kBase, by omega⟩, by simp⟩]; simp
          rw [hw0]; simp
        · rfl
      simp only [Nat.zero_lt_succ, ↓reduceDIte, hc0, Nat.add_zero]
      -- Split `range 19` at `min 19 remSum`: terms with `1 + i > remSum` are 0
      have hhiLe : min 19 remSum ≤ 19 := Nat.min_le_left 19 remSum
      conv_rhs => rw [show (19 : Nat) = min 19 remSum + (19 - min 19 remSum) by omega, Finset.sum_range_add]
      have htail0 : (∑ j ∈ Finset.range (19 - min 19 remSum),
          if hc : min 19 remSum + j + 1 < 20 then fc ⟨min 19 remSum + j + 1, hc⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hjLt : j < 19 - min 19 remSum := Finset.mem_range.mp hj
        split_ifs with hc
        · dsimp only [fc]
          apply Finset.sum_eq_zero; intro csTail _
          let cs : Fin (kBase + (kRem + 1)) → Fin 20 := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons (⟨min 19 remSum + j + 1, hc⟩ : Fin 20) csTail : Fin (kRem + 1) → Fin 20) ⟨i.val - kBase, by omega⟩
          have hgtSum : ¬ (∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ WCT_VC) := by
            have hge : (∑ i : Fin kBase, (csBase i).val) + (min 19 remSum + j + 1) ≤
                ∑ i : Fin (kBase + (kRem + 1)), (cs i).val := by
              let S : Finset (Fin (kBase + (kRem + 1))) := Finset.univ.filter (fun i => i.val ≤ kBase)
              have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin (kBase + (kRem + 1)), (cs i).val :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min 19 remSum + j + 1) := by
                have hSk : S = insert ⟨kBase, by omega⟩ (Finset.univ.image (fun i : Fin kBase => ⟨i.val, by omega⟩)) := by
                  ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_image, Fin.ext_iff]
                  constructor
                  · intro hi; by_cases heq : i.val = kBase
                    · exact Or.inl heq
                    · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
                  · rintro (heq | ⟨a, ha⟩)
                    · omega
                    · have := a.isLt; omega
                rw [hSk, Finset.sum_insert (by simp only [Finset.mem_image, Fin.ext_iff]; rintro ⟨a, ha⟩; have := a.isLt; omega)]
                rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by injection h))]
                have h1 : (cs ⟨kBase, by omega⟩).val = min 19 remSum + j + 1 := by simp [cs]
                have h2 : (∑ i : Fin kBase, (cs ⟨i.val, by omega⟩).val) = ∑ i : Fin kBase, (csBase i).val :=
                  Finset.sum_congr rfl (fun i _ => by simp [cs, i.isLt])
                rw [h1, h2, Nat.add_comm]
              omega
            omega
          exact if_neg hgtSum
        · rfl
      rw [htail0, Nat.add_zero]
      -- Match each `i ∈ range (min 19 remSum)` with `c = 1 + i` via IH
      apply Finset.sum_congr rfl
      intro i hi
      have hiLt : i < min 19 remSum := Finset.mem_range.mp hi
      have hc12 : i + 1 < 20 := by omega
      have hcomm : 1 + i = i + 1 := by omega
      rw [dif_pos hc12, hcomm]
      dsimp only [fc]
      let csBase' : Fin (kBase + 1) → Fin 20 := Fin.snoc csBase ⟨i + 1, hc12⟩
      have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp [csBase']
      have hconv := convWin_spec (i + 1) WCT_VC (by omega) dist (prefixCount kBase csBase) hdist
        (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
      have hdist' : ∀ s ≤ WCT_VC, (convWin (i + 1) WCT_VC dist).getD s 0 = prefixCount (kBase + 1) csBase' s := by
        intro s hs
        rw [hconv.2 s hs]
        simp only [prefixCount, csBase', Fin.snoc_last, Fin.snoc_castSucc]
      have hremEq : remSum - (i + 1) = WCT_VC - ∑ x : Fin (kBase + 1), (csBase' x).val := by
        rw [hsumBase']; omega
      rw [hremEq, ih (kBase + 1) csBase' (convWin (i + 1) WCT_VC dist) (by omega) (by omega) hconv.1 hdist']
      apply Finset.sum_congr rfl
      intro csTail _
      have hcast : kBase + 1 + kRem = kBase + (kRem + 1) := by omega
      let cs1 : Fin (kBase + 1 + kRem) → Fin 20 := fun x =>
        if h : x.val < kBase + 1 then csBase' ⟨x.val, h⟩ else csTail ⟨x.val - (kBase + 1), by omega⟩
      let cs2 : Fin (kBase + (kRem + 1)) → Fin 20 := fun x =>
        if h : x.val < kBase then csBase ⟨x.val, h⟩
        else (Fin.cons (⟨i + 1, hc12⟩ : Fin 20) csTail : Fin (kRem + 1) → Fin 20) ⟨x.val - kBase, by omega⟩
      have hcsAgree : ∀ (x : Fin (kBase + 1 + kRem)), cs1 x = cs2 ⟨x.val, by omega⟩ := by
        intro x
        dsimp only [cs1, cs2]
        by_cases h1 : x.val < kBase
        · have h2 : x.val < kBase + 1 := by omega
          simp only [h1, h2, ↓reduceDIte, csBase']
          change (Fin.snoc csBase (⟨i + 1, hc12⟩ : Fin 20) : Fin (kBase + 1) → Fin 20) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
          rw [Fin.snoc_castSucc]
        · by_cases h2 : x.val = kBase
          · have hlt : x.val < kBase + 1 := by omega
            simp only [h1, hlt, ↓reduceDIte, csBase']
            have hlast : (⟨x.val, hlt⟩ : Fin (kBase + 1)) = Fin.last kBase := Fin.ext h2
            have hzero : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = 0 := Fin.ext (by simp; omega)
            rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
          · have hlt : ¬ (x.val < kBase + 1) := by omega
            simp only [h1, hlt, ↓reduceDIte]
            have hsucc : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = Fin.succ ⟨x.val - (kBase + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hsucc, Fin.cons_succ]
      have hsumEq : (∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) = ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val := by
        refine Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by injection h))
          (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => congrArg Fin.val (hcsAgree x))
      have hwEq : wConstrained (kBase + 1 + kRem) cs1 = wConstrained (kBase + (kRem + 1)) cs2 := by
        rw [← card_constrained_wct (kBase + 1 + kRem) (by omega) cs1,
            ← card_constrained_wct (kBase + (kRem + 1)) (by omega) cs2]
        apply congrArg Finset.card
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hs, hlt⟩ <;> refine ⟨hs, fun x => ?_⟩
        · have := hlt ⟨x.val, by omega⟩; rw [hcsAgree ⟨x.val, by omega⟩] at this; exact this
        · have := hlt ⟨x.val, by omega⟩; rw [← hcsAgree x] at this; exact this
      change (if ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val ≤ WCT_VC then
        dpBounded WCT_WC remCoords (WCT_VC - ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) *
          wConstrained (kBase + 1 + kRem) cs1 * wConstrained (kBase + 1 + kRem) cs1 else 0) =
        (if ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val ≤ WCT_VC then
        dpBounded WCT_WC remCoords (WCT_VC - ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val) *
          wConstrained (kBase + (kRem + 1)) cs2 * wConstrained (kBase + (kRem + 1)) cs2 else 0)
      rw [hsumEq, hwEq]

theorem ECard_eq_EVal (k : Nat) (hk : k ≤ 4) : ECard k = EVal k := by
  rw [ECard_eq_sum_prefix k (by omega)]
  unfold EVal
  have hspec := sumEFast_spec (5 - k) (by omega) 0 k Fin.elim0 (1 :: List.replicate WCT_VC 0)
    (by omega) (by simp) (by simp) (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < WCT_VC by omega])
  simp only [Fin.sum_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  have hEq : (fun i : Fin (0 + k) => if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩) =
      (fun i : Fin (0 + k) => cs ⟨i.val, by omega⟩) := by funext i; simp
  have hsum : (∑ i : Fin (0 + k), (if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩).val) =
      ∑ i : Fin k, (cs i).val := by
    have h1 : (∑ i : Fin (0 + k), (if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩).val) =
        ∑ i : Fin (0 + k), (cs ⟨i.val, by omega⟩).val :=
      Finset.sum_congr rfl (fun i _ => by simp)
    rw [h1]
    exact Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin k)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by injection h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  have hw : wConstrained (0 + k) (fun i : Fin (0 + k) => if h : i.val < 0 then Fin.elim0 ⟨i.val, h⟩ else cs ⟨i.val, by omega⟩) =
      wConstrained k cs := by
    rw [hEq, ← card_constrained_wct (0 + k) (by omega), ← card_constrained_wct k (by omega)]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hs, hlt⟩ <;> refine ⟨hs, fun i => ?_⟩
    · exact hlt ⟨i.val, by omega⟩
    · exact hlt ⟨i.val, by omega⟩
  rw [hsum, hw]

/-! ### Inclusion-Exclusion on `Fin 5` → Exact `WCT_TRIPLES` -/

private def badAt (i : Fin 5) (t1 t2 t3 : WctDigits) : Prop :=
  (t1 i).val < (t3 i).val ∧ (t2 i).val < (t3 i).val

private instance (i : Fin 5) (t1 t2 t3 : WctDigits) : Decidable (badAt i t1 t2 t3) := by
  unfold badAt; infer_instance

private theorem ECard_symm (S : Finset (Fin 5)) :
    (∑ t3 ∈ validWct,
      (validWct.filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card *
      (validWct.filter fun t2 => ∀ i ∈ S, (t2 i).val < (t3 i).val).card) = ECard S.card := by
  let T : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => i.val < S.card)
  have hTcard : T.card = S.card := by
    have hle : S.card ≤ 5 := by simpa using Finset.card_le_univ S
    rw [← Finset.card_range S.card]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro n hn; exact ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
  let e1 : {x // x ∈ T} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hTcard])
  let e2 : {x // x ∉ T} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    simpa only [Finset.mem_compl] using (by simp [hTcard] : Fintype.card {x // x ∈ Tᶜ} = Fintype.card {x // x ∈ Sᶜ}))
  let τ : Equiv.Perm (Fin 5) := {
    toFun := fun i => if h : i ∈ T then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
    invFun := fun j => if h : j ∈ S then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
    left_inv := fun i => by
      by_cases h : i ∈ T
      · simp only [h, ↓reduceDIte, (e1 ⟨i, h⟩).2]
        have hEq : (⟨(e1 ⟨i, h⟩).1, (e1 ⟨i, h⟩).2⟩ : {x // x ∈ S}) = e1 ⟨i, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte, (e2 ⟨i, h⟩).2]
        have hEq : (⟨(e2 ⟨i, h⟩).1, (e2 ⟨i, h⟩).2⟩ : {x // x ∉ S}) = e2 ⟨i, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.symm_apply_apply]
    right_inv := fun j => by
      by_cases h : j ∈ S
      · simp only [h, ↓reduceDIte, (e1.symm ⟨j, h⟩).2]
        have hEq : (⟨(e1.symm ⟨j, h⟩).1, (e1.symm ⟨j, h⟩).2⟩ : {x // x ∈ T}) = e1.symm ⟨j, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
      · simp only [h, ↓reduceDIte, (e2.symm ⟨j, h⟩).2]
        have hEq : (⟨(e2.symm ⟨j, h⟩).1, (e2.symm ⟨j, h⟩).2⟩ : {x // x ∉ T}) = e2.symm ⟨j, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
  }
  have hτMem : ∀ i : Fin 5, τ i ∈ S ↔ i.val < S.card := by
    intro i
    by_cases h : i ∈ T
    · have hi : i.val < S.card := (Finset.mem_filter.mp h).2
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e1 ⟨i, h⟩).2, hi]
    · have hi : ¬ (i.val < S.card) := by intro hlt; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e2 ⟨i, h⟩).2, hi]
  have hsumPerm : ∀ (σ : Equiv.Perm (Fin 5)) (u : WctDigits), wctSum (u ∘ σ) = wctSum u := fun σ u =>
    Equiv.sum_comp σ (fun i => (u i).val)
  unfold ECard
  refine Finset.sum_bij (fun t3 _ => t3 ∘ τ)
    (fun t3 ht3 => mem_validWct.mpr (by rw [hsumPerm, mem_validWct.mp ht3]))
    (fun a _ b _ h => by funext j; simpa using congrFun h (τ.symm j))
    (fun t3 ht3 => ⟨t3 ∘ τ.symm, mem_validWct.mpr (by rw [hsumPerm, mem_validWct.mp ht3]), by funext i; simp⟩)
    (fun t3 _ => ?_)
  have hcardEq : (validWct.filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card =
      (validWct.filter fun t1 => ∀ i : Fin 5, i.val < S.card → (t1 i).val < ((t3 ∘ τ) i).val).card := by
    apply Finset.card_bij (fun t1 _ => t1 ∘ τ)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWct] at ht1 ⊢
      exact ⟨by rw [hsumPerm, ht1.1], fun i hi => ht1.2 (τ i) ((hτMem i).mpr hi)⟩
    · intro a _ b _ h; funext j; simpa using congrFun h (τ.symm j)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWct] at ht1
      refine ⟨t1 ∘ τ.symm, ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, mem_validWct]
      refine ⟨by rw [hsumPerm, ht1.1], fun j hj => ?_⟩
      have hlt : (τ.symm j).val < S.card := (hτMem (τ.symm j)).mp (by simpa using hj)
      simpa using ht1.2 (τ.symm j) hlt
  rw [hcardEq]

private theorem ie_prod_indicator (P : Fin 5 → Prop) [DecidablePred P] :
    (if ∀ i : Fin 5, ¬ P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin 5), (-1 : Int) ^ S.card * (if ∀ i ∈ S, P i then (1 : Int) else 0) := by
  have hlhs : (if ∀ i : Fin 5, ¬ P i then (1 : Int) else 0) =
      ∏ i : Fin 5, ((if P i then (-1 : Int) else 0) + 1) := by
    by_cases hall : ∀ i : Fin 5, ¬ P i
    · rw [if_pos hall]
      symm; apply Finset.prod_eq_one; intro i _; simp [hall i]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i0, hi0⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  rw [hlhs, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin 5)).powerset = Finset.univ := by ext S; simp
  rw [hpow]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.prod_const_one, mul_one]
  by_cases hall : ∀ i ∈ S, P i
  · rw [if_pos hall, mul_one]
    have hprod : ∏ i ∈ S, (if P i then (-1 : Int) else 0) = ∏ _ ∈ S, (-1 : Int) :=
      Finset.prod_congr rfl (fun i hi => by simp [hall i hi])
    rw [hprod, Finset.prod_const]
  · rw [if_neg hall, mul_zero]
    push Not at hall
    rcases hall with ⟨i0, hi0S, hnot⟩
    exact Finset.prod_eq_zero hi0S (by simp [hnot])

theorem card_wctDomTriples :
    (∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
      (validWct.filter fun t3 => ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card) =
      WCT_TRIPLES := by
  have hcast : ((∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
      (validWct.filter fun t3 => ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Nat) : Int) =
      (WCT_TRIPLES : Int) := by
    push_cast
    have hinner : ∀ t1 ∈ validWct, ∀ t2 ∈ validWct,
        ((validWct.filter fun t3 => ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int) =
        ∑ t3 ∈ validWct, ∑ S : Finset (Fin 5),
          (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) := by
      intro t1 _ t2 _
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro t3 _
      rw [← ie_prod_indicator (fun i => badAt i t1 t2 t3)]
      have hiff : (∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val) ↔ ∀ i : Fin 5, ¬ badAt i t1 t2 t3 := by
        constructor
        · intro h i ⟨ha, hb⟩; have := h i; omega
        · intro h i; by_contra hgt; exact h i ⟨by omega, by omega⟩
      by_cases hc : ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val
      · rw [if_pos hc, if_pos (hiff.mp hc)]; rfl
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; rfl
    have hsum1 : (∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
        ((validWct.filter fun t3 => ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int)) =
        ∑ t1 ∈ validWct, ∑ t2 ∈ validWct, ∑ t3 ∈ validWct, ∑ S : Finset (Fin 5),
          (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) :=
      Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => hinner t1 ht1 t2 ht2
    rw [hsum1]
    simp_rw [Finset.sum_comm (s := validWct) (t := (Finset.univ : Finset (Finset (Fin 5))))]
    have hsum2 : (∑ S : Finset (Fin 5), ∑ t1 ∈ validWct, ∑ t2 ∈ validWct, ∑ t3 ∈ validWct,
        (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0)) =
        ∑ S : Finset (Fin 5), (-1 : Int) ^ S.card * (ECard S.card : Int) := by
      apply Finset.sum_congr rfl; intro S _
      simp_rw [← Finset.mul_sum]
      apply congrArg ((-1 : Int) ^ S.card * ·)
      rw [← ECard_symm S, Nat.cast_sum]
      rw [Finset.sum_comm (s := validWct) (t := validWct)]
      have hswap : (∑ t2 ∈ validWct, ∑ t1 ∈ validWct, ∑ t3 ∈ validWct,
          if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
          ∑ t3 ∈ validWct, ∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
          if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := by
        calc _ = ∑ t2 ∈ validWct, ∑ t3 ∈ validWct, ∑ t1 ∈ validWct,
                  if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ t3 ∈ validWct, ∑ t2 ∈ validWct, ∑ t1 ∈ validWct,
                  if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap]
      apply Finset.sum_congr rfl; intro t3 _
      have hfac : ∀ t1 t2,
          (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
          (if ∀ i ∈ S, (t1 i).val < (t3 i).val then (1 : Int) else 0) *
          (if ∀ i ∈ S, (t2 i).val < (t3 i).val then (1 : Int) else 0) := by
        intro t1 t2
        by_cases h1 : ∀ i ∈ S, (t1 i).val < (t3 i).val <;>
        by_cases h2 : ∀ i ∈ S, (t2 i).val < (t3 i).val
        · have hb : ∀ i ∈ S, badAt i t1 t2 t3 := fun i hi => ⟨h1 i hi, h2 i hi⟩
          rw [if_pos hb, if_pos h1, if_pos h2]; ring
        · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h2 (fun i hi => (h i hi).2)
          rw [if_neg hn, if_pos h1, if_neg h2]; ring
        · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h1 (fun i hi => (h i hi).1)
          rw [if_neg hn, if_neg h1, if_pos h2]; ring
        · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h1 (fun i hi => (h i hi).1)
          rw [if_neg hn, if_neg h1, if_neg h2]; ring
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, Nat.cast_mul, Finset.card_filter, Nat.cast_sum]
      refine congrArg₂ (· * ·) ?_ ?_ <;> (apply Finset.sum_congr rfl; intro u _; split_ifs <;> rfl)
    rw [hsum2]
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 5))), S.card ∈ Finset.range 6 := fun S _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ k ∈ Finset.range 6,
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 5) => S.card = k),
          (-1 : Int) ^ S.card * (ECard S.card : Int)) =
        (Nat.choose 5 k : Int) * ((-1 : Int) ^ k * (ECard k : Int)) := by
      intro k _
      have hconst : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 5) => S.card = k),
          (-1 : Int) ^ S.card * (ECard S.card : Int)) =
          ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin 5) => S.card = k),
            ((-1 : Int) ^ k * (ECard k : Int)) :=
        Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcardK : (Finset.univ.filter (fun S : Finset (Fin 5) => S.card = k)).card = Nat.choose 5 k := by
        have heq : Finset.univ.filter (fun S : Finset (Fin 5) => S.card = k) =
            Finset.powersetCard k (Finset.univ : Finset (Fin 5)) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcardK]
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [ECard_eq_EVal 0 (by decide), ECard_eq_EVal 1 (by decide), ECard_eq_EVal 2 (by decide),
        ECard_eq_EVal 3 (by decide), ECard_eq_EVal 4 (by decide), ECard_five,
        eval_E0, eval_E1, eval_E2, eval_E3, eval_E4]
    have hc2 : Nat.choose 5 2 = 10 := rfl
    have hc3 : Nat.choose 5 3 = 10 := rfl
    rw [hc2, hc3]
    norm_num [WCT_TRIPLES]
  exact Int.ofNat.inj hcast

theorem card_wctUnrankDomTriples_le :
    (∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
      (Finset.univ.filter fun r3 : Fin WCT_M =>
        ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card) ≤
      WCT_TRIPLES := by
  rw [← card_wctDomTriples]
  have himg : (Finset.univ.image wctUnrank) ⊆ validWct := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact mem_validWct.mpr (wctUnrank_sum r)
  calc
    (∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
        (Finset.univ.filter fun r3 : Fin WCT_M =>
          ∀ i : Fin 5, (wctUnrank r3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card)
      ≤ ∑ r1 : Fin WCT_M, ∑ r2 : Fin WCT_M,
          (validWct.filter fun t3 =>
            ∀ i : Fin 5, (t3 i).val ≤ max (wctUnrank r1 i).val (wctUnrank r2 i).val).card := by
        apply Finset.sum_le_sum; intro r1 _
        apply Finset.sum_le_sum; intro r2 _
        apply Finset.card_le_card_of_injOn wctUnrank
        · intro r3 hr3
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_validWct] at hr3 ⊢
          exact ⟨wctUnrank_sum r3, hr3⟩
        · intro a _ b _ h; exact wctUnrank_inj h
    _ = ∑ t1 ∈ Finset.univ.image wctUnrank, ∑ t2 ∈ Finset.univ.image wctUnrank,
          (validWct.filter fun t3 => ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        rw [Finset.sum_image (fun _ _ _ _ h => wctUnrank_inj h)]
        apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_image (fun _ _ _ _ h => wctUnrank_inj h)]
    _ ≤ ∑ t1 ∈ validWct, ∑ t2 ∈ validWct,
          (validWct.filter fun t3 => ∀ i : Fin 5, (t3 i).val ≤ max (t1 i).val (t2 i).val).card := by
        refine le_trans (Finset.sum_le_sum_of_subset himg) ?_
        apply Finset.sum_le_sum; intro t1 _
        exact Finset.sum_le_sum_of_subset himg

end ShrincsGolfCandidate.Wct5.WctTriples
