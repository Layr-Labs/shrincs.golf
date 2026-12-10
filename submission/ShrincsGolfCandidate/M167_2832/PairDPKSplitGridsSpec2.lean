import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsSpec1

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open ShrincsGolfCandidate.M167_2832.PairDPKSplitData
open ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

section ClassicalKSplitCert
attribute [local instance] Classical.decEq Classical.propDecidable

/-! #### 4d. `sum_max_eq_mobius_comb` & `evalDs2Nat_spec` -/

theorem sum_max_eq_mobius_comb {A : Type*} [Fintype A] (coord : A → Fin 4 → Nat)
    (e : Fin 4 → Nat) (S : Finset (Fin 4))
    (fV1 fO1 fV2 fO2 : A → Nat) (b1 b2 : Bool) (v1 v2 r : Nat) :
    ((∑ w1 : A, ∑ w2 : A,
        if (∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d) then
          (if b2 then 0 else fV1 w1) ^ v1 * (if b1 then 0 else fV2 w2) ^ v2 *
          ((if b2 then 0 else fO1 w1) + (if b1 then 0 else fO2 w2)) ^ r
        else 0 : Nat) : Int) =
    ∑ T ∈ S.powerset, (-1 : Int) ^ T.card *
      ((∑ w1 : A, ∑ w2 : A,
          if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) ∧
             (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then
            (if b2 then 0 else fV1 w1) ^ v1 * (if b1 then 0 else fV2 w2) ^ v2 *
            ((if b2 then 0 else fO1 w1) + (if b1 then 0 else fO2 w2)) ^ r
          else 0 : Nat) : Int) := by
  let g1 (k : Nat) (w1 : A) : Nat := (if b2 then 0 else fV1 w1) ^ v1 * (if b2 then 0 else fO1 w1) ^ k
  let g2 (k : Nat) (w2 : A) : Nat := (if b1 then 0 else fV2 w2) ^ v2 * (if b1 then 0 else fO2 w2) ^ (r - k)
  have hexp (w1 w2 : A) :
      (if b2 then 0 else fV1 w1) ^ v1 * (if b1 then 0 else fV2 w2) ^ v2 *
      ((if b2 then 0 else fO1 w1) + (if b1 then 0 else fO2 w2)) ^ r =
      ∑ k ∈ Finset.range (r + 1), r.choose k * (g1 k w1 * g2 k w2) := by
    rw [add_pow]; simp only [Nat.cast_id, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [g1, g2]; ring
  have hite (P : Prop) [Decidable P] (h : Nat → Nat) :
      (if P then ∑ k ∈ Finset.range (r + 1), h k else 0) =
      ∑ k ∈ Finset.range (r + 1), if P then h k else 0 := by split_ifs <;> simp
  have hlhs : ((∑ w1 : A, ∑ w2 : A,
        if (∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d) then
          (if b2 then 0 else fV1 w1) ^ v1 * (if b1 then 0 else fV2 w2) ^ v2 *
          ((if b2 then 0 else fO1 w1) + (if b1 then 0 else fO2 w2)) ^ r
        else 0 : Nat) : Int) =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : Int) *
        ((∑ w1 : A, ∑ w2 : A, if (∀ d ∈ S, max (coord w1 d) (coord w2 d) = e d) then g1 k w1 * g2 k w2 else 0 : Nat) : Int) := by
    simp_rw [hexp, hite]
    push_cast
    conv_lhs => arg 2; ext w1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w2 _ => ?_
    split_ifs <;> simp
  rw [hlhs]
  simp_rw [sum_max_eq_mobius coord e S]
  have hdist : (∑ k ∈ Finset.range (r + 1), (r.choose k : Int) *
      ∑ T ∈ S.powerset, (-1 : Int) ^ T.card *
        (((∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then g1 k w1 else 0) *
          (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then g2 k w2 else 0) : Nat) : Int)) =
      ∑ k ∈ Finset.range (r + 1), ∑ T ∈ S.powerset, (r.choose k : Int) * ((-1 : Int) ^ T.card *
        (((∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then g1 k w1 else 0) *
          (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then g2 k w2 else 0) : Nat) : Int)) :=
    Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hdist, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hrhs_T : ∑ k ∈ Finset.range (r + 1),
      (r.choose k : Int) * ((-1 : Int) ^ T.card *
        (((∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then g1 k w1 else 0) *
          (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then g2 k w2 else 0) : Nat) : Int)) =
      (-1 : Int) ^ T.card *
        ((∑ w1 : A, ∑ w2 : A,
            if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) ∧
               (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then
              (if b2 then 0 else fV1 w1) ^ v1 * (if b1 then 0 else fV2 w2) ^ v2 *
              ((if b2 then 0 else fO1 w1) + (if b1 then 0 else fO2 w2)) ^ r
            else 0 : Nat) : Int) := by
    have hpull : ∑ k ∈ Finset.range (r + 1),
        (r.choose k : Int) * ((-1 : Int) ^ T.card *
          (((∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then g1 k w1 else 0) *
            (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then g2 k w2 else 0) : Nat) : Int)) =
        (-1 : Int) ^ T.card * ∑ k ∈ Finset.range (r + 1), (r.choose k : Int) *
          (((∑ w1 : A, if (∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)) then g1 k w1 else 0) *
            (∑ w2 : A, if (∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)) then g2 k w2 else 0) : Nat) : Int) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]; congr 1
    simp_rw [hexp, hite]
    push_cast
    conv_rhs => arg 2; ext w1; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w2 _ => ?_
    by_cases h1 : ∀ d ∈ S, coord w1 d < e d + 1 - (if d ∈ T then 1 else 0)
    · by_cases h2 : ∀ d ∈ S, coord w2 d < e d + 1 - (if d ∈ T then 1 else 0)
      · simp only [if_pos h1, if_pos h2, if_pos (And.intro h1 h2)]
      · simp only [if_pos h1, if_neg h2, if_neg (fun h : _ ∧ _ => h2 h.2)]; ring
    · simp only [if_neg h1, if_neg (fun h : _ ∧ _ => h1 h.1)]; ring
  exact hrhs_T

noncomputable def cV2Of (is0 : Bool) (e0 e1 mh : Nat) (w : RankOf is0) : Nat :=
  getGrid4 (pfOf is0) e0 e1
    (if (mh &&& 1) != 0 then cwCoordR w f42 else D2Of is0)
    (if (mh &&& 2) != 0 then cwCoordR w f43 else D3Of is0)

noncomputable def dO2Of (is0 : Bool) (e0 e1 mh : Nat) (w : RankOf is0) : Nat :=
  if (mh &&& 2) != 0 then 0
  else getGrid4 (pfOf is0) e0 e1 (if (mh &&& 1) != 0 then cwCoordR w f42 else D2Of is0) (D3Of is0)

theorem cVSide_ds2_eq (is0 : Bool) (mu mh : Nat) (hmu : mu < 4) (e : Fin 4 → Nat) (w : RankOf is0) :
    cVSide is0 f42 mu mh e w =
      cV2Of is0 (if (mu &&& 1) != 0 then e f40 else D0Of is0)
                (if (mu &&& 2) != 0 then e f41 else D1Of is0) mh w := by
  unfold cVSide cV2Of threshSide capD
  have h1 : (1 : Nat) <<< (2 - 2) = 1 := rfl
  have h2 : (1 : Nat) <<< (3 - 2) = 2 := rfl
  simp [h1, h2]

theorem dOSide_ds2_eq (is0 : Bool) (mu mh : Nat) (hmu : mu < 4) (e : Fin 4 → Nat) (w : RankOf is0) :
    dOSide is0 f42 mu mh e w =
      dO2Of is0 (if (mu &&& 1) != 0 then e f40 else D0Of is0)
                (if (mu &&& 2) != 0 then e f41 else D1Of is0) mh w := by
  unfold dOSide dO2Of threshSide capD
  rw [Fin.sum_univ_four]
  have h1 : (1 : Nat) <<< (2 - 2) = 1 := rfl
  have h2 : (1 : Nat) <<< (3 - 2) = 2 := rfl
  dsimp only [Fin.isValue]
  simp only [show ¬ (2 < 0) by omega, show ¬ (2 < 1) by omega, show ¬ (2 < 2) by omega,
    show (2 : Nat) < 3 by omega, false_and, true_and, ↓reduceIte, Nat.zero_add,
    show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show ¬ (3 < 3) by omega,
    show (3 : Nat) - 3 = 0 from rfl, show (2 : Nat) ^ 0 = 1 from rfl, one_mul, h1, h2]
  by_cases hb2 : (mh &&& 2) = 0 <;> simp [hb2]

theorem c0Shared_ds2_eq (is0 : Bool) (mu : Nat) (hmu : mu < 4) (e : Fin 4 → Nat) :
    c0Shared is0 f42 mu e =
      (if (mu &&& 1) != 0 then 0 else 8 * NOf is0) +
      (if (mu &&& 2) != 0 then 0 else
        4 * getGrid4 (pfOf is0) (if (mu &&& 1) != 0 then e f40 else D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0)) := by
  unfold c0Shared capD
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, show ¬ (2 < 2) by omega,
    show ¬ (3 < 2) by omega, true_and, false_and, ↓reduceIte, Nat.add_zero,
    show ¬ (0 < 0) by omega, show ¬ (1 < 0) by omega, show ¬ (2 < 0) by omega, show ¬ (3 < 0) by omega,
    show (0 : Nat) < 1 by omega, show ¬ (1 < 1) by omega, show ¬ (2 < 1) by omega, show ¬ (3 < 1) by omega,
    show (1 : Nat) <<< 0 = 1 from rfl, show (1 : Nat) <<< 1 = 2 from rfl,
    show (3 : Nat) - 0 = 3 from rfl, show (3 : Nat) - 1 = 2 from rfl,
    show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 2 = 4 from rfl, pfOf_full]
  have h0_iff : (mu &&& 1 = 0) ↔ ((mu &&& 1) != 0) = false := by simp [bne_iff_ne]
  have h1_iff : (mu &&& 2 = 0) ↔ ((mu &&& 2) != 0) = false := by simp [bne_iff_ne]
  simp only [h0_iff, h1_iff]
  cases ((mu &&& 1) != 0) <;> cases ((mu &&& 2) != 0) <;> simp [pfOf_full]

theorem evalDs2SideN_spec (is0 : Bool) (v oMax e0 e1 r0 r1 mh : Nat)
    (he0 : e0 ≤ D0Of is0) (he1 : e1 ≤ D1Of is0) (hr0 : r0 ≤ D0Of is0) (hr1 : r1 ≤ D1Of is0)
    (hmh : mh < 4) :
    let p1 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) e0) e1
    let q1 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1
    let res := evalDs2SideN (D2Of is0) (D3Of is0) v oMax p1 q1 mh
    res.1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1).card ∧
    res.2.length = oMax + 1 ∧
    ∀ k ≤ oMax, PairDPKSplitData.listGetN res.2 k =
      ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then
        cV2Of is0 e0 e1 mh w ^ v * dO2Of is0 e0 e1 mh w ^ k else 0 := by
  dsimp only
  set p1 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) e0) e1
  set q1 := PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1
  have hdims := pfOf_dims is0
  have hp1len : p1.length = D2Of is0 + 1 := hdims.2.2.1 e0 he0 e1 he1
  have hq1len : q1.length = D2Of is0 + 1 := hdims.2.2.1 r0 hr0 r1 hr1
  have hcnt_eq : (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1).card =
      getGrid4 (pfOf is0) r0 r1 (D2Of is0) (D3Of is0) := by
    rw [← card_filter_box_eq_pfOf is0 hr0 hr1 le_rfl le_rfl]
    congr 1; ext w; have h := cwCoordR_lt is0 w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.2.2.1, h.2.2.2, and_true]
  have hcnt_def : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] q1 (D2Of is0)) (D3Of is0) =
      getGrid4 (pfOf is0) r0 r1 (D2Of is0) (D3Of is0) := by
    simp only [q1, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
  unfold evalDs2SideN
  by_cases hcz : getGrid4 (pfOf is0) r0 r1 (D2Of is0) (D3Of is0) = 0
  · have hct : (PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] q1 (D2Of is0)) (D3Of is0) == 0) = true := by
      rw [hcnt_def, hcz]; rfl
    simp only [hct, ↓reduceIte]
    have hemp : (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1) = ∅ :=
      Finset.card_eq_zero.mp (hcnt_eq.trans hcz)
    refine ⟨(hcnt_eq.trans hcz).symm, List.length_replicate, fun k hk => ?_⟩
    rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
    symm; refine Finset.sum_eq_zero fun w _ => ?_
    have hnot : ¬ (cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1) := fun h => by
      have hm : w ∈ Finset.univ.filter (fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hemp] at hm; cases hm
    rw [if_neg hnot]
  · have hcf : (PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] q1 (D2Of is0)) (D3Of is0) == 0) = false := by
      rw [hcnt_def]; exact beq_false_of_ne hcz
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    interval_cases mh
    · -- mh = 0
      simp only [beq_self_eq_true, ↓reduceIte, hcnt_def, hcnt_eq, true_and]
      set cV := getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0)
      have hcV_def : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 (D2Of is0)) (D3Of is0) = cV := by
        simp only [cV, p1, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
      rw [hcV_def]
      have hsum (k : Nat) : (∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then
          cV2Of is0 e0 e1 0 w ^ v * dO2Of is0 e0 e1 0 w ^ k else 0) =
          getGrid4 (pfOf is0) r0 r1 (D2Of is0) (D3Of is0) * cV ^ v * cV ^ k := by
        have hconst : ∀ w : RankOf is0, cV2Of is0 e0 e1 0 w ^ v * dO2Of is0 e0 e1 0 w ^ k = cV ^ v * cV ^ k := by
          intro w; unfold cV2Of dO2Of; simp [cV]
        simp_rw [hconst, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcnt_eq]; ring
      by_cases hwtz : getGrid4 (pfOf is0) r0 r1 (D2Of is0) (D3Of is0) * cV ^ v = 0
      · simp only [hwtz, beq_self_eq_true, ↓reduceIte, List.length_replicate, true_and]
        intro k hk; rw [hsum k, hwtz, Nat.zero_mul, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
      · have hwf : (getGrid4 (pfOf is0) r0 r1 (D2Of is0) (D3Of is0) * cV ^ v == 0) = false := beq_false_of_ne hwtz
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, scalePows_len, true_and]
        intro k hk; rw [scalePows_getN _ _ _ _ hk, hsum k]
    · -- mh = 1
      simp only [show ((1 : Nat) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        hcnt_def, hcnt_eq, true_and]
      have hgo : ∀ (rem : Nat) (hrem : rem ≤ D2Of is0) (acc : List Nat), acc.length = oMax + 1 →
          let idx := D2Of is0 - rem
          let r := evalDs2SideN.goM1 (D3Of is0) v (p1.drop idx) (q1.drop (idx + 1))
            (getGrid4 (pfOf is0) r0 r1 idx (D3Of is0)) acc
          r.length = oMax + 1 ∧
          ∀ k ≤ oMax, PairDPKSplitData.listGetN r k =
            PairDPKSplitData.listGetN acc k +
            ∑ j ∈ Finset.range rem,
              (getGrid4 (pfOf is0) r0 r1 (idx + j + 1) (D3Of is0) -
               getGrid4 (pfOf is0) r0 r1 (idx + j) (D3Of is0)) *
              getGrid4 (pfOf is0) e0 e1 (idx + j) (D3Of is0) ^ v *
              getGrid4 (pfOf is0) e0 e1 (idx + j) (D3Of is0) ^ k := by
        intro rem; induction rem with
        | zero =>
          intro _ acc hacc
          have hqnil : q1.drop (D2Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          dsimp only
          simp only [Nat.sub_zero, hqnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
          unfold evalDs2SideN.goM1; cases p1.drop (D2Of is0) <;> exact ⟨hacc, fun _ _ => rfl⟩
        | succ rem ih =>
          intro hrem acc hacc
          dsimp only
          set idx := D2Of is0 - (rem + 1)
          have hidx_lt : idx < D2Of is0 := by omega
          have hidx1 : idx + 1 = D2Of is0 - rem := by omega
          rw [drop_eq_cons_get [] p1 (k := idx) (by omega),
              drop_eq_cons_get [] q1 (k := idx + 1) (by omega)]
          unfold evalDs2SideN.goM1; dsimp only
          set curQ := getGrid4 (pfOf is0) r0 r1 (idx + 1) (D3Of is0)
          set prevQ := getGrid4 (pfOf is0) r0 r1 idx (D3Of is0)
          set cV := getGrid4 (pfOf is0) e0 e1 idx (D3Of is0)
          have hcurQ : PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] q1 (idx + 1)) (D3Of is0) = curQ := by
            simp only [curQ, q1, getGrid4, getGrid3, splitListGetN_eq]
          have hcV : PairDPKSplitData.listGetN (PairDPLocalGrids.listGet [] p1 idx) (D3Of is0) = cV := by
            simp only [cV, p1, getGrid4, getGrid3, splitListGetN_eq]
          rw [hcurQ, hcV]
          set wt := curQ - prevQ
          set acc' := if wt == 0 then acc else if wt * cV ^ v == 0 then acc else addScalePows (wt * cV ^ v) cV acc
          have hacc'L : acc'.length = oMax + 1 := by dsimp only [acc']; split_ifs <;> simp [addScalePows_len, hacc]
          have hacc'K : ∀ k ≤ oMax, PairDPKSplitData.listGetN acc' k =
              PairDPKSplitData.listGetN acc k + wt * cV ^ v * cV ^ k := by
            intro k hk; dsimp only [acc']
            by_cases h1 : wt = 0
            · simp [h1]
            · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : wt * cV ^ v = 0
              · simp [h2]
              · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
                exact addScalePows_getN _ _ _ (by omega)
          have hih := ih (by omega) acc' hacc'L
          rw [← hidx1] at hih
          refine ⟨hih.1, fun k hk => ?_⟩
          rw [hih.2 k hk, hacc'K k hk, Finset.sum_range_succ']
          have hstep : ∑ j ∈ Finset.range rem,
              (getGrid4 (pfOf is0) r0 r1 (idx + (j + 1) + 1) (D3Of is0) -
               getGrid4 (pfOf is0) r0 r1 (idx + (j + 1)) (D3Of is0)) *
              getGrid4 (pfOf is0) e0 e1 (idx + (j + 1)) (D3Of is0) ^ v *
              getGrid4 (pfOf is0) e0 e1 (idx + (j + 1)) (D3Of is0) ^ k =
              ∑ j ∈ Finset.range rem,
              (getGrid4 (pfOf is0) r0 r1 (idx + 1 + j + 1) (D3Of is0) -
               getGrid4 (pfOf is0) r0 r1 (idx + 1 + j) (D3Of is0)) *
              getGrid4 (pfOf is0) e0 e1 (idx + 1 + j) (D3Of is0) ^ v *
              getGrid4 (pfOf is0) e0 e1 (idx + 1 + j) (D3Of is0) ^ k :=
            Finset.sum_congr rfl fun j _ => by simp only [show idx + (j + 1) = idx + 1 + j by omega]
          rw [hstep]; dsimp only [wt, curQ, prevQ, cV]; simp only [Nat.add_zero]; omega
      have h0 := hgo (D2Of is0) le_rfl (List.replicate (oMax + 1) 0) List.length_replicate
      simp only [Nat.sub_self, List.drop_zero, pfOf_zero2 is0 r0 r1 (D3Of is0) hr0 hr1 le_rfl] at h0
      have htail : q1.drop 1 = q1.tail := by cases q1 <;> rfl
      rw [htail] at h0
      refine ⟨h0.1, fun k hk => ?_⟩
      rw [h0.2 k hk, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega), Nat.zero_add]
      have hpart : (∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then
          cV2Of is0 e0 e1 1 w ^ v * dO2Of is0 e0 e1 1 w ^ k else 0) =
          ∑ e2 ∈ Finset.range (D2Of is0),
            (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2).card *
            getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ v * getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ k := by
        have h1 : ∀ e2 ∈ Finset.range (D2Of is0),
            (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2).card *
            getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ v * getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ k =
            ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2 then
              cV2Of is0 e0 e1 1 w ^ v * dO2Of is0 e0 e1 1 w ^ k else 0 := by
          intro e2 _; rw [← Finset.sum_filter]
          have hcon : ∀ w ∈ Finset.univ.filter (fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2),
              cV2Of is0 e0 e1 1 w ^ v * dO2Of is0 e0 e1 1 w ^ k =
              getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ v * getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ k := by
            intro w hw; have he2 := (Finset.mem_filter.mp hw).2.2.2
            unfold cV2Of dO2Of
            simp only [show (1 &&& 1 != 0) = true from rfl, show (1 &&& 2 != 0) = false from rfl,
              ↓reduceIte, Bool.false_eq_true, he2]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hlt : cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1
        · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR w f42)]
          · rw [if_pos ⟨hlt.1, hlt.2, rfl⟩]
          · intro b _ hne; exact if_neg (fun h => hne h.2.2.symm)
          · intro hmem; exact absurd (Finset.mem_range.mpr (cwCoordR_lt is0 w).2.2.1) hmem
        · rw [if_neg hlt, Finset.sum_eq_zero]; intro b _; exact if_neg (fun h => hlt ⟨h.1, h.2.1⟩)
      rw [hpart]
      refine Finset.sum_congr rfl fun e2 he2 => ?_
      rw [card_slice_e2 is0 hr0 hr1 (Finset.mem_range.mp he2)]; simp only [Nat.zero_add]
    · -- mh = 2
      simp only [show ((2 : Nat) == 0) = false from rfl, show ((2 : Nat) == 1) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hcnt_def, hcnt_eq]
      have hdO0 (w : RankOf is0) : dO2Of is0 e0 e1 2 w = 0 := by unfold dO2Of; simp
      by_cases hv0 : v = 0
      · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_replicate, true_and]
        intro k hk; simp_rw [pow_zero, one_mul, hdO0]
        cases k with
        | zero => simp only [PairDPKSplitData.listGetN, pow_zero, mul_one]; rw [← hcnt_eq, Finset.card_filter]
        | succ k' =>
          change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = _
          rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
          simp [zero_pow (Nat.succ_ne_zero k')]
      · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_replicate, true_and]
        set p2 := PairDPLocalGrids.listGet [] p1 (D2Of is0)
        set q2 := PairDPLocalGrids.listGet [] q1 (D2Of is0)
        have hp2len : p2.length = D3Of is0 + 1 := hdims.2.2.2 e0 he0 e1 he1 (D2Of is0) le_rfl
        have hq2len : q2.length = D3Of is0 + 1 := hdims.2.2.2 r0 hr0 r1 hr1 (D2Of is0) le_rfl
        have hgo : ∀ (rem : Nat) (hrem : rem ≤ D3Of is0) (acc : Nat),
            let idx := D3Of is0 - rem
            evalDs2SideN.goM2 v (p2.drop idx) (q2.drop (idx + 1))
              (getGrid4 (pfOf is0) r0 r1 (D2Of is0) idx) acc =
            acc + ∑ j ∈ Finset.range rem,
              (getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + j + 1) -
               getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + j)) *
              getGrid4 (pfOf is0) e0 e1 (D2Of is0) (idx + j) ^ v := by
          intro rem; induction rem with
          | zero =>
            intro _ acc
            have hqnil : q2.drop (D3Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
            dsimp only
            simp only [Nat.sub_zero, hqnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            unfold evalDs2SideN.goM2; cases p2.drop (D3Of is0) <;> rfl
          | succ rem ih =>
            intro hrem acc
            dsimp only
            set idx := D3Of is0 - (rem + 1)
            have hidx_lt : idx < D3Of is0 := by omega
            have hidx1 : idx + 1 = D3Of is0 - rem := by omega
            rw [drop_eq_cons_get 0 p2 (k := idx) (by omega),
                drop_eq_cons_get 0 q2 (k := idx + 1) (by omega)]
            unfold evalDs2SideN.goM2; dsimp only
            have hcurQ : PairDPLocalGrids.listGet 0 q2 (idx + 1) = getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + 1) := by
              rw [← listGetN_eq_listGet]; rfl
            have hcV : PairDPLocalGrids.listGet 0 p2 idx = getGrid4 (pfOf is0) e0 e1 (D2Of is0) idx := by
              rw [← listGetN_eq_listGet]; rfl
            rw [hcurQ, hcV]
            set wt := getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + 1) - getGrid4 (pfOf is0) r0 r1 (D2Of is0) idx
            have hacc' : (if wt == 0 then acc else acc + wt * getGrid4 (pfOf is0) e0 e1 (D2Of is0) idx ^ v) =
                acc + wt * getGrid4 (pfOf is0) e0 e1 (D2Of is0) idx ^ v := by
              by_cases hw : wt = 0 <;> simp [hw]
            rw [hacc']
            have hih := ih (by omega) (acc + wt * getGrid4 (pfOf is0) e0 e1 (D2Of is0) idx ^ v)
            rw [← hidx1] at hih; rw [hih, Finset.sum_range_succ']
            have hstep : ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + (j + 1) + 1) -
                 getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + (j + 1))) *
                getGrid4 (pfOf is0) e0 e1 (D2Of is0) (idx + (j + 1)) ^ v =
                ∑ j ∈ Finset.range rem,
                (getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + 1 + j + 1) -
                 getGrid4 (pfOf is0) r0 r1 (D2Of is0) (idx + 1 + j)) *
                getGrid4 (pfOf is0) e0 e1 (D2Of is0) (idx + 1 + j) ^ v :=
              Finset.sum_congr rfl fun j _ => by simp only [show idx + (j + 1) = idx + 1 + j by omega]
            rw [hstep]; dsimp only [wt]; simp only [Nat.add_zero]; omega
        intro k hk; simp_rw [hdO0]
        cases k with
        | succ k' =>
          change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = _
          rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
          simp [zero_pow (Nat.succ_ne_zero k')]
        | zero =>
          simp only [PairDPKSplitData.listGetN, pow_zero, mul_one, splitListGet_eq]
          have h0 := hgo (D3Of is0) le_rfl 0
          simp only [Nat.sub_self, List.drop_zero, pfOf_zero3 is0 r0 r1 (D2Of is0) hr0 hr1 le_rfl, Nat.zero_add] at h0
          have htail : q2.drop 1 = q2.tail := by cases q2 <;> rfl
          rw [htail] at h0; rw [h0]
          have hpart : (∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then cV2Of is0 e0 e1 2 w ^ v else 0) =
              ∑ e3 ∈ Finset.range (D3Of is0),
                (Finset.univ.filter fun w : RankOf is0 =>
                  cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3).card *
                getGrid4 (pfOf is0) e0 e1 (D2Of is0) e3 ^ v := by
            have h1 : ∀ e3 ∈ Finset.range (D3Of is0),
                (Finset.univ.filter fun w : RankOf is0 =>
                  cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3).card *
                getGrid4 (pfOf is0) e0 e1 (D2Of is0) e3 ^ v =
                ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3 then
                  cV2Of is0 e0 e1 2 w ^ v else 0 := by
              intro e3 _; rw [← Finset.sum_filter]
              have hcon : ∀ w ∈ Finset.univ.filter (fun w : RankOf is0 =>
                  cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 < D2Of is0 ∧ cwCoordR w f43 = e3),
                  cV2Of is0 e0 e1 2 w ^ v = getGrid4 (pfOf is0) e0 e1 (D2Of is0) e3 ^ v := by
                intro w hw; have he3 := (Finset.mem_filter.mp hw).2.2.2.2; unfold cV2Of; simp [he3]
              rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hw := cwCoordR_lt is0 w
            by_cases hlt : cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1
            · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR w f43)]
              · rw [if_pos ⟨hlt.1, hlt.2, hw.2.2.1, rfl⟩]
              · intro b _ hne; exact if_neg (fun h => hne h.2.2.2.symm)
              · intro hmem; exact absurd (Finset.mem_range.mpr hw.2.2.2) hmem
            · rw [if_neg hlt, Finset.sum_eq_zero]; intro b _; exact if_neg (fun h => hlt ⟨h.1, h.2.1⟩)
          rw [hpart]
          refine Finset.sum_congr rfl fun e3 he3 => ?_
          rw [card_slice_e3 is0 hr0 hr1 le_rfl (Finset.mem_range.mp he3)]
    · -- mh = 3
      simp only [show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, hcnt_def, hcnt_eq]
      have hdO0 (w : RankOf is0) : dO2Of is0 e0 e1 3 w = 0 := by unfold dO2Of; simp
      by_cases hv0 : v = 0
      · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_replicate, true_and]
        intro k hk; simp_rw [pow_zero, one_mul, hdO0]
        cases k with
        | zero => simp only [PairDPKSplitData.listGetN, pow_zero, mul_one]; rw [← hcnt_eq, Finset.card_filter]
        | succ k' =>
          change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = _
          rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
          simp [zero_pow (Nat.succ_ne_zero k')]
      · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_replicate, true_and]
        have hgo3 : ∀ (e2 : Nat) (he2 : e2 < D2Of is0) (rem3 : Nat) (hrem3 : rem3 ≤ D3Of is0) (a3 : Nat),
            let p2 := PairDPLocalGrids.listGet [] p1 e2
            let qLo := PairDPLocalGrids.listGet [] q1 e2
            let qHi := PairDPLocalGrids.listGet [] q1 (e2 + 1)
            let idx3 := D3Of is0 - rem3
            evalDs2SideN.go2.go3 v (p2.drop idx3) (qLo.drop (idx3 + 1)) (qHi.drop (idx3 + 1))
              (getGrid4 (pfOf is0) r0 r1 e2 idx3) (getGrid4 (pfOf is0) r0 r1 (e2 + 1) idx3) a3 =
            a3 + ∑ j ∈ Finset.range rem3,
              ((getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + j + 1) + getGrid4 (pfOf is0) r0 r1 e2 (idx3 + j)) -
               (getGrid4 (pfOf is0) r0 r1 e2 (idx3 + j + 1) + getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + j))) *
              getGrid4 (pfOf is0) e0 e1 e2 (idx3 + j) ^ v := by
          intro e2 he2 rem3; induction rem3 with
          | zero =>
            intro _ a3
            dsimp only
            set qLo := PairDPLocalGrids.listGet [] q1 e2
            have hqLoLen : qLo.length = D3Of is0 + 1 := hdims.2.2.2 r0 hr0 r1 hr1 e2 (by omega)
            have hnil : qLo.drop (D3Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
            simp only [Nat.sub_zero, hnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            unfold evalDs2SideN.go2.go3
            cases (PairDPLocalGrids.listGet [] p1 e2).drop (D3Of is0) <;> rfl
          | succ rem3 ih =>
            intro hrem3 a3
            dsimp only
            set p2 := PairDPLocalGrids.listGet [] p1 e2
            set qLo := PairDPLocalGrids.listGet [] q1 e2
            set qHi := PairDPLocalGrids.listGet [] q1 (e2 + 1)
            have hp2len : p2.length = D3Of is0 + 1 := hdims.2.2.2 e0 he0 e1 he1 e2 (by omega)
            have hqLoLen : qLo.length = D3Of is0 + 1 := hdims.2.2.2 r0 hr0 r1 hr1 e2 (by omega)
            have hqHiLen : qHi.length = D3Of is0 + 1 := hdims.2.2.2 r0 hr0 r1 hr1 (e2 + 1) (by omega)
            set idx3 := D3Of is0 - (rem3 + 1)
            have hidx3_lt : idx3 < D3Of is0 := by omega
            have hidx3_1 : idx3 + 1 = D3Of is0 - rem3 := by omega
            rw [drop_eq_cons_get 0 p2 (k := idx3) (by omega),
                drop_eq_cons_get 0 qLo (k := idx3 + 1) (by omega),
                drop_eq_cons_get 0 qHi (k := idx3 + 1) (by omega)]
            unfold evalDs2SideN.go2.go3; dsimp only
            have hcV : PairDPLocalGrids.listGet 0 p2 idx3 = getGrid4 (pfOf is0) e0 e1 e2 idx3 := by
              rw [← listGetN_eq_listGet]; rfl
            have hcurLo : PairDPLocalGrids.listGet 0 qLo (idx3 + 1) = getGrid4 (pfOf is0) r0 r1 e2 (idx3 + 1) := by
              rw [← listGetN_eq_listGet]; rfl
            have hcurHi : PairDPLocalGrids.listGet 0 qHi (idx3 + 1) = getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + 1) := by
              rw [← listGetN_eq_listGet]; rfl
            rw [hcV, hcurLo, hcurHi]
            set wt := (getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + 1) + getGrid4 (pfOf is0) r0 r1 e2 idx3) -
                      (getGrid4 (pfOf is0) r0 r1 e2 (idx3 + 1) + getGrid4 (pfOf is0) r0 r1 (e2 + 1) idx3)
            have ha3' : (if wt == 0 then a3 else a3 + wt * getGrid4 (pfOf is0) e0 e1 e2 idx3 ^ v) =
                a3 + wt * getGrid4 (pfOf is0) e0 e1 e2 idx3 ^ v := by
              by_cases hw : wt = 0 <;> simp [hw]
            rw [ha3']
            have hih := ih (by omega) (a3 + wt * getGrid4 (pfOf is0) e0 e1 e2 idx3 ^ v)
            rw [← hidx3_1] at hih; rw [hih, Finset.sum_range_succ']
            have hstep : ∑ j ∈ Finset.range rem3,
                ((getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + (j + 1) + 1) + getGrid4 (pfOf is0) r0 r1 e2 (idx3 + (j + 1))) -
                 (getGrid4 (pfOf is0) r0 r1 e2 (idx3 + (j + 1) + 1) + getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + (j + 1)))) *
                getGrid4 (pfOf is0) e0 e1 e2 (idx3 + (j + 1)) ^ v =
                ∑ j ∈ Finset.range rem3,
                ((getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + 1 + j + 1) + getGrid4 (pfOf is0) r0 r1 e2 (idx3 + 1 + j)) -
                 (getGrid4 (pfOf is0) r0 r1 e2 (idx3 + 1 + j + 1) + getGrid4 (pfOf is0) r0 r1 (e2 + 1) (idx3 + 1 + j))) *
                getGrid4 (pfOf is0) e0 e1 e2 (idx3 + 1 + j) ^ v :=
              Finset.sum_congr rfl fun j _ => by simp only [show idx3 + (j + 1) = idx3 + 1 + j by omega]
            rw [hstep]; dsimp only [wt]; simp only [Nat.add_zero]; omega
        have hgo2 : ∀ (rem2 : Nat) (hrem2 : rem2 ≤ D2Of is0) (acc : Nat),
            let idx2 := D2Of is0 - rem2
            evalDs2SideN.go2 v (p1.drop idx2) (q1.drop idx2) (q1.drop (idx2 + 1)) acc =
            acc + ∑ j2 ∈ Finset.range rem2,
              ∑ e3 ∈ Finset.range (D3Of is0),
                ((getGrid4 (pfOf is0) r0 r1 (idx2 + j2 + 1) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (idx2 + j2) e3) -
                 (getGrid4 (pfOf is0) r0 r1 (idx2 + j2) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (idx2 + j2 + 1) e3)) *
                getGrid4 (pfOf is0) e0 e1 (idx2 + j2) e3 ^ v := by
          intro rem2; induction rem2 with
          | zero =>
            intro _ acc
            dsimp only
            have hnil : q1.drop (D2Of is0 + 1) = [] := List.drop_eq_nil_of_le (by omega)
            simp only [Nat.sub_zero, hnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            unfold evalDs2SideN.go2
            cases p1.drop (D2Of is0) <;> cases q1.drop (D2Of is0) <;> rfl
          | succ rem2 ih =>
            intro hrem2 acc
            dsimp only
            set idx2 := D2Of is0 - (rem2 + 1)
            have hidx2_lt : idx2 < D2Of is0 := by omega
            have hidx2_1 : idx2 + 1 = D2Of is0 - rem2 := by omega
            rw [drop_eq_cons_get [] p1 (k := idx2) (by omega),
                drop_eq_cons_get [] q1 (k := idx2) (by omega),
                drop_eq_cons_get [] q1 (k := idx2 + 1) (by omega)]
            unfold evalDs2SideN.go2
            have h3 := hgo3 idx2 hidx2_lt (D3Of is0) le_rfl acc
            simp only [Nat.sub_self, List.drop_zero, Nat.zero_add,
              pfOf_zero3 is0 r0 r1 idx2 hr0 hr1 (by omega),
              pfOf_zero3 is0 r0 r1 (idx2 + 1) hr0 hr1 (by omega)] at h3
            have htLo : (PairDPLocalGrids.listGet [] q1 idx2).drop 1 = (PairDPLocalGrids.listGet [] q1 idx2).tail := by
              cases PairDPLocalGrids.listGet [] q1 idx2 <;> rfl
            have htHi : (PairDPLocalGrids.listGet [] q1 (idx2 + 1)).drop 1 = (PairDPLocalGrids.listGet [] q1 (idx2 + 1)).tail := by
              cases PairDPLocalGrids.listGet [] q1 (idx2 + 1) <;> rfl
            rw [htLo, htHi] at h3
            rw [h3, ← drop_eq_cons_get [] q1 (k := idx2 + 1) (by omega),
                show idx2 + 1 = D2Of is0 - rem2 from hidx2_1, ih (by omega), Finset.sum_range_succ']
            have hstep : ∑ j2 ∈ Finset.range rem2, ∑ e3 ∈ Finset.range (D3Of is0),
                ((getGrid4 (pfOf is0) r0 r1 (idx2 + (j2 + 1) + 1) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (idx2 + (j2 + 1)) e3) -
                 (getGrid4 (pfOf is0) r0 r1 (idx2 + (j2 + 1)) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (idx2 + (j2 + 1) + 1) e3)) *
                getGrid4 (pfOf is0) e0 e1 (idx2 + (j2 + 1)) e3 ^ v =
                ∑ j2 ∈ Finset.range rem2, ∑ e3 ∈ Finset.range (D3Of is0),
                ((getGrid4 (pfOf is0) r0 r1 (idx2 + 1 + j2 + 1) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (idx2 + 1 + j2) e3) -
                 (getGrid4 (pfOf is0) r0 r1 (idx2 + 1 + j2) (e3 + 1) + getGrid4 (pfOf is0) r0 r1 (idx2 + 1 + j2 + 1) e3)) *
                getGrid4 (pfOf is0) e0 e1 (idx2 + 1 + j2) e3 ^ v :=
              Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun e3 _ => by
                simp only [show idx2 + (j2 + 1) = idx2 + 1 + j2 by omega]
            rw [hstep, ← hidx2_1]; simp only [Nat.add_zero]; omega
        intro k hk; simp_rw [hdO0]
        cases k with
        | succ k' =>
          change PairDPKSplitData.listGetN (List.replicate oMax 0) k' = _
          rw [splitListGetN_eq, listGetN_replicate 0 oMax (by omega)]
          simp [zero_pow (Nat.succ_ne_zero k')]
        | zero =>
          simp only [PairDPKSplitData.listGetN, pow_zero, mul_one]
          have h0 := hgo2 (D2Of is0) le_rfl 0
          simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at h0
          have htail : q1.drop 1 = q1.tail := by cases q1 <;> rfl
          rw [htail] at h0; rw [h0]
          have hpart : (∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then cV2Of is0 e0 e1 3 w ^ v else 0) =
              ∑ e2 ∈ Finset.range (D2Of is0),
                ∑ e3 ∈ Finset.range (D3Of is0),
                  (Finset.univ.filter fun w : RankOf is0 =>
                    cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2 ∧ cwCoordR w f43 = e3).card *
                  getGrid4 (pfOf is0) e0 e1 e2 e3 ^ v := by
            have h1 : ∀ e2 ∈ Finset.range (D2Of is0),
                ∀ e3 ∈ Finset.range (D3Of is0),
                (Finset.univ.filter fun w : RankOf is0 =>
                  cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2 ∧ cwCoordR w f43 = e3).card *
                getGrid4 (pfOf is0) e0 e1 e2 e3 ^ v =
                ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2 ∧ cwCoordR w f43 = e3 then
                  cV2Of is0 e0 e1 3 w ^ v else 0 := by
              intro e2 _ e3 _; rw [← Finset.sum_filter]
              have hcon : ∀ w ∈ Finset.univ.filter (fun w : RankOf is0 =>
                  cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 ∧ cwCoordR w f42 = e2 ∧ cwCoordR w f43 = e3),
                  cV2Of is0 e0 e1 3 w ^ v = getGrid4 (pfOf is0) e0 e1 e2 e3 ^ v := by
                intro w hw; have hm := (Finset.mem_filter.mp hw).2; unfold cV2Of
                simp only [show (3 &&& 1 != 0) = true from rfl, show (3 &&& 2 != 0) = true from rfl,
                  ↓reduceIte, hm.2.2.1, hm.2.2.2]
              rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
            rw [Finset.sum_congr rfl fun e2 he2 => Finset.sum_congr rfl fun e3 he3 => h1 e2 he2 e3 he3]
            conv_rhs => arg 2; ext e2; rw [Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hw := cwCoordR_lt is0 w
            by_cases hlt : cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1
            · rw [if_pos hlt, Finset.sum_eq_single (cwCoordR w f42)]
              · rw [Finset.sum_eq_single (cwCoordR w f43)]
                · rw [if_pos ⟨hlt.1, hlt.2, rfl, rfl⟩]
                · intro b _ hne; exact if_neg (fun h => hne h.2.2.2.symm)
                · intro hmem; exact absurd (Finset.mem_range.mpr hw.2.2.2) hmem
              · intro b _ hne; exact Finset.sum_eq_zero fun c _ => if_neg (fun h => hne h.2.2.1.symm)
              · intro hmem; exact absurd (Finset.mem_range.mpr hw.2.2.1) hmem
            · rw [if_neg hlt, Finset.sum_eq_zero]; intro b _; exact Finset.sum_eq_zero fun c _ => if_neg (fun h => hlt ⟨h.1, h.2.1⟩)
          rw [hpart]
          refine Finset.sum_congr rfl fun e2 he2 => Finset.sum_congr rfl fun e3 he3 => ?_
          rw [card_slice_e23 is0 hr0 hr1 (Finset.mem_range.mp he2) (Finset.mem_range.mp he3)]

theorem evalDs2Nat_spec (is0 : Bool) (v1 v2 oMax : Nat) (ho : oMax ≤ 6) :
    let res := evalDs2Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) v1 v2 oMax
    res.length = 64 ∧
    ∀ mu < 4, ∀ m1h < 4, ∀ m2h < 4,
      (PairDPKSplitData.listGet [] res (mu * 16 + m1h * 4 + m2h)).length = oMax + 1 ∧
      ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] res (mu * 16 + m1h * 4 + m2h)) o =
          TMath is0 f42 mu m1h m2h v1 v2 o := by
  dsimp only
  unfold evalDs2Nat
  set z0 := List.replicate (oMax + 1) 0
  -- Inner fiber body for fixed `mu < 4`
  have hmu_body : ∀ mu < 4,
      let b0 := (mu &&& 1) != 0
      let b1m := (mu &&& 2) != 0
      let e0s := if b0 then List.range (D0Of is0) else [D0Of is0]
      let e1s := if b1m then List.range (D1Of is0) else [D1Of is0]
      let body := e0s.foldl (fun acc0 e0 =>
        let p0 := PairDPKSplitData.listGet [] (pfOf is0) e0
        let c0_a := if b0 then 0 else 8 * NOf is0
        let c0_b := if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 (D1Of is0)) (D2Of is0)) (D3Of is0)
        let c0 := c0_a + c0_b
        let q0Hi := PairDPKSplitData.listGet [] (pfOf is0) (if b0 then e0 + 1 else D0Of is0)
        e1s.foldl (fun acc1 e1 =>
          let p1 := PairDPKSplitData.listGet [] p0 e1
          let mkT (s : Nat) : Option (Bool × List (List Nat)) :=
            if (s &&& mu) != s then none
            else
              let s0 := s &&& 1; let s1 := (s >>> 1) &&& 1
              if (b0 && s0 == 1 && e0 == 0) || (b1m && s1 == 1 && e1 == 0) then none
              else
                let r1 := if b1m then e1 + 1 - s1 else D1Of is0
                let q0 := if s0 == 1 then p0 else q0Hi
                let q1 := PairDPKSplitData.listGet [] q0 r1
                some (((s0 + s1) % 2 == 0), q1)
          let evalOne (q1 : List (List Nat)) :=
            let h1 := (List.range 4).map fun mh =>
              if ((mh &&& 1) != 0) && decide (v2 > 0) then (0, z0)
              else evalDs2SideN (D2Of is0) (D3Of is0) v1 oMax p1 q1 mh
            let h2 := if v1 == v2 then h1 else (List.range 4).map fun mh =>
              if ((mh &&& 1) != 0) && decide (v1 > 0) then (0, z0)
              else evalDs2SideN (D2Of is0) (D3Of is0) v2 oMax p1 q1 mh
            (h1, h2)
          let ts := (List.range 4).filterMap mkT
          let evalP := ts.filterMap fun ⟨isP, q1⟩ => if isP then some (evalOne q1) else none
          let evalN := ts.filterMap fun ⟨isP, q1⟩ => if !isP then some (evalOne q1) else none
          let step := (List.range 4).flatMap fun m1h =>
            let b1 := (m1h &&& 1) != 0
            (List.range 4).map fun m2h =>
              let b2 := (m2h &&& 1) != 0
              if (b2 && decide (v1 > 0)) || (b1 && decide (v2 > 0)) then z0
              else
                let sumL (es : List (List (Nat × List Nat) × List (Nat × List Nat))) :=
                  es.foldl (fun a ⟨h1, h2⟩ =>
                    addVecN a (combineSides v1 v2 oMax
                      (PairDPKSplitData.listGet (0, z0) h1 m1h)
                      (PairDPKSplitData.listGet (0, z0) h2 m2h) b1 b2)) z0
                shiftC0FastN oMax c0 (subVecN (sumL evalP) (sumL evalN))
          (List.zip acc1 step).map fun ⟨a, b⟩ => addVecN a b) acc0) (List.replicate 16 z0)
      body.length = 16 ∧ (∀ y ∈ body, y.length = oMax + 1) ∧
      ∀ m1h < 4, ∀ m2h < 4, ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] body (m1h * 4 + m2h)) o =
          TMath is0 f42 mu m1h m2h v1 v2 o := by
    intro mu hmu
    set b0 := (mu &&& 1) != 0
    set b1m := (mu &&& 2) != 0
    set e0s := if b0 then List.range (D0Of is0) else [D0Of is0]
    set e1s := if b1m then List.range (D1Of is0) else [D1Of is0]
    -- One `(e0, e1)` step spec
    let S : Finset (Fin 4) := (finsetOfMask (n := 2) mu).image fun j => ⟨j.val, by omega⟩
    have hmemS (d : Fin 4) : d ∈ S ↔ (d = f40 ∧ b0 = true) ∨ (d = f41 ∧ b1m = true) := by
      dsimp only [S]
      simp only [Finset.mem_image, mem_finsetOfMask]
      constructor
      · rintro ⟨⟨jv, hjv⟩, hbit, rfl⟩
        interval_cases jv
        · left; exact ⟨rfl, hbit⟩
        · right; exact ⟨rfl, hbit⟩
      · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩)
        · exact ⟨⟨0, by omega⟩, hb, rfl⟩
        · exact ⟨⟨1, by omega⟩, hb, rfl⟩
    let stepE1 (e0 e1 : Nat) : List (List Nat) :=
      let p0 := PairDPKSplitData.listGet [] (pfOf is0) e0
      let c0_a := if b0 then 0 else 8 * NOf is0
      let c0_b := if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 (D1Of is0)) (D2Of is0)) (D3Of is0)
      let c0 := c0_a + c0_b
      let q0Hi := PairDPKSplitData.listGet [] (pfOf is0) (if b0 then e0 + 1 else D0Of is0)
      let p1 := PairDPKSplitData.listGet [] p0 e1
      let mkT (s : Nat) : Option (Bool × List (List Nat)) :=
        if (s &&& mu) != s then none
        else
          let s0 := s &&& 1; let s1 := (s >>> 1) &&& 1
          if (b0 && s0 == 1 && e0 == 0) || (b1m && s1 == 1 && e1 == 0) then none
          else
            let r1 := if b1m then e1 + 1 - s1 else D1Of is0
            let q0 := if s0 == 1 then p0 else q0Hi
            let q1 := PairDPKSplitData.listGet [] q0 r1
            some (((s0 + s1) % 2 == 0), q1)
      let evalOne (q1 : List (List Nat)) :=
        let h1 := (List.range 4).map fun mh =>
          if ((mh &&& 1) != 0) && decide (v2 > 0) then (0, z0)
          else evalDs2SideN (D2Of is0) (D3Of is0) v1 oMax p1 q1 mh
        let h2 := if v1 == v2 then h1 else (List.range 4).map fun mh =>
          if ((mh &&& 1) != 0) && decide (v1 > 0) then (0, z0)
          else evalDs2SideN (D2Of is0) (D3Of is0) v2 oMax p1 q1 mh
        (h1, h2)
      let ts := (List.range 4).filterMap mkT
      let evalP := ts.filterMap fun ⟨isP, q1⟩ => if isP then some (evalOne q1) else none
      let evalN := ts.filterMap fun ⟨isP, q1⟩ => if !isP then some (evalOne q1) else none
      (List.range 4).flatMap fun m1h =>
        let b1 := (m1h &&& 1) != 0
        (List.range 4).map fun m2h =>
          let b2 := (m2h &&& 1) != 0
          if (b2 && decide (v1 > 0)) || (b1 && decide (v2 > 0)) then z0
          else
            let sumL (es : List (List (Nat × List Nat) × List (Nat × List Nat))) :=
              es.foldl (fun a ⟨h1, h2⟩ =>
                addVecN a (combineSides v1 v2 oMax
                  (PairDPKSplitData.listGet (0, z0) h1 m1h)
                  (PairDPKSplitData.listGet (0, z0) h2 m2h) b1 b2)) z0
            shiftC0FastN oMax c0 (subVecN (sumL evalP) (sumL evalN))
    have hstepE1_spec (e0 e1 : Nat)
        (he0 : if b0 then e0 < D0Of is0 else e0 = D0Of is0)
        (he1 : if b1m then e1 < D1Of is0 else e1 = D1Of is0) :
        (stepE1 e0 e1).length = 16 ∧ (∀ x ∈ stepE1 e0 e1, x.length = oMax + 1) ∧
        ∀ m1h < 4, ∀ m2h < 4, ∀ o ≤ oMax,
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (stepE1 e0 e1) (m1h * 4 + m2h)) o =
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                 (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then
                let c0 := (if b0 then 0 else 8 * NOf is0) +
                          (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0))
                (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                (c0 + (if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                      (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ o
              else 0 := by
      have he0_le : e0 ≤ D0Of is0 := by split_ifs at he0 <;> omega
      have he1_le : e1 ≤ D1Of is0 := by split_ifs at he1 <;> omega
      have hcell : ∀ m1h < 4, ∀ m2h < 4,
          let v_ij := PairDPKSplitData.listGet [] (stepE1 e0 e1) (m1h * 4 + m2h)
          v_ij.length = oMax + 1 ∧
          ∀ o ≤ oMax, PairDPKSplitData.listGetN v_ij o =
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                 (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then
                let c0 := (if b0 then 0 else 8 * NOf is0) +
                          (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0))
                (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                (c0 + (if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                      (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ o
              else 0 := by
        intro m1h hm1 m2h hm2
        dsimp only [stepE1]
        rw [splitListGet_eq, listGet_flatMap_range [] 4 4 _ (fun _ _ => by simp) hm1 hm2,
            listGet_map_range [] 4 _ hm2]
        by_cases hkill : ((((m2h &&& 1) != 0) && decide (v1 > 0)) || (((m1h &&& 1) != 0) && decide (v2 > 0))) = true
        · rw [if_pos hkill]
          refine ⟨List.length_replicate, fun o ho' => ?_⟩
          rw [splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega)]
          symm; refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkill
          by_cases h : (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                       (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1)
          · rw [if_pos h]
            rcases hkill with ⟨hb2, hv1⟩ | ⟨hb1, hv2⟩
            · rw [hb2]; simp [zero_pow (by omega : v1 ≠ 0)]
            · rw [hb1]; simp [zero_pow (by omega : v2 ≠ 0)]
          · exact if_neg h
        · rw [if_neg hkill]
          have hnot1 : ¬ (((m1h &&& 1) != 0) = true ∧ v2 > 0) := fun h => hkill (by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact Or.inr h)
          have hnot2 : ¬ (((m2h &&& 1) != 0) = true ∧ v1 > 0) := fun h => hkill (by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact Or.inl h)
          let c0Val := (if b0 then 0 else 8 * NOf is0) +
                       (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0))
          have hc0_eq : ((if b0 then 0 else 8 * NOf is0) +
              (if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet []
                (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (pfOf is0) e0) (D1Of is0)) (D2Of is0)) (D3Of is0))) = c0Val := by
            simp only [c0Val, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
          rw [hc0_eq]
          let termComb (r0 r1 r : Nat) : Nat :=
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (cwCoordR w1 f40 < r0 ∧ cwCoordR w1 f41 < r1) ∧ (cwCoordR w2 f40 < r0 ∧ cwCoordR w2 f41 < r1) then
                (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                ((if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                 (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ r
              else 0
          -- Helper: foldl of `addVecN` over `evalOne` items
          let p0 := PairDPKSplitData.listGet [] (pfOf is0) e0
          let q0Hi := PairDPKSplitData.listGet [] (pfOf is0) (if b0 then e0 + 1 else D0Of is0)
          let p1 := PairDPKSplitData.listGet [] p0 e1
          let evalOne (q1 : List (List Nat)) :=
            let h1 := (List.range 4).map fun mh =>
              if ((mh &&& 1) != 0) && decide (v2 > 0) then (0, z0)
              else evalDs2SideN (D2Of is0) (D3Of is0) v1 oMax p1 q1 mh
            let h2 := if v1 == v2 then h1 else (List.range 4).map fun mh =>
              if ((mh &&& 1) != 0) && decide (v1 > 0) then (0, z0)
              else evalDs2SideN (D2Of is0) (D3Of is0) v2 oMax p1 q1 mh
            (h1, h2)
          have hevalOne_comb (r0 r1 : Nat) (hr0 : r0 ≤ D0Of is0) (hr1 : r1 ≤ D1Of is0) :
              let ⟨h1, h2⟩ := evalOne (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1)
              let v := combineSides v1 v2 oMax (PairDPKSplitData.listGet (0, z0) h1 m1h)
                (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0)
              v.length = oMax + 1 ∧ ∀ r ≤ oMax, PairDPKSplitData.listGetN v r = termComb r0 r1 r := by
            dsimp only [evalOne]
            have hp1_eq : p1 = PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) e0) e1 := by
              simp [p1, p0, splitListGet_eq]
            have h1sp : ¬ (((m1h &&& 1) != 0) = true ∧ v2 > 0) →
                let q := PairDPKSplitData.listGet (0, z0) ((List.range 4).map fun mh =>
                  if ((mh &&& 1) != 0) && decide (v2 > 0) then (0, z0)
                  else evalDs2SideN (D2Of is0) (D3Of is0) v1 oMax p1
                    (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1) mh) m1h
                q.1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1).card ∧
                q.2.length = oMax + 1 ∧
                ∀ k ≤ oMax, PairDPKSplitData.listGetN q.2 k =
                  ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then
                    cV2Of is0 e0 e1 m1h w ^ v1 * dO2Of is0 e0 e1 m1h w ^ k else 0 := by
              intro hnot
              have hc : (((m1h &&& 1) != 0) && decide (v2 > 0)) = false := by
                cases hb : ((m1h &&& 1) != 0); rfl; simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
              dsimp only; rw [splitListGet_eq, listGet_map_range _ 4 _ hm1, hc, hp1_eq]
              exact evalDs2SideN_spec is0 v1 oMax e0 e1 r0 r1 m1h he0_le he1_le hr0 hr1 hm1
            have h2sp : ¬ (((m2h &&& 1) != 0) = true ∧ v1 > 0) →
                let h1 := (List.range 4).map fun mh =>
                  if ((mh &&& 1) != 0) && decide (v2 > 0) then (0, z0)
                  else evalDs2SideN (D2Of is0) (D3Of is0) v1 oMax p1
                    (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1) mh
                let h2 := if v1 == v2 then h1 else (List.range 4).map fun mh =>
                  if ((mh &&& 1) != 0) && decide (v1 > 0) then (0, z0)
                  else evalDs2SideN (D2Of is0) (D3Of is0) v2 oMax p1
                    (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) r0) r1) mh
                let q := PairDPKSplitData.listGet (0, z0) h2 m2h
                q.1 = (Finset.univ.filter fun w : RankOf is0 => cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1).card ∧
                q.2.length = oMax + 1 ∧
                ∀ k ≤ oMax, PairDPKSplitData.listGetN q.2 k =
                  ∑ w : RankOf is0, if cwCoordR w f40 < r0 ∧ cwCoordR w f41 < r1 then
                    cV2Of is0 e0 e1 m2h w ^ v2 * dO2Of is0 e0 e1 m2h w ^ k else 0 := by
              intro hnot
              have hc : (((m2h &&& 1) != 0) && decide (v1 > 0)) = false := by
                cases hb : ((m2h &&& 1) != 0); rfl; simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun hv => hnot ⟨hb, hv⟩
              dsimp only
              by_cases heq : v1 = v2
              · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
                rw [splitListGet_eq, listGet_map_range _ 4 _ hm2, hc, hp1_eq]
                exact evalDs2SideN_spec is0 v1 oMax e0 e1 r0 r1 m2h he0_le he1_le hr0 hr1 hm2
              · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                rw [splitListGet_eq, listGet_map_range _ 4 _ hm2, hc, hp1_eq]
                exact evalDs2SideN_spec is0 v2 oMax e0 e1 r0 r1 m2h he0_le he1_le hr0 hr1 hm2
            exact combineSides_spec _ _ (cV2Of is0 e0 e1 m1h) (dO2Of is0 e0 e1 m1h)
              (cV2Of is0 e0 e1 m2h) (dO2Of is0 e0 e1 m2h)
              ((m1h &&& 1) != 0) ((m2h &&& 1) != 0) v1 v2 oMax ho _ _ h1sp h2sp
          -- Track `sumL` over `filterMap` of `List.range 4`
          let r0Of (s : Nat) : Nat := if b0 then e0 + 1 - (s &&& 1) else D0Of is0
          let r1Of (s : Nat) : Nat := if b1m then e1 + 1 - ((s >>> 1) &&& 1) else D1Of is0
          let mkT (s : Nat) : Option (Bool × List (List Nat)) :=
            if (s &&& mu) != s then none
            else
              let s0 := s &&& 1; let s1 := (s >>> 1) &&& 1
              if (b0 && s0 == 1 && e0 == 0) || (b1m && s1 == 1 && e1 == 0) then none
              else
                let r1 := if b1m then e1 + 1 - s1 else D1Of is0
                let q0 := if s0 == 1 then p0 else q0Hi
                let q1 := PairDPKSplitData.listGet [] q0 r1
                some (((s0 + s1) % 2 == 0), q1)
          have hsumL_gen (wantP : Bool) :
              let es := ((List.range 4).filterMap mkT).filterMap fun ⟨isP, q1⟩ =>
                if (if wantP then isP else !isP) then some (evalOne q1) else none
              let vec := es.foldl (fun a ⟨h1, h2⟩ =>
                addVecN a (combineSides v1 v2 oMax
                  (PairDPKSplitData.listGet (0, z0) h1 m1h)
                  (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0))) z0
              vec.length = oMax + 1 ∧
              ∀ r ≤ oMax, PairDPKSplitData.listGetN vec r =
                ∑ s ∈ Finset.range 4,
                  if ((s &&& mu) == s) = true ∧ (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = wantP then
                    termComb (r0Of s) (r1Of s) r
                  else 0 := by
            have hstep_s : ∀ (ss : List Nat) (hss : ∀ s ∈ ss, s < 4) (acc : List Nat), acc.length = oMax + 1 →
                let es := (ss.filterMap mkT).filterMap fun ⟨isP, q1⟩ =>
                  if (if wantP then isP else !isP) then some (evalOne q1) else none
                let vec := es.foldl (fun a ⟨h1, h2⟩ =>
                  addVecN a (combineSides v1 v2 oMax
                    (PairDPKSplitData.listGet (0, z0) h1 m1h)
                    (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0))) acc
                vec.length = oMax + 1 ∧
                ∀ r ≤ oMax, PairDPKSplitData.listGetN vec r =
                  PairDPKSplitData.listGetN acc r +
                  (ss.map fun s =>
                    if ((s &&& mu) == s) = true ∧ (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = wantP then
                      termComb (r0Of s) (r1Of s) r
                    else 0).sum := by
              intro ss; induction ss with
              | nil => intro _ acc hacc; exact ⟨hacc, fun _ _ => by simp⟩
              | cons s ss ih =>
                intro hss acc hacc
                have hs4 : s < 4 := hss s (List.mem_cons_self ..)
                have hss' : ∀ x ∈ ss, x < 4 := fun x hx => hss x (List.mem_cons_of_mem s hx)
                simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
                by_cases hsub : ((s &&& mu) == s) = true
                · have hne : ((s &&& mu) != s) = false := by simp [bne, hsub]
                  have hmk : mkT s =
                      if (b0 && (s &&& 1) == 1 && e0 == 0) || (b1m && ((s >>> 1) &&& 1) == 1 && e1 == 0) then none
                      else some ((((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0),
                        PairDPKSplitData.listGet [] (if (s &&& 1) == 1 then p0 else q0Hi) (r1Of s)) := by
                    dsimp only [mkT]; rw [hne]; rfl
                  rw [hmk]
                  by_cases hzero : ((b0 && (s &&& 1) == 1 && e0 == 0) || (b1m && ((s >>> 1) &&& 1) == 1 && e1 == 0)) = true
                  · rw [if_pos hzero]; dsimp only
                    have htc0 (r : Nat) : termComb (r0Of s) (r1Of s) r = 0 := by
                      dsimp only [termComb, r0Of, r1Of]
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hzero
                      refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
                      rcases hzero with ⟨⟨hb0t, hs0t⟩, he0z⟩ | ⟨⟨hb1t, hs1t⟩, he1z⟩
                      · simp [hb0t, hs0t, he0z]
                      · simp [hb1t, hs1t, he1z]
                    have hih := ih hss' acc hacc
                    refine ⟨hih.1, fun r hr => ?_⟩
                    rw [hih.2 r hr, htc0 r]; split_ifs <;> omega
                  · rw [if_neg hzero]; dsimp only
                    simp only [List.filterMap_cons]
                    have hpar : (if wantP then (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)
                                 else !(((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)) =
                                ((((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) == wantP) := by
                      cases wantP <;> cases (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) <;> rfl
                    by_cases hp : (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = wantP
                    · have hif : (if wantP then (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)
                                  else !(((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)) = true := by
                        rw [hpar, hp, beq_self_eq_true]
                      rw [if_pos hif]; dsimp only; rw [List.foldl_cons]
                      have hr0_le : r0Of s ≤ D0Of is0 := by dsimp only [r0Of]; split_ifs at he0 ⊢ <;> omega
                      have hr1_le : r1Of s ≤ D1Of is0 := by dsimp only [r1Of]; split_ifs at he1 ⊢ <;> omega
                      have hq1_eq : PairDPKSplitData.listGet [] (if (s &&& 1) == 1 then p0 else q0Hi) (r1Of s) =
                          PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) (r0Of s)) (r1Of s) := by
                        have hs0_bound : (s &&& 1) = 0 ∨ (s &&& 1) = 1 := by interval_cases s <;> decide
                        have hb0_s0 : b0 = false → (s &&& 1) = 0 := by
                          intro hbf
                          have h1 := (bit_sub_2 ⟨mu, hmu⟩ ⟨s, hs4⟩).mp hsub
                          by_contra hne
                          have hs01 : (s &&& 1) = 1 := by omega
                          have hmem : (⟨0, by omega⟩ : Fin 2) ∈ finsetOfMask (n := 2) s := by
                            rw [mem_finsetOfMask]; simp [hs01]
                          have hm2 := (mem_finsetOfMask (n := 2) mu ⟨0, by omega⟩).mp (h1 hmem)
                          change ((mu &&& 1) != 0) = true at hm2
                          dsimp only [b0] at hbf; rw [hbf] at hm2; cases hm2
                        dsimp only [r0Of, p0, q0Hi]
                        cases hb0 : b0
                        · have hs0 := hb0_s0 hb0; simp [hs0, splitListGet_eq]
                        · rcases hs0_bound with hs0 | hs0 <;> simp [hs0, splitListGet_eq]
                      rw [hq1_eq]
                      have hcb := hevalOne_comb (r0Of s) (r1Of s) hr0_le hr1_le
                      have hacc'L := (addVecN_len acc _ (hacc.trans hcb.1.symm)).trans hacc
                      have hih := ih hss' _ hacc'L
                      refine ⟨hih.1, fun r hr => ?_⟩
                      rw [hih.2 r hr, addVecN_getN _ _ (hacc.trans hcb.1.symm) (by omega), hcb.2 r hr,
                          if_pos ⟨hsub, hp⟩]; omega
                    · have hif : (if wantP then (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)
                                  else !(((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)) = false := by
                        rw [hpar]; exact beq_false_of_ne hp
                      simp only [hif, Bool.false_eq_true, ↓reduceIte]
                      have hih := ih hss' acc hacc
                      refine ⟨hih.1, fun r hr => ?_⟩
                      rw [hih.2 r hr, if_neg (fun h => hp h.2), Nat.zero_add]
                · have hne : ((s &&& mu) != s) = true := by simp [bne, hsub]
                  have hmk : mkT s = none := by dsimp only [mkT]; rw [hne]; rfl
                  rw [hmk]; dsimp only
                  have hih := ih hss' acc hacc
                  refine ⟨hih.1, fun r hr => ?_⟩
                  rw [hih.2 r hr, if_neg (fun h => hsub h.1), Nat.zero_add]
            have h0 := hstep_s (List.range 4) (fun s hs => List.mem_range.mp hs) z0 List.length_replicate
            refine ⟨h0.1, fun r hr => ?_⟩
            rw [h0.2 r hr, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (by omega), Nat.zero_add]
            have hrange : ∀ (n : Nat) (g : Nat → Nat), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
              intro n g; induction n with
              | zero => rfl
              | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]
            exact hrange 4 _
          have hP := hsumL_gen true
          have hN := hsumL_gen false
          dsimp only at hP hN
          simp only [↓reduceIte, Bool.false_eq_true] at hP hN
          have hsubL := (subVecN_len _ _ (hP.1.trans hN.1.symm)).trans hP.1
          have hsh := shiftC0FastN_spec oMax c0Val ho _ hsubL
          refine ⟨hsh.1, fun o ho' => ?_⟩
          rw [hsh.2 o ho']
          -- Exactness of `subVecN` via `sum_max_eq_mobius_comb`!
          have hsub_exact : ∀ r ≤ oMax,
              PairDPKSplitData.listGetN (subVecN
                (((((List.range 4).filterMap mkT).filterMap fun ⟨isP, q1⟩ =>
                  if isP then some (evalOne q1) else none)).foldl (fun a ⟨h1, h2⟩ =>
                  addVecN a (combineSides v1 v2 oMax
                    (PairDPKSplitData.listGet (0, z0) h1 m1h)
                    (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0))) z0)
                (((((List.range 4).filterMap mkT).filterMap fun ⟨isP, q1⟩ =>
                  if !isP then some (evalOne q1) else none)).foldl (fun a ⟨h1, h2⟩ =>
                  addVecN a (combineSides v1 v2 oMax
                    (PairDPKSplitData.listGet (0, z0) h1 m1h)
                    (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0))) z0)) r =
              ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                   (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then
                  (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                  ((if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                   (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ r
                else 0 := by
            intro r hr
            set posVec := ((((List.range 4).filterMap mkT).filterMap fun ⟨isP, q1⟩ =>
              if isP then some (evalOne q1) else none)).foldl (fun a ⟨h1, h2⟩ =>
              addVecN a (combineSides v1 v2 oMax
                (PairDPKSplitData.listGet (0, z0) h1 m1h)
                (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0))) z0
            set negVec := ((((List.range 4).filterMap mkT).filterMap fun ⟨isP, q1⟩ =>
              if !isP then some (evalOne q1) else none)).foldl (fun a ⟨h1, h2⟩ =>
              addVecN a (combineSides v1 v2 oMax
                (PairDPKSplitData.listGet (0, z0) h1 m1h)
                (PairDPKSplitData.listGet (0, z0) h2 m2h) ((m1h &&& 1) != 0) ((m2h &&& 1) != 0))) z0
            rw [subVecN_getN posVec negVec (hP.1.trans hN.1.symm) (by omega)]
            have hP_r : PairDPKSplitData.listGetN posVec r = ∑ s ∈ Finset.range 4,
                if ((s &&& mu) == s) = true ∧ (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = true then
                  termComb (r0Of s) (r1Of s) r else 0 := hP.2 r hr
            have hN_r : PairDPKSplitData.listGetN negVec r = ∑ s ∈ Finset.range 4,
                if ((s &&& mu) == s) = true ∧ (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = false then
                  termComb (r0Of s) (r1Of s) r else 0 := hN.2 r hr
            set posVal := PairDPKSplitData.listGetN posVec r
            set negVal := PairDPKSplitData.listGetN negVec r
            let eFn (d : Fin 4) : Nat := if d = f40 then e0 else e1
            have hmob := sum_max_eq_mobius_comb (fun w : RankOf is0 => cwCoordR w) eFn S
              (cV2Of is0 e0 e1 m1h) (dO2Of is0 e0 e1 m1h) (cV2Of is0 e0 e1 m2h) (dO2Of is0 e0 e1 m2h)
              ((m1h &&& 1) != 0) ((m2h &&& 1) != 0) v1 v2 r
            have hmob_lhs : (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if (∀ d ∈ S, max (cwCoordR w1 d) (cwCoordR w2 d) = eFn d) then
                  (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                  ((if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                   (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ r
                else 0) =
                ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                   (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then
                  (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                  ((if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                   (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ r
                else 0 := by
              refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
              have hiff : (∀ d ∈ S, max (cwCoordR w1 d) (cwCoordR w2 d) = eFn d) ↔
                  (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                  (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) := by
                simp_rw [hmemS]
                constructor
                · intro h; exact ⟨fun hb => by simpa [eFn] using h f40 (Or.inl ⟨rfl, hb⟩),
                                  fun hb => by simpa [eFn] using h f41 (Or.inr ⟨rfl, hb⟩)⟩
                · rintro ⟨h0, h1⟩ d (⟨rfl, hb⟩ | ⟨rfl, hb⟩)
                  · simpa [eFn] using h0 hb
                  · simpa [eFn] using h1 hb
              simp only [hiff]
            have hdiff_int : (posVal : Int) - (negVal : Int) =
                ∑ T ∈ S.powerset, (-1 : Int) ^ T.card *
                  ((∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                    if (∀ d ∈ S, cwCoordR w1 d < eFn d + 1 - (if d ∈ T then 1 else 0)) ∧
                       (∀ d ∈ S, cwCoordR w2 d < eFn d + 1 - (if d ∈ T then 1 else 0)) then
                      (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                      (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                      ((if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                       (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ r
                    else 0 : Nat) : Int) := by
              rw [hP_r, hN_r]; push_cast; rw [← Finset.sum_sub_distrib]
              have hsub_s : ∑ s ∈ Finset.range 4,
                  ((if ((s &&& mu) == s) = true ∧ (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = true then
                      (termComb (r0Of s) (r1Of s) r : Int) else 0) -
                   (if ((s &&& mu) == s) = true ∧ (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0) = false then
                      (termComb (r0Of s) (r1Of s) r : Int) else 0)) =
                  ∑ s ∈ (Finset.range 4).filter (fun s => ((s &&& mu) == s) = true),
                    (-1 : Int) ^ (finsetOfMask (n := 2) s).card * (termComb (r0Of s) (r1Of s) r : Int) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun s hs => ?_
                have hs4 : s < 4 := Finset.mem_range.mp hs
                by_cases hsub : ((s &&& mu) == s) = true
                · rw [if_pos hsub]
                  have hpar := bit_sub_2_parity ⟨s, hs4⟩
                  cases hp : (((s &&& 1) + ((s >>> 1) &&& 1)) % 2 == 0)
                  · have hodd : (finsetOfMask (n := 2) s).card % 2 = 1 := by
                      have : ¬ (finsetOfMask (n := 2) s).card % 2 = 0 := fun h => by rw [hpar.mpr h] at hp; cases hp
                      omega
                    have hneg : (-1 : Int) ^ (finsetOfMask (n := 2) s).card = -1 := by
                      rcases Nat.even_or_odd (finsetOfMask (n := 2) s).card with ⟨k, hk⟩ | ⟨k, hk⟩
                      · omega
                      · rw [hk, pow_succ, pow_mul]; norm_num
                    simp [hsub, hp, hneg]
                  · have heven : (finsetOfMask (n := 2) s).card % 2 = 0 := hpar.mp hp
                    have hpos : (-1 : Int) ^ (finsetOfMask (n := 2) s).card = 1 := by
                      rcases Nat.even_or_odd (finsetOfMask (n := 2) s).card with ⟨k, hk⟩ | ⟨k, hk⟩
                      · rw [hk, ← two_mul, pow_mul]; norm_num
                      · omega
                    simp [hsub, hp, hpos]
                · simp [hsub]
              rw [hsub_s]
              refine Finset.sum_bij (fun s _ => (finsetOfMask (n := 2) s).image fun j => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_range] at hs
                rw [Finset.mem_powerset]
                have hsub := (bit_sub_2 ⟨mu, hmu⟩ ⟨s, hs.1⟩).mp hs.2
                intro d hd; rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
                exact Finset.mem_image.mpr ⟨j, hsub hj, rfl⟩
              · intro s1 h1 s2 h2 heq
                simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
                have hfeq : finsetOfMask (n := 2) s1 = finsetOfMask (n := 2) s2 := by
                  ext j
                  have hm := congrArg (fun U => (⟨j.val, by omega⟩ : Fin 4) ∈ U) heq
                  simp only [Finset.mem_image] at hm
                  constructor
                  · intro hj; obtain ⟨j', hj', hje⟩ := hm.mp ⟨j, hj, rfl⟩
                    have : j' = j := Fin.ext (congrArg (Fin.val (n := 4)) hje)
                    rwa [← this]
                  · intro hj; obtain ⟨j', hj', hje⟩ := hm.mpr ⟨j, hj, rfl⟩
                    have : j' = j := Fin.ext (congrArg (Fin.val (n := 4)) hje)
                    rwa [← this]
                have hm1 := maskOfFinset_finsetOfMask_n ⟨2, by omega⟩ ⟨s1, h1.1⟩
                have hm2 := maskOfFinset_finsetOfMask_n ⟨2, by omega⟩ ⟨s2, h2.1⟩
                dsimp only at hm1 hm2
                rw [← hm1, ← hm2, hfeq]
              · intro T hT
                rw [Finset.mem_powerset] at hT
                let T2 : Finset (Fin 2) := Finset.univ.filter fun j => (⟨j.val, by omega⟩ : Fin 4) ∈ T
                let s := maskOfFinset T2
                have hs4 : s < 4 := maskOfFinset_lt_n ⟨2, by omega⟩ T2
                have hT2 : finsetOfMask (n := 2) s = T2 := finsetOfMask_maskOfFinset_n ⟨2, by omega⟩ T2
                have hsub : T2 ⊆ finsetOfMask (n := 2) mu := by
                  intro j hj
                  have h1 : (⟨j.val, by omega⟩ : Fin 4) ∈ S := hT (Finset.mem_filter.mp hj).2
                  rcases Finset.mem_image.mp h1 with ⟨j', hj', hje⟩
                  have : j' = j := Fin.ext (congrArg (Fin.val (n := 4)) hje)
                  rwa [← this]
                refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs4, (bit_sub_2 ⟨mu, hmu⟩ ⟨s, hs4⟩).mpr (by rwa [hT2])⟩, ?_⟩
                rw [hT2]; ext d; simp only [Finset.mem_image, T2, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨j, hj, rfl⟩; exact hj
                · intro hd
                  have hdS := hT hd
                  rcases Finset.mem_image.mp hdS with ⟨j, _, rfl⟩
                  exact ⟨j, hd, rfl⟩
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_range] at hs
                have hcard : ((finsetOfMask (n := 2) s).image fun j : Fin 2 => (⟨j.val, by omega⟩ : Fin 4)).card =
                    (finsetOfMask (n := 2) s).card :=
                  Finset.card_image_of_injective _ (fun a b h => Fin.ext (congrArg (Fin.val (n := 4)) h))
                rw [hcard]; congr 1
                dsimp only [termComb]; push_cast
                refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
                have hcoords := bit_sub_2_coords ⟨s, hs.1⟩
                have hcond_w (w : RankOf is0) :
                    (cwCoordR w f40 < r0Of s ∧ cwCoordR w f41 < r1Of s) ↔
                    (∀ d ∈ S, cwCoordR w d < eFn d + 1 - (if d ∈ (finsetOfMask (n := 2) s).image (fun j : Fin 2 => (⟨j.val, by omega⟩ : Fin 4)) then 1 else 0)) := by
                  have hw := cwCoordR_lt is0 w
                  have hm0 : f40 ∈ (finsetOfMask (n := 2) s).image (fun j : Fin 2 => (⟨j.val, by omega⟩ : Fin 4)) ↔
                      (⟨0, by omega⟩ : Fin 2) ∈ finsetOfMask (n := 2) s := by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨j, hj, hje⟩ => by have : j = ⟨0, by omega⟩ := Fin.ext (congrArg (Fin.val (n := 4)) hje); rwa [← this],
                           fun h => ⟨⟨0, by omega⟩, h, rfl⟩⟩
                  have hm1 : f41 ∈ (finsetOfMask (n := 2) s).image (fun j : Fin 2 => (⟨j.val, by omega⟩ : Fin 4)) ↔
                      (⟨1, by omega⟩ : Fin 2) ∈ finsetOfMask (n := 2) s := by
                    simp only [Finset.mem_image]
                    exact ⟨fun ⟨j, hj, hje⟩ => by have : j = ⟨1, by omega⟩ := Fin.ext (congrArg (Fin.val (n := 4)) hje); rwa [← this],
                           fun h => ⟨⟨1, by omega⟩, h, rfl⟩⟩
                  simp_rw [hmemS]
                  constructor
                  · rintro ⟨h0, h1⟩ d (⟨rfl, hb⟩ | ⟨rfl, hb⟩)
                    · dsimp only [r0Of] at h0; rw [if_pos hb, hcoords.1] at h0; simpa [eFn, hm0] using h0
                    · dsimp only [r1Of] at h1; rw [if_pos hb, hcoords.2] at h1; simpa [eFn, hm1] using h1
                  · intro hall
                    refine ⟨?_, ?_⟩
                    · dsimp only [r0Of]; split_ifs with hb
                      · rw [hcoords.1]; simpa [eFn, hm0] using hall f40 (Or.inl ⟨rfl, hb⟩)
                      · exact hw.1
                    · dsimp only [r1Of]; split_ifs with hb
                      · rw [hcoords.2]; simpa [eFn, hm1] using hall f41 (Or.inr ⟨rfl, hb⟩)
                      · exact hw.2.1
                simp only [hcond_w w1, hcond_w w2]
            rw [← hmob, hmob_lhs] at hdiff_int
            omega
          trans (∑ k ∈ Finset.range (o + 1),
              ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                   (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then
                  (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                  (o.choose k * c0Val ^ k *
                    ((if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                     (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ (o - k))
                else 0)
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [hsub_exact (o - k) (by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl fun w1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w2 _ => ?_
            by_cases hcond : (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                             (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1)
            · rw [if_pos hcond, if_pos hcond]; ring
            · rw [if_neg hcond, if_neg hcond, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w2 _ => ?_
          by_cases hcond : (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                           (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1)
          · rw [if_pos hcond]; simp only [if_pos hcond, ← Finset.mul_sum]
            congr 1; rw [trinomial_pow]
            refine Finset.sum_congr rfl fun k0 _ => ?_
            congr 1; rw [add_pow]; simp only [Nat.cast_id]
            exact Finset.sum_congr rfl fun k1 _ => by ring
          · rw [if_neg hcond]; exact Finset.sum_eq_zero fun k _ => if_neg hcond
      have hlen : (stepE1 e0 e1).length = 16 := by simp [stepE1, List.length_flatMap]
      have hmem : ∀ x ∈ stepE1 e0 e1, x.length = oMax + 1 := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨m1h, hm1, hx2⟩
        rcases List.mem_map.mp hx2 with ⟨m2h, hm2, rfl⟩
        have hm1' := List.mem_range.mp hm1; have hm2' := List.mem_range.mp hm2
        have h := (hcell m1h hm1' m2h hm2').1
        dsimp only [stepE1] at h
        rw [splitListGet_eq, listGet_flatMap_range [] 4 4 _ (fun _ _ => by simp) hm1' hm2',
            listGet_map_range [] 4 _ hm2'] at h
        exact h
      exact ⟨hlen, hmem, fun m1h hm1 m2h hm2 o ho' => (hcell m1h hm1 m2h hm2).2 o ho'⟩
    -- Fold over `e1s` then `e0s` using `zip_addVecN_spec`
    have hfold_list : ∀ {α : Type} (xs : List α) (f : α → List (List Nat)) (acc : List (List Nat)),
        acc.length = 16 → (∀ y ∈ acc, y.length = oMax + 1) →
        (∀ x ∈ xs, (f x).length = 16 ∧ ∀ y ∈ f x, y.length = oMax + 1) →
        let r := xs.foldl (fun a x => (List.zip a (f x)).map fun p => addVecN p.1 p.2) acc
        r.length = 16 ∧ (∀ y ∈ r, y.length = oMax + 1) ∧
        ∀ i < 16, ∀ o ≤ oMax,
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] r i) o =
            PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] acc i) o +
            (xs.map fun x => PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (f x) i) o).sum := by
      intro α xs; induction xs with
      | nil => intro f acc ha ha2 _; exact ⟨ha, ha2, fun _ _ _ _ => by simp⟩
      | cons x xs ih =>
        intro f acc ha ha2 hf
        have hfx := hf x (List.mem_cons_self ..)
        have hzip := zip_addVecN_spec 16 oMax acc (f x) ha hfx.1 ha2 hfx.2
        have hih := ih f _ hzip.1 hzip.2.1 (fun y hy => hf y (List.mem_cons_of_mem x hy))
        refine ⟨hih.1, hih.2.1, fun i hi o ho' => ?_⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [hih.2.2 i hi o ho', hzip.2.2 i hi o ho']; omega
    have hfold_e1 (e0 : Nat) (he0 : if b0 then e0 < D0Of is0 else e0 = D0Of is0)
        (acc0 : List (List Nat)) (ha : acc0.length = 16) (ha2 : ∀ y ∈ acc0, y.length = oMax + 1) :
        let r := e1s.foldl (fun a e1 => (List.zip a (stepE1 e0 e1)).map fun p => addVecN p.1 p.2) acc0
        r.length = 16 ∧ (∀ y ∈ r, y.length = oMax + 1) ∧
        ∀ m1h < 4, ∀ m2h < 4, ∀ o ≤ oMax,
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] r (m1h * 4 + m2h)) o =
            PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] acc0 (m1h * 4 + m2h)) o +
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) then
                let e1 := if b1m then max (cwCoordR w1 f41) (cwCoordR w2 f41) else D1Of is0
                let c0 := (if b0 then 0 else 8 * NOf is0) +
                          (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0))
                (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                (c0 + (if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                      (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ o
              else 0 := by
      have hvalid : ∀ e1 ∈ e1s, if b1m then e1 < D1Of is0 else e1 = D1Of is0 := by
        intro e1 he1; dsimp only [e1s] at he1; cases hb1 : b1m <;> simp [hb1] at he1 ⊢ <;> exact he1
      have hfl := hfold_list e1s (stepE1 e0) acc0 ha ha2
        (fun e1 he1 => let h := hstepE1_spec e0 e1 he0 (hvalid e1 he1); ⟨h.1, h.2.1⟩)
      refine ⟨hfl.1, hfl.2.1, fun m1h hm1 m2h hm2 o ho' => ?_⟩
      rw [hfl.2.2 (m1h * 4 + m2h) (by omega) o ho']; congr 1
      cases hb1 : b1m
      · dsimp only [e1s]; rw [if_neg (by simp [hb1])]
        simp only [List.map_singleton, List.sum_singleton]
        rw [(hstepE1_spec e0 (D1Of is0) he0 (by simp [hb1])).2.2 m1h hm1 m2h hm2 o ho']
        simp [hb1]
      · dsimp only [e1s]; rw [if_pos hb1]
        have hrange : ∀ (n : Nat) (g : Nat → Nat), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
          intro n g; induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]
        rw [hrange (D1Of is0)]
        have hcon : ∀ e1 ∈ Finset.range (D1Of is0),
            PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (stepE1 e0 e1) (m1h * 4 + m2h)) o =
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                 max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1 then
                let c0 := (if b0 then 0 else 8 * NOf is0) + 0
                (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                (c0 + (if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                      (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ o
              else 0 := by
          intro e1 he1
          rw [(hstepE1_spec e0 e1 he0 (by simp [hb1, Finset.mem_range.mp he1])).2.2 m1h hm1 m2h hm2 o ho']
          simp [hb1]
        rw [Finset.sum_congr rfl hcon, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w2 _ => ?_
        have hlt1 : max (cwCoordR w1 f41) (cwCoordR w2 f41) < D1Of is0 :=
          max_lt (cwCoordR_lt is0 w1).2.1 (cwCoordR_lt is0 w2).2.1
        rw [Finset.sum_eq_single (max (cwCoordR w1 f41) (cwCoordR w2 f41))]
        · simp [hb1]
        · intro b _ hne; exact if_neg (fun h => hne h.2.symm)
        · intro hmem; exact absurd (Finset.mem_range.mpr hlt1) hmem
    -- Now fold over `e0s`!
    have hfold_e0 : ∀ (xs : List Nat) (hxs : ∀ e0 ∈ xs, if b0 then e0 < D0Of is0 else e0 = D0Of is0)
        (acc : List (List Nat)), acc.length = 16 → (∀ y ∈ acc, y.length = oMax + 1) →
        let r := xs.foldl (fun a0 e0 => e1s.foldl (fun a1 e1 => (List.zip a1 (stepE1 e0 e1)).map fun p => addVecN p.1 p.2) a0) acc
        r.length = 16 ∧ (∀ y ∈ r, y.length = oMax + 1) ∧
        ∀ m1h < 4, ∀ m2h < 4, ∀ o ≤ oMax,
          PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] r (m1h * 4 + m2h)) o =
            PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] acc (m1h * 4 + m2h)) o +
            (xs.map fun e0 =>
              ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) then
                  let e1 := if b1m then max (cwCoordR w1 f41) (cwCoordR w2 f41) else D1Of is0
                  let c0 := (if b0 then 0 else 8 * NOf is0) +
                            (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0))
                  (if (m2h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m1h w1) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else cV2Of is0 e0 e1 m2h w2) ^ v2 *
                  (c0 + (if (m2h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m1h w1) +
                        (if (m1h &&& 1) != 0 then 0 else dO2Of is0 e0 e1 m2h w2)) ^ o
                else 0).sum := by
      intro xs; induction xs with
      | nil => intro _ acc ha ha2; exact ⟨ha, ha2, fun _ _ _ _ _ _ => by simp⟩
      | cons e0 xs ih =>
        intro hxs acc ha ha2
        dsimp only
        have h1 := hfold_e1 e0 (hxs e0 (List.mem_cons_self ..)) acc ha ha2
        have hih := ih (fun x hx => hxs x (List.mem_cons_of_mem e0 hx)) _ h1.1 h1.2.1
        refine ⟨hih.1, hih.2.1, fun m1h hm1 m2h hm2 o ho' => ?_⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [hih.2.2 m1h hm1 m2h hm2 o ho', h1.2.2 m1h hm1 m2h hm2 o ho', Nat.add_assoc]
    have hvalid0 : ∀ e0 ∈ e0s, if b0 then e0 < D0Of is0 else e0 = D0Of is0 := by
      intro e0 he0; dsimp only [e0s] at he0; cases hb0 : b0 <;> simp [hb0] at he0 ⊢ <;> exact he0
    have h0 := hfold_e0 e0s hvalid0 (List.replicate 16 z0) List.length_replicate
      (fun y hy => by rw [List.mem_replicate] at hy; rw [hy.2]; exact List.length_replicate)
    refine ⟨h0.1, h0.2.1, fun m1h hm1 m2h hm2 o ho' => ?_⟩
    have hr := h0.2.2 m1h hm1 m2h hm2 o ho'
    rw [show PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (List.replicate 16 z0) (m1h * 4 + m2h)) o = 0 by
          rw [splitListGet_eq, listGet_replicate [] z0 16 (by omega), splitListGetN_eq,
              listGetN_replicate 0 (oMax + 1) (by omega)], Nat.zero_add] at hr
    rw [hr]
    unfold TMath; dsimp only
    cases hb0 : b0
    · have he0s : e0s = [D0Of is0] := by simp [e0s, hb0]
      rw [he0s, List.map_singleton, List.sum_singleton]
      refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
      rw [cVSide_ds2_eq is0 mu m1h hmu, cVSide_ds2_eq is0 mu m2h hmu,
          dOSide_ds2_eq is0 mu m1h hmu, dOSide_ds2_eq is0 mu m2h hmu,
          c0Shared_ds2_eq is0 mu hmu]
      simp [b0, b1m] at hb0 ⊢; simp [hb0]
    · have he0s : e0s = List.range (D0Of is0) := by simp [e0s, hb0]
      rw [he0s]
      have hrange : ∀ (n : Nat) (g : Nat → Nat), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
        intro n g; induction n with | zero => rfl | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hrange (D0Of is0), Finset.sum_comm]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      have hlt0 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < D0Of is0 :=
        max_lt (cwCoordR_lt is0 w1).1 (cwCoordR_lt is0 w2).1
      rw [Finset.sum_eq_single (max (cwCoordR w1 f40) (cwCoordR w2 f40))]
      · rw [cVSide_ds2_eq is0 mu m1h hmu, cVSide_ds2_eq is0 mu m2h hmu,
            dOSide_ds2_eq is0 mu m1h hmu, dOSide_ds2_eq is0 mu m2h hmu,
            c0Shared_ds2_eq is0 mu hmu]
        simp [b0, b1m] at hb0 ⊢; simp [hb0]
      · intro b _ hne; exact if_neg (fun h => hne (h rfl).symm)
      · intro hmem; exact absurd (Finset.mem_range.mpr hlt0) hmem
  refine ⟨by rw [List.length_flatMap, List.map_congr_left (fun mu h => (hmu_body mu (List.mem_range.mp h)).1)]; decide,
    fun mu hmu m1h hm1 m2h hm2 => ?_⟩
  rw [splitListGet_eq,
      show mu * 16 + m1h * 4 + m2h = mu * 16 + (m1h * 4 + m2h) by omega,
      listGet_flatMap_range [] 4 16 _ (fun m hm => (hmu_body m hm).1) hmu (by omega)]
  refine ⟨(hmu_body mu hmu).2.1 _ (listGet_mem [] _ (by rw [(hmu_body mu hmu).1]; omega)), fun o ho' => ?_⟩
  rw [← splitListGet_eq]
  exact (hmu_body mu hmu).2.2 m1h hm1 m2h hm2 o ho'


end ClassicalKSplitCert

end ShrincsGolfCandidate.M167_2832.PairDPKSplitCert
