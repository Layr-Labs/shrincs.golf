import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.JEval

/-!
# RHO-B1 · Semantic bridge for `J` (`9L5`, `K = 2300`, `46` slots across `d = 0..4`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open scoped BigOperators

/-! ### 1. `packHVec` vector packing -/

private def horner9N (x : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1 + x
  | k + 2 => 1 + x * horner9N x (k + 1)

private theorem horner9N_eq (D : Nat) : ∀ k, horner9N (D * XB) k = hornerSpec (k + 1) D
  | 0 => by simp only [horner9N, hornerSpec, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  | 1 => by simp only [horner9N, hornerSpec, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one]
  | k + 2 => by rw [horner9N, horner9N_eq D (k + 1), ← hornerSpec_succ]

private theorem horner9_eq (D : Nat) :
    horner9 (D * XB) = (hornerSpec 7 D, hornerSpec 8 D, hornerSpec 9 D) := by
  have h : horner9 (D * XB) = (horner9N (D * XB) 6, horner9N (D * XB) 7, horner9N (D * XB) 8) := rfl
  rw [h, horner9N_eq D 6, horner9N_eq D 7, horner9N_eq D 8]

private def hLimbFn (a F i : Nat) : Nat :=
  if i < 9 then a * F ^ i else if i < 17 then a ^ 2 * F ^ (i - 9) else a ^ 3 * F ^ (i - 17)

section IrredPack
attribute [local irreducible] BASE320 XB

private theorem J_XB9_eq : J_XB9 = XB ^ 9 := by unfold J_XB9; rfl
private theorem J_XB17_eq : J_XB17 = XB ^ 17 := by unfold J_XB17; rfl
private theorem J_XB25_eq : J_XB25 = XB ^ 25 := by unfold J_XB25; rfl
private theorem J_XB32_eq : J_XB32 = XB ^ 32 := by unfold J_XB32; rfl
private theorem J_XB39_eq : J_XB39 = XB ^ 39 := by unfold J_XB39; rfl

theorem packHVec_eq (a F : Nat) :
    packHVec a F = pack 24 (hLimbFn a F) := by
  have hs : ∀ (k : Nat) (f : Nat → Nat), (∀ i < k, f i = F ^ i) →
      pack k (fun i => a * f i) = a * hornerSpec k F := by
    intro k f hf; rw [← pack_smul]; congr 1
    unfold pack hornerSpec; apply Finset.sum_congr rfl; intro i hi
    rw [hf i (Finset.mem_range.mp hi)]
  have hRHS : pack 24 (hLimbFn a F) =
      a * hornerSpec 9 F + XB ^ 9 * (a ^ 2 * hornerSpec 8 F) + XB ^ 17 * (a ^ 3 * hornerSpec 7 F) := by
    rw [show (24 : Nat) = 9 + 15 by rfl, pack_split]
    rw [show (15 : Nat) = 8 + 7 by rfl, pack_split]
    have c9 : pack 9 (hLimbFn a F) = a * hornerSpec 9 F := by
      calc pack 9 (hLimbFn a F) = pack 9 (fun i => a * F ^ i) := by
            apply pack_congr; intro i hi; simp only [hLimbFn, hi, ↓reduceIte]
        _ = a * hornerSpec 9 F := hs 9 (fun i => F ^ i) (fun _ _ => rfl)
    have c8 : pack 8 (fun i => hLimbFn a F (9 + i)) = a ^ 2 * hornerSpec 8 F := by
      calc pack 8 (fun i => hLimbFn a F (9 + i)) = pack 8 (fun i => a * (a * F ^ i)) := by
            apply pack_congr; intro i hi
            simp only [hLimbFn, show ¬ (9 + i < 9) by omega, show 9 + i < 17 by omega, ↓reduceIte,
              Nat.add_sub_cancel_left]; ring
        _ = a ^ 2 * hornerSpec 8 F := by rw [← pack_smul, hs 8 (fun i => F ^ i) (fun _ _ => rfl)]; ring
    have c7 : pack 7 (fun i => hLimbFn a F (9 + (8 + i))) = a ^ 3 * hornerSpec 7 F := by
      calc pack 7 (fun i => hLimbFn a F (9 + (8 + i))) = pack 7 (fun i => a * (a * (a * F ^ i))) := by
            apply pack_congr; intro i hi
            simp only [hLimbFn, show ¬ (9 + (8 + i) < 9) by omega,
              show ¬ (9 + (8 + i) < 17) by omega, ↓reduceIte,
              show 9 + (8 + i) - 17 = i by omega]; ring
        _ = a ^ 3 * hornerSpec 7 F := by
            rw [← pack_smul, ← pack_smul, hs 7 (fun i => F ^ i) (fun _ _ => rfl)]; ring
    rw [c9, c8, c7]; ring
  rw [hRHS]; unfold packHVec
  by_cases hF : F = 0
  · simp only [hF, beq_self_eq_true, ↓reduceIte]
    rw [hornerSpec_zero 7 (by omega), hornerSpec_zero 8 (by omega), hornerSpec_zero 9 (by omega),
      J_XB9_eq, J_XB17_eq]
    ring
  · rw [if_neg (by rw [nat_beq_false hF]; exact Bool.false_ne_true)]
    rw [horner9_eq F, J_XB9_eq, J_XB17_eq]
    dsimp only; ring

theorem packHVec_vecBound {a F : Nat} (ha : a ≤ 2300) (hF : F ≤ 34500) :
    VecBound 24 (packHVec a F, 0) (fun i => 2300 ^ hSlotV i * 34500 ^ hSlotK i)
      (hSpecOf (fun v k => (a : Int) ^ v * (F : Int) ^ k)) := by
  refine ⟨hLimbFn a F, fun _ => 0, ?_, fun _ _ => Nat.zero_le _, packHVec_eq a F, (pack_zero 24).symm, ?_⟩
  · intro i _
    unfold hLimbFn hSlotV hSlotK
    by_cases h1 : i < 9
    · simp only [h1, ↓reduceIte, pow_one]
      exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hF i)
    · by_cases h2 : i < 17
      · simp only [h1, h2, ↓reduceIte]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left hF (i - 9))
      · simp only [h1, h2, ↓reduceIte]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 3) (Nat.pow_le_pow_left hF (i - 17))
  · intro i _
    unfold hLimbFn hSpecOf
    by_cases h1 : i < 9
    · simp only [h1, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, pow_one]
    · by_cases h2 : i < 17
      · simp only [h1, h2, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero]
      · simp only [h1, h2, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero]

end IrredPack

/-! ### 2. `hStepSpec`, `hLeaf_vecBound`, and `hBranch_vecBound` (`d = 0..3`) -/

private def hRemWt : Nat → Nat
  | 1 => 15
  | 2 => 7
  | 3 => 3
  | 4 => 1
  | _ => 0

private theorem hRemWt_step {k : Nat} (hk1 : 1 ≤ k) (hk5 : k < 5) :
    wt5 k + hRemWt (k + 1) = hRemWt k := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> rfl

def hStepSpec (k : Nat) (pA pE : Nat → Bool) (F v kPow : Nat) : Int :=
  if hk : k < 6 then
    hStepSpec (k + 1) pA pE (F + if k < 5 then wt5 k * keptList.countP pA else 0) v kPow -
    ∑ c ∈ Finset.Icc 1 (bgsCap k),
      hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
        (fun r => pE r && decide (digNat r k = c)) F v kPow
  else
    (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v * (F : Int) ^ kPow
termination_by 6 - k

theorem hStepSpec_6 (pA pE : Nat → Bool) (F v kPow : Nat) :
    hStepSpec 6 pA pE F v kPow =
      (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v * (F : Int) ^ kPow := by
  rw [hStepSpec, dif_neg (by omega)]

theorem hStepSpec_lt6 {k : Nat} (hk : k < 6) (pA pE : Nat → Bool) (F v kPow : Nat) :
    hStepSpec k pA pE F v kPow =
      hStepSpec (k + 1) pA pE (F + if k < 5 then wt5 k * keptList.countP pA else 0) v kPow -
      ∑ c ∈ Finset.Icc 1 (bgsCap k),
        hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) F v kPow := by
  rw [hStepSpec, dif_pos hk]

theorem hStepSpec_zero_left {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (F v kPow : Nat) (hv : 1 ≤ v) :
    hStepSpec k pA pE F v kPow = 0 := by
  induction n : 6 - k generalizing k pA pE F with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6; rw [hStepSpec_6, hA, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
  | succ rem ih =>
    have hk6 : k < 6 := by omega
    rw [hStepSpec_lt6 hk6]
    have ha0 : ∀ r ∈ keptList, pA r = false := fun r hr => by
      by_contra ht
      have hpos : 0 < keptList.countP pA :=
        List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (pE := pE) (by omega) hA (F + if k < 5 then wt5 k * keptList.countP pA else 0) (by omega)
    have hs : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) F v kPow = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc0 : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 :=
        List.countP_eq_zero.mpr fun r hr => by simp only [ha0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      exact ih (k := k + 1) (pE := fun r => pE r && decide (digNat r k = c)) (by omega) hc0 F (by omega)
    rw [h0, hs, sub_zero]

theorem hStepSpec_zero_right {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (F v kPow : Nat) :
    hStepSpec k pA pE F v kPow = 0 := by
  induction n : 6 - k generalizing k pA pE F with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6; rw [hStepSpec_6, hE, Nat.cast_zero, zero_mul, zero_mul]
  | succ rem ih =>
    have hk6 : k < 6 := by omega
    rw [hStepSpec_lt6 hk6]
    have he0 : ∀ r ∈ keptList, pE r = false := fun r hr => by
      by_contra ht
      have hpos : 0 < keptList.countP pE :=
        List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (pA := pA) (by omega) hE (F + if k < 5 then wt5 k * keptList.countP pA else 0) (by omega)
    have hs : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k = c)) F v kPow = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc0 : keptList.countP (fun r => pE r && decide (digNat r k = c)) = 0 :=
        List.countP_eq_zero.mpr fun r hr => by simp only [he0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      exact ih (k := k + 1) (pA := fun r => pA r && decide (digNat r k < c)) (by omega) hc0 F (by omega)
    rw [h0, hs, sub_zero]

private theorem hSpecOf_zero_left {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (F i : Nat) :
    hSpecOf (hStepSpec k pA pE F) i = 0 := by
  unfold hSpecOf; split_ifs <;> exact hStepSpec_zero_left hk hA F _ _ (by omega)

private theorem hSpecOf_zero_right {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (F i : Nat) :
    hSpecOf (hStepSpec k pA pE F) i = 0 := by
  unfold hSpecOf; split_ifs <;> exact hStepSpec_zero_right hk hE F _ _

private theorem range'_append_one (s n : Nat) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, ih (s + 1), List.range'_succ, List.cons_append, show s + 1 + n = s + (n + 1) by omega]

private theorem list_sum_range'_1 {α : Type} [AddCommMonoid α] (f : Nat → α) :
    ∀ n, ((List.range' 1 n).map f).sum = ∑ c ∈ Finset.Icc 1 n, f c
  | 0 => by simp
  | n + 1 => by
    rw [range'_append_one 1 n, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      list_sum_range'_1 f n]
    have hi : Finset.Icc 1 (n + 1) = insert (1 + n) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 + n ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hi, Finset.sum_insert hnot, add_comm]

section MaskH
attribute [local irreducible] keptRanks tbLit pqLit bgsUnrank

private def hStepUnitB (i : Nat) : Nat := 2300 * 2300 ^ hSlotV i * 34500 ^ hSlotK i

private theorem hLeafNeg_vecBound (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE) (hF : F ≤ 34500) :
    ∀ cnt c acc (Bacc : Nat → Nat) (sAcc : Nat → Int),
      1 ≤ c → c + cnt ≤ 9 →
      VecBound 24 (0, acc) Bacc sAcc →
      VecBound 24 (0, hLeafNeg Am Em F cnt c acc)
        (fun i => Bacc i + cnt * hStepUnitB i)
        (fun i => sAcc i - ∑ j ∈ Finset.Ico c (c + cnt),
          hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < j))
            (fun r => pE r && decide (digNat r 5 = j)) F) i)
  | 0, c, acc, Bacc, sAcc, _, _, hacc => by
    refine vecBound_congr (vecBound_mono (fun i _ => by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl) hacc) fun i _ => ?_
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, sub_zero]
  | n + 1, c, acc, Bacc, sAcc, hc1, hcn, hacc => by
    have hc8 : c ≤ bgsCap 5 := by change c ≤ 8; omega
    have hAm5 : Am &&& pqP pqLit 5 c = bitsOf keptList (fun r => pA r && decide (digNat r 5 < c)) := by
      rw [hAm, pqP_pqLit (by omega) hc1 hc8, bitsOf_land]
    have hEm5 : Em &&& pqQ pqLit 5 c = bitsOf keptList (fun r => pE r && decide (digNat r 5 = c)) := by
      rw [hEm, pqQ_pqLit (by omega) hc1 hc8, bitsOf_land]
    have hico : Finset.Ico c (c + (n + 1)) = insert c (Finset.Ico (c + 1) (c + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : c ∉ Finset.Ico (c + 1) (c + 1 + n) := by simp only [Finset.mem_Ico]; omega
    have hsplit : ∀ i,
        (∑ j ∈ Finset.Ico c (c + (n + 1)),
          hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < j))
            (fun r => pE r && decide (digNat r 5 = j)) F) i) =
        hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < c))
          (fun r => pE r && decide (digNat r 5 = c)) F) i +
        ∑ j ∈ Finset.Ico (c + 1) (c + 1 + n),
          hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < j))
            (fun r => pE r && decide (digNat r 5 = j)) F) i := by
      intro i; rw [hico, Finset.sum_insert hnot]
    rw [hLeafNeg]; dsimp only
    by_cases hAz : (Am &&& pqP pqLit 5 c) = 0
    · rw [if_pos (beq_iff_eq.mpr hAz)]
      have hA0 : keptList.countP (fun r => pA r && decide (digNat r 5 < c)) = 0 :=
        countP_zero_of_bitsOf_eq_zero (hAm5 ▸ hAz)
      have ih := hLeafNeg_vecBound Am Em F pA pE hAm hEm hF n (c + 1) acc Bacc sAcc
        (by omega) (by omega) hacc
      refine vecBound_mono (fun i _ => by simp only [Nat.succ_mul]; omega) (vecBound_congr ih fun i _ => ?_)
      rw [hsplit i, hSpecOf_zero_left (by omega) hA0 F i, zero_add]
    · rw [if_neg (by rw [nat_beq_false hAz]; exact Bool.false_ne_true)]
      by_cases hEz : (Em &&& pqQ pqLit 5 c) = 0
      · rw [if_pos (beq_iff_eq.mpr hEz)]
        have hE0 : keptList.countP (fun r => pE r && decide (digNat r 5 = c)) = 0 :=
          countP_zero_of_bitsOf_eq_zero (hEm5 ▸ hEz)
        have ih := hLeafNeg_vecBound Am Em F pA pE hAm hEm hF n (c + 1) acc Bacc sAcc
          (by omega) (by omega) hacc
        refine vecBound_mono (fun i _ => by simp only [Nat.succ_mul]; omega) (vecBound_congr ih fun i _ => ?_)
        rw [hsplit i, hSpecOf_zero_right (by omega) hE0 F i, zero_add]
      · rw [if_neg (by rw [nat_beq_false hEz]; exact Bool.false_ne_true)]
        have hpopE : pop (Em &&& pqQ pqLit 5 c) =
            keptList.countP (fun r => pE r && decide (digNat r 5 = c)) := by
          rw [hEm]; exact pop_and_Q5 hc1 hc8
        have hpopA : pop (Am &&& pqP pqLit 5 c) =
            keptList.countP (fun r => pA r && decide (digNat r 5 < c)) := by
          rw [hAm]; exact pop_and_P (by omega) hc1 hc8
        let pE5 := pop (Em &&& pqQ pqLit 5 c)
        let pA5 := pop (Am &&& pqP pqLit 5 c)
        have hpE_le : pE5 ≤ 2300 := by dsimp [pE5]; rw [hpopE]; exact le_trans List.countP_le_length (by rw [keptList_length])
        have hpA_le : pA5 ≤ 2300 := by dsimp [pA5]; rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
        have hstep := vecBound_swap (vecBound_smul (c := pE5) (packHVec_vecBound hpA_le hF))
        have hstep' : VecBound 24 (0, pE5 * packHVec pA5 F) hStepUnitB
            (fun i => - hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < c))
              (fun r => pE r && decide (digNat r 5 = c)) F) i) := by
          refine vecBound_mono (fun i _ => ?_) (vecBound_congr hstep fun i _ => ?_)
          · unfold hStepUnitB; rw [mul_assoc]; exact Nat.mul_le_mul_right _ hpE_le
          · congr 1
            rw [← hSpecOf_smul]
            congr 1; funext v kPow; rw [hStepSpec_6, ← hpopE, ← hpopA]; push_cast; ring
        have hNext := vecBound_add hacc hstep'
        simp only [pairAdd, add_zero] at hNext
        have ih := hLeafNeg_vecBound Am Em F pA pE hAm hEm hF n (c + 1) (acc + pE5 * packHVec pA5 F)
          (fun i => Bacc i + hStepUnitB i)
          (fun i => sAcc i + - hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < c))
            (fun r => pE r && decide (digNat r 5 = c)) F) i)
          (by omega) (by omega) hNext
        refine vecBound_mono (fun i _ => by simp only [Nat.succ_mul]; omega) (vecBound_congr ih fun i _ => ?_)
        rw [hsplit i]; ring

theorem hLeaf_vecBound (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE) (hF : F ≤ 34500) :
    VecBound 24 (hLeaf Am Em F) H_LEAF_BOUND (hSpecOf (hStepSpec 5 pA pE F)) := by
  have hspec : ∀ i, hSpecOf (hStepSpec 5 pA pE F) i =
      hSpecOf (hStepSpec 6 pA pE F) i -
      ∑ c ∈ Finset.Ico 1 (1 + 8),
        hSpecOf (hStepSpec 6 (fun r => pA r && decide (digNat r 5 < c))
          (fun r => pE r && decide (digNat r 5 = c)) F) i := by
    intro i
    have hIcc : Finset.Icc 1 (bgsCap 5) = Finset.Ico 1 (1 + 8) := by decide
    have hfn : hStepSpec 5 pA pE F = fun v kPow => hStepSpec 6 pA pE F v kPow -
        ∑ c ∈ Finset.Ico 1 (1 + 8),
          hStepSpec 6 (fun r => pA r && decide (digNat r 5 < c))
            (fun r => pE r && decide (digNat r 5 = c)) F v kPow := by
      funext v kPow; rw [hStepSpec_lt6 (by omega), if_neg (by omega), add_zero, hIcc]
    rw [hfn, hSpecOf_sub]
    congr 1; unfold hSpecOf; split_ifs <;> simp only [Finset.sum_apply]
  unfold hLeaf
  by_cases hze : (Am == 0 || Em == 0) = true
  · rw [if_pos hze]
    have hz : keptList.countP pA = 0 ∨ keptList.countP pE = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp hze with hA0 | hE0
      · left; exact countP_zero_of_bitsOf_eq_zero (hAm ▸ beq_iff_eq.mp hA0)
      · right; exact countP_zero_of_bitsOf_eq_zero (hEm ▸ beq_iff_eq.mp hE0)
    refine vecBound_congr (vecBound_zero 24 H_LEAF_BOUND) fun i _ => ?_
    rcases hz with hA0 | hE0
    · exact (hSpecOf_zero_left (by omega) hA0 F i).symm
    · exact (hSpecOf_zero_right (by omega) hE0 F i).symm
  · rw [if_neg hze]
    have hpopE : pop Em = keptList.countP pE := by
      rw [hEm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpopA : pop Am = keptList.countP pA := by
      rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpE_le : pop Em ≤ 2300 := by rw [hpopE]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hc0 : VecBound 24 (pop Em * packHVec (pop Am) F, 0) hStepUnitB (hSpecOf (hStepSpec 6 pA pE F)) := by
      have hm := vecBound_smul (c := pop Em) (packHVec_vecBound hpA_le hF)
      refine vecBound_mono (fun i _ => ?_) (vecBound_congr hm fun i _ => ?_)
      · unfold hStepUnitB; rw [mul_assoc]; exact Nat.mul_le_mul_right _ hpE_le
      rw [← hSpecOf_smul]
      congr 1; funext v kPow; rw [hStepSpec_6, ← hpopE, ← hpopA]; push_cast; ring
    have hloop := hLeafNeg_vecBound Am Em F pA pE hAm hEm hF 8 1 0 (fun _ => 0) (fun _ => 0)
      (by omega) (by omega) (vecBound_zero 24 _)
    have hadd := vecBound_add hc0 hloop
    simp only [pairAdd, add_zero, zero_add] at hadd
    refine vecBound_mono (fun i _ => ?_) (vecBound_congr hadd fun i _ => ?_)
    · unfold H_LEAF_BOUND hStepUnitB; ring_nf; exact le_rfl
    · rw [hspec i]; ring

private theorem hBranch_vecBound {k : Nat} (hk1 : 1 ≤ k) (hk5 : k < 5)
    {next : Nat → Nat → Nat → Nat × Nat} {Bnext : Nat → Nat}
    (hnext : ∀ Am Em F pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      F ≤ (15 - hRemWt (k + 1)) * 2300 →
      VecBound 24 (next Am Em F) Bnext (hSpecOf (hStepSpec (k + 1) pA pE F)))
    (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hF : F ≤ (15 - hRemWt k) * 2300) :
    VecBound 24 (hBranch k next Am Em F) (fun i => (1 + bgsCap k) * Bnext i)
      (hSpecOf (hStepSpec k pA pE F)) := by
  have hk6 : k < 6 := by omega
  have hrw : hRemWt k ≤ 15 := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> simp only [hRemWt] <;> omega
  unfold hBranch
  by_cases hze : (Am == 0 || Em == 0) = true
  · rw [if_pos hze]
    have hz : keptList.countP pA = 0 ∨ keptList.countP pE = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp hze with hA0 | hE0
      · left; exact countP_zero_of_bitsOf_eq_zero (hAm ▸ beq_iff_eq.mp hA0)
      · right; exact countP_zero_of_bitsOf_eq_zero (hEm ▸ beq_iff_eq.mp hE0)
    refine vecBound_congr (vecBound_zero 24 _) fun i _ => ?_
    rcases hz with hA0 | hE0
    · exact (hSpecOf_zero_left (by omega) hA0 F i).symm
    · exact (hSpecOf_zero_right (by omega) hE0 F i).symm
  · rw [if_neg hze]; dsimp only
    have hpopA : pop Am = keptList.countP pA := by rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hw := hRemWt_step hk1 hk5
    have hF0 : F + wt5 k * pop Am ≤ (15 - hRemWt (k + 1)) * 2300 := by
      have hm := Nat.mul_le_mul_left (wt5 k) hpA_le; omega
    have h0 := hnext Am Em (F + wt5 k * pop Am) pA pE hAm hEm hF0
    have hFl : F ≤ (15 - hRemWt (k + 1)) * 2300 :=
      le_trans hF (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) _))
    have hterm : ∀ c ∈ List.range' 1 (bgsCap k),
        VecBound 24
          (let Am1 := Am &&& pqP pqLit k c
           let Em1 := Em &&& pqQ pqLit k c
           if Am1 == 0 || Em1 == 0 then (0, 0)
           else pairSwap (next Am1 Em1 F))
          Bnext
          (fun i => - hSpecOf (hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k = c)) F) i) := by
      intro c hc
      obtain ⟨ci, hci, hceq⟩ := List.mem_range'.mp hc
      have hc1 : 1 ≤ c := by omega
      have hcc : c ≤ bgsCap k := by omega
      have hAm1 : Am &&& pqP pqLit k c = bitsOf keptList (fun r => pA r && decide (digNat r k < c)) := by
        rw [hAm, pqP_pqLit hk6 hc1 hcc, bitsOf_land]
      have hEm1 : Em &&& pqQ pqLit k c = bitsOf keptList (fun r => pE r && decide (digNat r k = c)) := by
        rw [hEm, pqQ_pqLit hk6 hc1 hcc, bitsOf_land]
      dsimp only
      by_cases hz1 : (Am &&& pqP pqLit k c == 0 || Em &&& pqQ pqLit k c == 0) = true
      · rw [if_pos hz1]
        have hz : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 ∨
            keptList.countP (fun r => pE r && decide (digNat r k = c)) = 0 := by
          rcases Bool.or_eq_true _ _ |>.mp hz1 with hA0 | hE0
          · left; exact countP_zero_of_bitsOf_eq_zero (hAm1 ▸ beq_iff_eq.mp hA0)
          · right; exact countP_zero_of_bitsOf_eq_zero (hEm1 ▸ beq_iff_eq.mp hE0)
        refine vecBound_congr (vecBound_zero 24 Bnext) fun i _ => ?_
        rcases hz with hA0 | hE0
        · rw [hSpecOf_zero_left (by omega) hA0 F i, neg_zero]
        · rw [hSpecOf_zero_right (by omega) hE0 F i, neg_zero]
      · rw [if_neg hz1]
        exact vecBound_swap (hnext _ _ F _ _ hAm1 hEm1 hFl)
    have hfold := vecBound_foldl_const (List.range' 1 (bgsCap k)) 24 _ Bnext _ hterm
    rw [List.length_range'] at hfold
    have hfold_rw : (List.range' 1 (bgsCap k)).foldl (fun acc c =>
        if (Am &&& pqP pqLit k c == 0 || Em &&& pqQ pqLit k c == 0) = true then acc
        else pairAdd acc (pairSwap (next (Am &&& pqP pqLit k c) (Em &&& pqQ pqLit k c) F)))
        (next Am Em (F + wt5 k * pop Am)) =
      (List.range' 1 (bgsCap k)).foldl (fun acc c => pairAdd acc (
        let Am1 := Am &&& pqP pqLit k c
        let Em1 := Em &&& pqQ pqLit k c
        if Am1 == 0 || Em1 == 0 then (0, 0)
        else pairSwap (next Am1 Em1 F))) (next Am Em (F + wt5 k * pop Am)) := by
      congr 1; funext acc c; dsimp only; split_ifs <;> simp only [pairAdd, Nat.add_zero]
    rw [hfold_rw, foldl_pairAdd_init]
    have hadd := vecBound_add h0 hfold
    refine vecBound_mono (fun i _ => ?_) (vecBound_congr hadd fun i _ => ?_)
    · simp only [Nat.add_mul, Nat.one_mul, Nat.add_comm]; exact le_rfl
    · rw [hpopA, list_sum_range'_1 (fun c => - hSpecOf (hStepSpec (k + 1)
          (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k = c)) F) i),
        Finset.sum_neg_distrib]
      unfold hSpecOf; split_ifs <;> (rw [hStepSpec_lt6 hk6, if_pos hk5]; simp only [Finset.sum_apply, sub_eq_add_neg])

theorem hStep4_vecBound (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hF : F ≤ (15 - hRemWt 4) * 2300) :
    VecBound 24 (hStep4 Am Em F) HBound (hSpecOf (hStepSpec 4 pA pE F)) := by
  have hb := hBranch_vecBound (k := 4) (by omega) (by omega)
    (fun A E F' pA' pE' hA hE hF' => hLeaf_vecBound A E F' pA' pE' hA hE (by simpa [hRemWt] using hF'))
    Am Em F pA pE hAm hEm hF
  refine vecBound_mono (fun i _ => ?_) hb
  unfold HBound HBoundVK H_LEAF_BOUND
  have hc4 : 1 + bgsCap 4 = 6 := rfl
  rw [hc4]; exact Nat.mul_le_mul_right _ (by decide)

theorem hStep3_vecBound (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hF : F ≤ (15 - hRemWt 3) * 2300) :
    VecBound 24 (hStep3 Am Em F) HBound (hSpecOf (hStepSpec 3 pA pE F)) := by
  have hb := hBranch_vecBound (k := 3) (by omega) (by omega)
    (fun A E F' pA' pE' hA hE hF' =>
      hBranch_vecBound (k := 4) (by omega) (by omega)
        (fun A2 E2 F2 pA2 pE2 hA2 hE2 hF2 => hLeaf_vecBound A2 E2 F2 pA2 pE2 hA2 hE2 (by simpa [hRemWt] using hF2))
        A E F' pA' pE' hA hE hF')
    Am Em F pA pE hAm hEm hF
  refine vecBound_mono (fun i _ => ?_) hb
  unfold HBound HBoundVK H_LEAF_BOUND
  have hc3 : 1 + bgsCap 3 = 7 := rfl
  have hc4 : 1 + bgsCap 4 = 6 := rfl
  rw [hc3, hc4]; simp only [mul_assoc]
  have h1 := Nat.mul_le_mul_right (9 * (2300 * (2300 ^ hSlotV i * 34500 ^ hSlotK i))) (by decide : 7 * 6 ≤ 7 * 8 * 7 * 6)
  simpa only [mul_assoc] using h1

theorem hStep2_vecBound (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hF : F ≤ (15 - hRemWt 2) * 2300) :
    VecBound 24 (hStep2 Am Em F) HBound (hSpecOf (hStepSpec 2 pA pE F)) := by
  have hb := hBranch_vecBound (k := 2) (by omega) (by omega)
    (fun A E F' pA' pE' hA hE hF' =>
      hBranch_vecBound (k := 3) (by omega) (by omega)
        (fun A2 E2 F2 pA2 pE2 hA2 hE2 hF2 =>
          hBranch_vecBound (k := 4) (by omega) (by omega)
            (fun A3 E3 F3 pA3 pE3 hA3 hE3 hF3 => hLeaf_vecBound A3 E3 F3 pA3 pE3 hA3 hE3 (by simpa [hRemWt] using hF3))
            A2 E2 F2 pA2 pE2 hA2 hE2 hF2)
        A E F' pA' pE' hA hE hF')
    Am Em F pA pE hAm hEm hF
  refine vecBound_mono (fun i _ => ?_) hb
  unfold HBound HBoundVK H_LEAF_BOUND
  have hc2 : 1 + bgsCap 2 = 8 := rfl
  have hc3 : 1 + bgsCap 3 = 7 := rfl
  have hc4 : 1 + bgsCap 4 = 6 := rfl
  rw [hc2, hc3, hc4]; simp only [mul_assoc]
  have h1 := Nat.mul_le_mul_right (9 * (2300 * (2300 ^ hSlotV i * 34500 ^ hSlotK i))) (by decide : 8 * 7 * 6 ≤ 7 * 8 * 7 * 6)
  simpa only [mul_assoc] using h1

theorem hStep1_vecBound (Am Em F : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hF : F ≤ (15 - hRemWt 1) * 2300) :
    VecBound 24 (hStep1 Am Em F) HBound (hSpecOf (hStepSpec 1 pA pE F)) := by
  have hb := hBranch_vecBound (k := 1) (by omega) (by omega)
    (fun A E F' pA' pE' hA hE hF' =>
      hBranch_vecBound (k := 2) (by omega) (by omega)
        (fun A2 E2 F2 pA2 pE2 hA2 hE2 hF2 =>
          hBranch_vecBound (k := 3) (by omega) (by omega)
            (fun A3 E3 F3 pA3 pE3 hA3 hE3 hF3 =>
              hBranch_vecBound (k := 4) (by omega) (by omega)
                (fun A4 E4 F4 pA4 pE4 hA4 hE4 hF4 => hLeaf_vecBound A4 E4 F4 pA4 pE4 hA4 hE4 (by simpa [hRemWt] using hF4))
                A3 E3 F3 pA3 pE3 hA3 hE3 hF3)
            A2 E2 F2 pA2 pE2 hA2 hE2 hF2)
        A E F' pA' pE' hA hE hF')
    Am Em F pA pE hAm hEm hF
  refine vecBound_mono (fun i _ => ?_) hb
  unfold HBound HBoundVK H_LEAF_BOUND
  have hc1 : 1 + bgsCap 1 = 7 := rfl
  have hc2 : 1 + bgsCap 2 = 8 := rfl
  have hc3 : 1 + bgsCap 3 = 7 := rfl
  have hc4 : 1 + bgsCap 4 = 6 := rfl
  rw [hc1, hc2, hc3, hc4]; simp only [mul_assoc]; exact le_rfl

end MaskH

/-! ### 3. Connecting `hStepSpec (d + 1)` to `Sh_set d` -/

section MaskHS
attribute [local irreducible] keptRanks tbLit pqLit bgsUnrank

private theorem Sh_set_eq_filter {d : Fin 5} :
    Finset.univ.filter (fun T : Finset (Fin 6) => {x ∈ T | x.val < d.val + 1} = ∅) = Sh_set d := by
  ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sh_set]
  constructor
  · intro h i hi; by_contra hlt
    have hm : i ∈ {x ∈ T | x.val < d.val + 1} := Finset.mem_filter.mpr ⟨hi, by omega⟩
    rw [h] at hm; exact Finset.notMem_empty i hm
  · intro h; ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx; have := h x hx; omega

def AhAbove (d k : Nat) (SL : Finset (Fin 6)) (e : Fin 6 → Nat) (T : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if d < j.val ∧ j.val < k ∧ ⟨j.val, by omega⟩ ∉ T then
    wt j * A_vec e (SL ∪ {x ∈ T | x.val < j.val}) else 0

theorem hStepSpec_eq_sum {d : Fin 5} (hd : d.val < 4)
    {SL : Finset (Fin 6)} (hSL : ∀ i ∈ SL, i.val < d.val) :
    ∀ {k : Nat} (hkd : d.val + 1 ≤ k) (hk6 : k ≤ 6)
      (S : Finset (Fin 6)) (hS : ∀ i ∈ S, d.val < i.val ∧ i.val < k)
      (thresh : Fin 6 → Nat) (pA pE : Nat → Bool) (F : Nat)
      (hpA : ∀ r ∈ keptList, pA r = decide (∀ i ∈ SL ∪ S, digNat r i.val < thresh i))
      (hpE : ∀ r ∈ keptList, pE r = true → ∀ i ∈ S, digNat r i.val = thresh i)
      (hF : F = AhAbove d.val k SL thresh S)
      (v kPow : Nat) (hv : 1 ≤ v),
      (-1 : Int) ^ S.card * hStepSpec k pA pE F v kPow =
        ∑ r ∈ keptRanks, if pE r.val = true then
          extendSum k S (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
            (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow)
        else 0 := by
  intro k hkd hk6 S hS thresh pA pE F hpA hpE hF v kPow hv
  induction rem : 6 - k generalizing k S thresh pA pE F with
  | zero =>
    have hk6' : k = 6 := by omega
    subst hk6'
    rw [hStepSpec_6]
    have hA : keptList.countP pA = A_vec thresh (SL ∪ S) := by
      have hsub : {x ∈ SL ∪ S | x.val < 6} = SL ∪ S := by
        ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, i.isLt⟩⟩
      have ha := A_vec_patch_of_sub hsub hpA (fun i _ => i.isLt) thresh
      have hp6 : patch 6 thresh thresh = thresh := by funext i; simp only [patch, i.isLt, ↓reduceIte]
      rw [hp6] at ha; exact ha.symm
    have hE : (∑ r ∈ keptRanks, if pE r.val = true then (1 : Int) else 0) = (keptList.countP pE : Int) :=
      sum_keptRanks_ite pE
    have hC : (-1 : Int) ^ S.card * ((keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v * (F : Int) ^ kPow) =
        (∑ r ∈ keptRanks, if pE r.val = true then (1 : Int) else 0) *
          ((-1 : Int) ^ S.card * (A_vec thresh (SL ∪ S) : Int) ^ v * (AhAbove d.val 6 SL thresh S : Int) ^ kPow) := by
      rw [hE, hA, hF]; ring
    rw [hC, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    by_cases hr : pE r.val = true
    · simp only [hr, ↓reduceIte, one_mul, extendSum_6]
      have hp : patch 6 thresh (fun i => (bgsUnrank r i).val) = thresh := by
        funext i; simp only [patch, i.isLt, ↓reduceIte]
      rw [hp]
    · rw [if_neg hr, if_neg hr, zero_mul]
  | succ rem' ih =>
    have hk6' : k < 6 := by omega
    rw [hStepSpec_lt6 hk6']
    let ik : Fin 6 := ⟨k, hk6'⟩
    have hik_not_S : ik ∉ S := fun hin => by have := hS ik hin; simp only [ik] at this; omega
    have hsplit_rhs :
        (∑ r ∈ keptRanks, if pE r.val = true then
          extendSum k S (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
            (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow) else 0) =
        (∑ r ∈ keptRanks, if pE r.val = true then
          extendSum (k + 1) S (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
            (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow) else 0) +
        (∑ r ∈ keptRanks, if pE r.val = true then
          extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card *
            (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
            (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      by_cases hE : pE r.val = true
      · rw [if_pos hE, if_pos hE, if_pos hE, extendSum_lt6 hk6']
      · rw [if_neg hE, if_neg hE, if_neg hE, zero_add]
    rw [hsplit_rhs, mul_sub, sub_eq_add_neg]
    congr 1
    · have hSLS : ∀ i ∈ SL ∪ S, i.val < k := fun i hi => by
        rcases Finset.mem_union.mp hi with hiL | hiS
        · have := hSL i hiL; omega
        · have := hS i hiS; omega
      have hA_eq : A_vec thresh (SL ∪ S) = keptList.countP pA := by
        have hsub : {x ∈ SL ∪ S | x.val < k} = SL ∪ S := by
          ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hSLS i hi⟩⟩
        have ha := A_vec_patch_of_sub hsub hpA hSLS thresh
        have hpat : A_vec (patch k thresh thresh) (SL ∪ S) = A_vec thresh (SL ∪ S) := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor <;> intro h i hi <;> have h1 := h i hi <;> simpa only [patch, hSLS i hi, ↓reduceIte] using h1
        rw [hpat] at ha; exact ha
      have hF' : F + (if k < 5 then wt5 k * keptList.countP pA else 0) = AhAbove d.val (k + 1) SL thresh S := by
        rw [hF]; unfold AhAbove
        by_cases hk5 : k < 5
        · rw [if_pos hk5]
          let jk : Fin 5 := ⟨k, hk5⟩
          have hSfil : S.filter (·.val < jk.val) = S := by
            ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, (hS i hi).2⟩⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk)]
          have hjkL : (if d.val < jk.val ∧ jk.val < k ∧ ⟨jk.val, by omega⟩ ∉ S then
              wt jk * A_vec thresh (SL ∪ {x ∈ S | x.val < jk.val}) else 0) = 0 := by
            simp only [jk, Nat.lt_irrefl, false_and, and_false, ↓reduceIte]
          have hjkR : (if d.val < jk.val ∧ jk.val < k + 1 ∧ ⟨jk.val, by omega⟩ ∉ S then
              wt jk * A_vec thresh (SL ∪ {x ∈ S | x.val < jk.val}) else 0) =
              wt5 k * keptList.countP pA := by
            have hdk : d.val < jk.val := by simp only [jk]; omega
            have hkn : (⟨jk.val, by omega⟩ : Fin 6) ∉ S := hik_not_S
            simp only [jk, hdk, Nat.lt_succ_self, hkn, not_false_eq_true, and_self, ↓reduceIte,
              hSfil, hA_eq]
            congr 1; rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> rfl
          have hrest : ∑ j ∈ Finset.univ.erase jk,
              (if d.val < j.val ∧ j.val < k ∧ ⟨j.val, by omega⟩ ∉ S then
                wt j * A_vec thresh (SL ∪ {x ∈ S | x.val < j.val}) else 0) =
              ∑ j ∈ Finset.univ.erase jk,
              (if d.val < j.val ∧ j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ S then
                wt j * A_vec thresh (SL ∪ {x ∈ S | x.val < j.val}) else 0) := by
            apply Finset.sum_congr rfl; intro j hj
            have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            by_cases hjk : j.val < k
            · simp only [hjk, show j.val < k + 1 by omega]
            · simp only [hjk, show ¬ (j.val < k + 1) by omega, false_and, and_false, ↓reduceIte]
          rw [hjkL, hjkR, zero_add, hrest]; omega
        · rw [if_neg hk5, add_zero]; apply Finset.sum_congr rfl; intro j _
          have hj5 : j.val < 5 := j.isLt
          have hjk_iff : j.val < k ↔ j.val < k + 1 := by omega
          simp only [hjk_iff]
      have hih := ih (k := k + 1) (by omega) (by omega) S (fun i hi => ⟨(hS i hi).1, by have := (hS i hi).2; omega⟩)
        thresh pA pE (F + if k < 5 then wt5 k * keptList.countP pA else 0) hpA hpE hF' (by omega)
      rw [hih]; apply Finset.sum_congr rfl; intro r _
      by_cases hE : pE r.val = true
      · rw [if_pos hE, if_pos hE]
        have h_ext := extendSum_eq_finset (by omega : k + 1 ≤ 6) S (fun i hi => by have := (hS i hi).2; omega)
        have hcon : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin 6) => {x ∈ T | x.val < k + 1} = S),
            (-1 : Int) ^ T.card *
              (A_vec (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
              (AhAbove d.val 6 SL (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow =
            (-1 : Int) ^ T.card *
              (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
              (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow := by
          intro T hT
          rw [Finset.mem_filter] at hT
          have hTnot : ik ∉ T := fun hin => by
            have hm : ik ∈ {x ∈ T | x.val < k + 1} := Finset.mem_filter.mpr ⟨hin, by simp only [ik]; omega⟩
            rw [hT.2] at hm; exact hik_not_S hm
          have hpat_SLT : ∀ i : Fin 6, i.val ≠ k →
              patch (k + 1) thresh (fun i => (bgsUnrank r i).val) i =
                patch k thresh (fun i => (bgsUnrank r i).val) i := by
            intro i hne; unfold patch
            by_cases hlt : i.val < k
            · simp only [hlt, show i.val < k + 1 by omega, ↓reduceIte]
            · simp only [hlt, show ¬ (i.val < k + 1) by omega, ↓reduceIte]
          have hA_T : A_vec (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) =
              A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) := by
            unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor
            · intro h i hi
              have hne : i.val ≠ k := by
                intro heq
                rcases Finset.mem_union.mp hi with hiL | hiT
                · have := hSL i hiL; omega
                · exact hTnot (by convert hiT; exact Fin.ext heq.symm)
              rw [← hpat_SLT i hne]; exact h i hi
            · intro h i hi
              have hne : i.val ≠ k := by
                intro heq
                rcases Finset.mem_union.mp hi with hiL | hiT
                · have := hSL i hiL; omega
                · exact hTnot (by convert hiT; exact Fin.ext heq.symm)
              rw [hpat_SLT i hne]; exact h i hi
          have hAh_T : AhAbove d.val 6 SL (patch (k + 1) thresh (fun i => (bgsUnrank r i).val)) T =
              AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T := by
            unfold AhAbove; apply Finset.sum_congr rfl; intro j _
            split_ifs with hj
            · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor
              · intro h i hi
                have hne : i.val ≠ k := by
                  intro heq
                  rcases Finset.mem_union.mp hi with hiL | hiT
                  · have := hSL i hiL; omega
                  · exact hTnot (by convert (Finset.mem_filter.mp hiT).1; exact Fin.ext heq.symm)
                rw [← hpat_SLT i hne]; exact h i hi
              · intro h i hi
                have hne : i.val ≠ k := by
                  intro heq
                  rcases Finset.mem_union.mp hi with hiL | hiT
                  · have := hSL i hiL; omega
                  · exact hTnot (by convert (Finset.mem_filter.mp hiT).1; exact Fin.ext heq.symm)
                rw [hpat_SLT i hne]; exact h i hi
            · rfl
          rw [hA_T, hAh_T]
        rw [h_ext _, h_ext _]
        exact Finset.sum_congr rfl hcon
      · rw [if_neg hE, if_neg hE]
    · have hsign : - ((-1 : Int) ^ S.card * ∑ c ∈ Finset.Icc 1 (bgsCap k),
            hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k = c)) F v kPow) =
          ∑ c ∈ Finset.Icc 1 (bgsCap k),
            ((-1 : Int) ^ (insert ik S).card *
              hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
                (fun r => pE r && decide (digNat r k = c)) F v kPow) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.card_insert_of_notMem hik_not_S, pow_succ]; ring
      rw [hsign]
      have h_ih_sum : ∀ c ∈ Finset.Icc 1 (bgsCap k),
          (-1 : Int) ^ (insert ik S).card *
            hStepSpec (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k = c)) F v kPow =
          ∑ r ∈ keptRanks, if pE r.val = true ∧ digNat r.val k = c then
            extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card *
              (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
              (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow)
          else 0 := by
        intro c _
        let thresh' : Fin 6 → Nat := fun j => if j.val = k then c else thresh j
        have hpA' : ∀ r ∈ keptList, (pA r && decide (digNat r k < c)) =
            decide (∀ i ∈ SL ∪ insert ik S, digNat r i.val < thresh' i) := by
          intro r hr
          rw [hpA r hr]
          by_cases h1 : (∀ i ∈ SL ∪ S, digNat r i.val < thresh i)
          · by_cases h2 : digNat r k < c
            · have ha : ∀ i ∈ SL ∪ insert ik S, digNat r i.val < thresh' i := by
                intro i hi
                rcases Finset.mem_union.mp hi with hiL | hiS
                · have hlt : i.val < k := by have := hSL i hiL; omega
                  simp only [thresh', show i.val ≠ k by omega, ↓reduceIte]
                  exact h1 i (Finset.mem_union_left _ hiL)
                · rcases Finset.mem_insert.mp hiS with rfl | hiS'
                  · simp only [ik, thresh', ↓reduceIte]; exact h2
                  · have hlt := (hS i hiS').2
                    simp only [thresh', show i.val ≠ k by omega, ↓reduceIte]
                    exact h1 i (Finset.mem_union_right _ hiS')
              rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true ha]; rfl
            · have hna : ¬ (∀ i ∈ SL ∪ insert ik S, digNat r i.val < thresh' i) := by
                intro ha
                have := ha ik (Finset.mem_union_right _ (Finset.mem_insert_self ik S))
                simp only [ik, thresh', ↓reduceIte] at this; exact h2 this
              rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hna]; rfl
          · have hna : ¬ (∀ i ∈ SL ∪ insert ik S, digNat r i.val < thresh' i) := by
              intro ha; apply h1; intro i hi
              rcases Finset.mem_union.mp hi with hiL | hiS
              · have hlt : i.val < k := by have := hSL i hiL; omega
                have := ha i (Finset.mem_union_left _ hiL)
                simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using this
              · have hlt := (hS i hiS).2
                have := ha i (Finset.mem_union_right _ (Finset.mem_insert_of_mem hiS))
                simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using this
            rw [decide_eq_false h1, decide_eq_false hna]; rfl
        have hpE' : ∀ r ∈ keptList, (pE r && decide (digNat r k = c)) = true →
            ∀ i ∈ insert ik S, digNat r i.val = thresh' i := by
          intro r hr hpe i hi
          rw [Bool.and_eq_true, decide_eq_true_eq] at hpe
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · simp only [ik, thresh', ↓reduceIte]; exact hpe.2
          · have hlt := (hS i hiS).2
            simp only [thresh', show i.val ≠ k by omega, ↓reduceIte]
            exact hpE r hr hpe.1 i hiS
        have hF' : F = AhAbove d.val (k + 1) SL thresh' (insert ik S) := by
          rw [hF]; unfold AhAbove; apply Finset.sum_congr rfl; intro j _
          by_cases hjk : j.val < k
          · have hne : j.val ≠ k := by omega
            have hnot : (⟨j.val, by omega⟩ : Fin 6) ∉ insert ik S ↔ (⟨j.val, by omega⟩ : Fin 6) ∉ S := by
              simp only [Finset.mem_insert, Fin.ext_iff, ik, hne, false_or]
            have hj_lt : j.val < k + 1 := by omega
            have hfil : ({x ∈ insert ik S | x.val < j.val} : Finset (Fin 6)) = {x ∈ S | x.val < j.val} := by
              apply Finset.ext; intro x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, ik]
              constructor
              · intro ⟨hx, hxlt⟩
                rcases hx with heqx | hxS
                · omega
                · exact ⟨hxS, hxlt⟩
              · intro ⟨hxS, hxlt⟩; exact ⟨Or.inr hxS, hxlt⟩
            simp only [hjk, hj_lt, hnot, hfil]
            split_ifs with hc
            · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor <;> intro h i hi
              · have hilt : i.val < j.val := by
                  rcases Finset.mem_union.mp hi with hiL | hiT
                  · have := hSL i hiL; omega
                  · exact (Finset.mem_filter.mp hiT).2
                have := h i hi; simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using this
              · have hilt : i.val < j.val := by
                  rcases Finset.mem_union.mp hi with hiL | hiT
                  · have := hSL i hiL; omega
                  · exact (Finset.mem_filter.mp hiT).2
                have := h i hi; simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using this
            · rfl
          · have h_not_k : (⟨k, hk6'⟩ : Fin 6) ∈ insert ik S := Finset.mem_insert_self ik S
            by_cases hjeq : j.val = k
            · have hm : (⟨j.val, by omega⟩ : Fin 6) ∈ insert ik S := by
                rw [show (⟨j.val, by omega⟩ : Fin 6) = ik from Fin.ext hjeq]; exact h_not_k
              simp only [hjk, hm, not_true_eq_false, and_false, false_and, ↓reduceIte]
            · simp only [hjk, show ¬ (j.val < k + 1) by omega, false_and, and_false, ↓reduceIte]
        have hih := ih (k := k + 1) (by omega) (by omega) (insert ik S)
          (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hiS
            · exact ⟨by simp only [ik]; omega, by simp only [ik]; omega⟩
            · exact ⟨(hS i hiS).1, by have := (hS i hiS).2; omega⟩)
          thresh' (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k = c)) F
          hpA' hpE' hF' (by omega)
        rw [hih]; apply Finset.sum_congr rfl; intro r _
        by_cases hrc : pE r.val = true ∧ digNat r.val k = c
        · have hpe' : (pE r.val && decide (digNat r.val k = c)) = true := by simp [hrc]
          rw [if_pos hrc, if_pos hpe']
          have hpat_eq : patch (k + 1) thresh' (fun i => (bgsUnrank r i).val) =
              patch k thresh (fun i => (bgsUnrank r i).val) := by
            funext i; unfold patch thresh'
            by_cases hik : i.val < k
            · simp only [hik, show i.val < k + 1 by omega, show i.val ≠ k by omega, ↓reduceIte]
            · by_cases hieq : i.val = k
              · have hi_eq : i = ⟨k, hk6'⟩ := Fin.ext hieq
                rw [hi_eq]; simp only [Nat.lt_irrefl, Nat.lt_succ_self, eq_self_iff_true, ↓reduceIte, ← digNat_fin, hrc.2]
              · simp only [hik, show ¬ (i.val < k + 1) by omega, ↓reduceIte]
          rw [hpat_eq]
        · have hpe' : ¬ ((pE r.val && decide (digNat r.val k = c)) = true) := by simp [hrc]
          rw [if_neg hrc, if_neg hpe']
      rw [Finset.sum_congr rfl h_ih_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      by_cases hrE : pE r.val = true
      · rw [if_pos hrE]
        by_cases h0 : digNat r.val k = 0
        · have hsum0 : (∑ c ∈ Finset.Icc 1 (bgsCap k),
              if pE r.val = true ∧ digNat r.val k = c then
                extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card *
                  (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
                  (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow)
              else 0) = 0 := by
            apply Finset.sum_eq_zero; intro c hc; rw [Finset.mem_Icc] at hc
            rw [if_neg (by omega)]
          have hext0 : extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card *
                (A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
                (AhAbove d.val 6 SL (patch k thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow) = 0 := by
            rw [extendSum_eq_finset (by omega) (insert ik S) (fun i hi => by
              rcases Finset.mem_insert.mp hi with rfl | hiS
              · simp only [ik]; omega
              · have := (hS i hiS).2; omega)]
            apply Finset.sum_eq_zero; intro T hT
            rw [Finset.mem_filter] at hT
            have hikT : ik ∈ T := by
              have hm : ik ∈ {x ∈ T | x.val < k + 1} := hT.2 ▸ Finset.mem_insert_self ik S
              exact (Finset.mem_filter.mp hm).1
            have hA0 : A_vec (patch k thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) = 0 := by
              unfold A_vec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u _ hbad
              have hu := hbad ik (Finset.mem_union_right _ hikT)
              have hpik : patch k thresh (fun i => (bgsUnrank r i).val) ik = 0 := by
                simp only [patch, ik, Nat.lt_irrefl, ↓reduceIte, ← digNat_fin, h0]
              rw [hpik] at hu; omega
            rw [hA0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
          rw [hsum0, hext0]
        · have hmem : digNat r.val k ∈ Finset.Icc 1 (bgsCap k) := by
            rw [Finset.mem_Icc]; refine ⟨by omega, digNat_le_cap r ⟨k, hk6'⟩⟩
          rw [Finset.sum_eq_single (digNat r.val k)]
          · rw [if_pos ⟨hrE, rfl⟩]
          · intro c _ hc; rw [if_neg (fun h => hc h.2.symm)]
          · intro hbad; exact absurd hmem hbad
      · rw [if_neg hrE]; apply Finset.sum_eq_zero; intro c _; rw [if_neg (fun h => hrE h.1)]

end MaskHS

/-! ### 4. `combineJ46_vecBound` (`d = 0..3`) via `add_pow` -/

private theorem list_take_drop_getD {α : Type} (l : List α) (d : α) (off len i : Nat) (hi : i < len) :
    ((l.drop off).take len).getD i d = l.getD (off + i) d := by
  have h1 : ((l.drop off).take len).getD i d = (l.drop off).getD i d := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  rw [h1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem list_drop_getD {α : Type} (l : List α) (d : α) (off i : Nat) :
    (l.drop off).getD i d = l.getD (off + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

section CombineJ
attribute [local irreducible] BASE320 XB

private theorem convRow_props {u1 u2 : List (Nat × Nat)} {k : Nat}
    {B1 B2 : Nat → Nat} {s1 s2 : Nat → Int}
    (hk : k ≤ 8)
    (hu1 : ∀ k1 ≤ k, (u1.getD k1 (0, 0)).1 ≤ B1 k1 ∧ (u1.getD k1 (0, 0)).2 ≤ B1 k1 ∧
      ((u1.getD k1 (0, 0)).1 : Int) - ((u1.getD k1 (0, 0)).2 : Int) = s1 k1)
    (hu2 : ∀ k2 ≤ k, (u2.getD k2 (0, 0)).1 ≤ B2 k2 ∧ (u2.getD k2 (0, 0)).2 ≤ B2 k2 ∧
      ((u2.getD k2 (0, 0)).1 : Int) - ((u2.getD k2 (0, 0)).2 : Int) = s2 k2) :
    (convRow u1 u2 k).1 ≤ (∑ k1 ∈ Finset.range (k + 1), Nat.choose k k1 * (2 * B1 k1 * B2 (k - k1))) ∧
    (convRow u1 u2 k).2 ≤ (∑ k1 ∈ Finset.range (k + 1), Nat.choose k k1 * (2 * B1 k1 * B2 (k - k1))) ∧
    ((convRow u1 u2 k).1 : Int) - ((convRow u1 u2 k).2 : Int) =
      ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * s1 k1 * s2 (k - k1) := by
  unfold convRow
  have hgen : ∀ n ≤ k + 1,
      let res := (List.range n).foldl (fun acc k1 =>
        pairAdd acc (psmul (combT k k1) (pmul (u1.getD k1 (0, 0)) (u2.getD (k - k1) (0, 0))))) (0, 0)
      res.1 ≤ (∑ k1 ∈ Finset.range n, Nat.choose k k1 * (2 * B1 k1 * B2 (k - k1))) ∧
      res.2 ≤ (∑ k1 ∈ Finset.range n, Nat.choose k k1 * (2 * B1 k1 * B2 (k - k1))) ∧
      (res.1 : Int) - (res.2 : Int) =
        ∑ k1 ∈ Finset.range n, (Nat.choose k k1 : Int) * s1 k1 * s2 (k - k1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have ihn := ih (by omega)
      rw [List.range_succ, List.foldl_concat, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [pairAdd] at ihn ⊢
      have h1 := hu1 n (by omega)
      have h2 := hu2 (k - n) (by omega)
      have hpm := pmul_bound h1.1 h1.2.1 h2.1 h2.2.1
      have hps := psmul_bound (c := combT k n) hpm.1 hpm.2
      have hc : combT k n = Nat.choose k n := combT_eq_choose hk (by omega)
      have hval : ((psmul (combT k n) (pmul (u1.getD n (0, 0)) (u2.getD (k - n) (0, 0)))).1 : Int) -
          ((psmul (combT k n) (pmul (u1.getD n (0, 0)) (u2.getD (k - n) (0, 0)))).2 : Int) =
          (Nat.choose k n : Int) * s1 n * s2 (k - n) := by
        rw [psmul_val, pmul_val, h1.2.2, h2.2.2, hc]; ring
      refine ⟨?_, ?_, ?_⟩
      · have h2m : 2 * (B1 n * B2 (k - n)) = 2 * B1 n * B2 (k - n) := by ring
        have hps1 := hps.1; rw [hc, h2m] at hps1; rw [hc]
        exact Nat.add_le_add ihn.1 hps1
      · have h2m : 2 * (B1 n * B2 (k - n)) = 2 * B1 n * B2 (k - n) := by ring
        have hps2 := hps.2; rw [hc, h2m] at hps2; rw [hc]
        exact Nat.add_le_add ihn.2.1 hps2
      · push_cast; linarith [ihn.2.2, hval]
  exact hgen (k + 1) le_rfl

private theorem rjPowers_props (Rj : Nat) :
    ∀ n cur, (rjPowers Rj n cur).length = n ∧ ∀ j < n, (rjPowers Rj n cur).getD j 0 = cur * Rj ^ j
  | 0, _ => ⟨rfl, fun _ hj => by omega⟩
  | n + 1, cur => by
    have ih := rjPowers_props Rj n (cur * Rj)
    refine ⟨by simp only [rjPowers, List.length_cons, ih.1], fun j hj => ?_⟩
    cases j with
    | zero => simp [rjPowers]
    | succ j =>
      simp only [rjPowers, List.getD_cons_succ, ih.2 j (by omega), pow_succ]; ring

private theorem rjPow_getD (Rj : Nat) (j : Nat) (hj : j ≤ 8) :
    (if Rj == 0 then [1, 0, 0, 0, 0, 0, 0, 0, 0] else rjPowers Rj 9 1).getD j 0 = Rj ^ j := by
  by_cases h0 : Rj = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [if_neg (by rw [nat_beq_false h0]; exact Bool.false_ne_true)]
    have := (rjPowers_props Rj 9 1).2 j (by omega)
    simpa only [one_mul] using this

private theorem evalBlock_props (rjp : List Nat) (cs : List (Nat × Nat))
    (Rj : Nat) (hrjp : ∀ j ≤ 8, rjp.getD j 0 = Rj ^ j)
    (rMax : Nat) (hrMax : rMax ≤ 8)
    (Bc : Nat → Nat) (sc : Nat → Int)
    (hcs : ∀ k ≤ rMax, (cs.getD k (0, 0)).1 ≤ Bc k ∧ (cs.getD k (0, 0)).2 ≤ Bc k ∧
      ((cs.getD k (0, 0)).1 : Int) - ((cs.getD k (0, 0)).2 : Int) = sc k) :
    ∃ f g : Nat → Nat,
      (∀ rt ≤ rMax, f rt ≤ ∑ k ∈ Finset.range (rt + 1), Nat.choose rt k * Rj ^ (rt - k) * Bc k) ∧
      (∀ rt ≤ rMax, g rt ≤ ∑ k ∈ Finset.range (rt + 1), Nat.choose rt k * Rj ^ (rt - k) * Bc k) ∧
      (evalBlock rjp cs rMax).1 = pack (rMax + 1) f ∧
      (evalBlock rjp cs rMax).2 = pack (rMax + 1) g ∧
      (∀ rt ≤ rMax, (f rt : Int) - (g rt : Int) =
        ∑ k ∈ Finset.range (rt + 1), (Nat.choose rt k : Int) * (Rj : Int) ^ (rt - k) * sc k) := by
  let rowFn : Nat → Nat × Nat := fun rt =>
    (List.range (rt + 1)).foldl (fun a k =>
      pairAdd a (psmul (combT rt k * rjp.getD (rt - k) 0) (cs.getD k (0, 0)))) (0, 0)
  have hrow : ∀ rt ≤ rMax,
      (rowFn rt).1 ≤ ∑ k ∈ Finset.range (rt + 1), Nat.choose rt k * Rj ^ (rt - k) * Bc k ∧
      (rowFn rt).2 ≤ ∑ k ∈ Finset.range (rt + 1), Nat.choose rt k * Rj ^ (rt - k) * Bc k ∧
      ((rowFn rt).1 : Int) - ((rowFn rt).2 : Int) =
        ∑ k ∈ Finset.range (rt + 1), (Nat.choose rt k : Int) * (Rj : Int) ^ (rt - k) * sc k := by
    intro rt hrt
    have hgen : ∀ n ≤ rt + 1,
        let r := (List.range n).foldl (fun a k =>
          pairAdd a (psmul (combT rt k * rjp.getD (rt - k) 0) (cs.getD k (0, 0)))) (0, 0)
        r.1 ≤ ∑ k ∈ Finset.range n, Nat.choose rt k * Rj ^ (rt - k) * Bc k ∧
        r.2 ≤ ∑ k ∈ Finset.range n, Nat.choose rt k * Rj ^ (rt - k) * Bc k ∧
        (r.1 : Int) - (r.2 : Int) =
          ∑ k ∈ Finset.range n, (Nat.choose rt k : Int) * (Rj : Int) ^ (rt - k) * sc k := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have ihn := ih (by omega)
        rw [List.range_succ, List.foldl_concat, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [pairAdd] at ihn ⊢
        have hc := hcs n (by omega)
        have hps := psmul_bound (c := combT rt n * rjp.getD (rt - n) 0) hc.1 hc.2.1
        have hct : combT rt n = Nat.choose rt n := combT_eq_choose (by omega) (by omega)
        have hr : rjp.getD (rt - n) 0 = Rj ^ (rt - n) := hrjp (rt - n) (by omega)
        rw [hct, hr] at hps
        have hv : ((psmul (combT rt n * rjp.getD (rt - n) 0) (cs.getD n (0, 0))).1 : Int) -
            ((psmul (combT rt n * rjp.getD (rt - n) 0) (cs.getD n (0, 0))).2 : Int) =
            (Nat.choose rt n : Int) * (Rj : Int) ^ (rt - n) * sc n := by
          rw [psmul_val, hc.2.2, hct, hr]; push_cast; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hct, hr]; exact Nat.add_le_add ihn.1 hps.1
        · rw [hct, hr]; exact Nat.add_le_add ihn.2.1 hps.2
        · push_cast; linarith [ihn.2.2, hv]
    exact hgen (rt + 1) le_rfl
  have hloop : ∀ n,
      (List.range n).foldl (fun (acc : Nat × Nat × Nat) rt =>
        (acc.1 + acc.2.2 * (rowFn rt).1, acc.2.1 + acc.2.2 * (rowFn rt).2, acc.2.2 * XB)) (0, 0, 1) =
      (pack n (fun rt => (rowFn rt).1), pack n (fun rt => (rowFn rt).2), XB ^ n) := by
    intro n
    induction n with
    | zero => unfold pack; simp [pow_zero]
    | succ n ih =>
      rw [List.range_succ, List.foldl_concat, ih]
      dsimp only
      unfold pack; rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  refine ⟨fun rt => (rowFn rt).1, fun rt => (rowFn rt).2,
    fun rt hrt => (hrow rt hrt).1, fun rt hrt => (hrow rt hrt).2.1, ?_, ?_, fun rt hrt => (hrow rt hrt).2.2⟩
  · have := hloop (rMax + 1); unfold evalBlock; dsimp only [rowFn] at this ⊢; rw [this]
  · have := hloop (rMax + 1); unfold evalBlock; dsimp only [rowFn] at this ⊢; rw [this]

def convEvalSpec (Rj : Nat) (specH : Nat → Nat → Int) (m v1 v2 : Nat) : Int :=
  ∑ k ∈ Finset.range (m - v1 - v2 + 1),
    (Nat.choose (m - v1 - v2) k : Int) * (Rj : Int) ^ (m - v1 - v2 - k) *
      ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH v1 k1 * specH v2 (k - k1)

private theorem convSymm (specH : Nat → Nat → Int) (v1 v2 k : Nat) :
    (∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH v1 k1 * specH v2 (k - k1)) =
      ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH v2 k1 * specH v1 (k - k1) := by
  rw [← Finset.sum_range_reflect _ (k + 1)]
  apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
  have hsub : k + 1 - 1 - j = k - j := by omega
  rw [hsub, Nat.choose_symm (by omega), show k - (k - j) = j by omega]; ring

theorem convEvalSpec_symm (Rj : Nat) (specH : Nat → Nat → Int) (m v1 v2 : Nat) :
    convEvalSpec Rj specH m v1 v2 = convEvalSpec Rj specH m v2 v1 := by
  unfold convEvalSpec
  rw [show m - v1 - v2 = m - v2 - v1 by omega]
  apply Finset.sum_congr rfl; intro k _; rw [convSymm]

theorem combineJ46_vecBound {Rj : Nat} (hRj : Rj ≤ 30 * 2300) {H24 : Nat × Nat} {specH : Nat → Nat → Int}
    (hHB : VecBound 24 H24 HBound (hSpecOf specH)) :
    VecBound 46 (combineJ46 Rj H24)
      (fun i => convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i))
      (jSpecOf (convEvalSpec Rj specH)) := by
  unfold combineJ46
  by_cases h0 : (H24.1 == 0 && H24.2 == 0) = true
  · rw [if_pos h0]
    have hp1 : H24.1 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h0).1
    have hp2 : H24.2 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h0).2
    have hHz : ∀ v k, 1 ≤ v → v ≤ 3 → k ≤ 9 - v → specH v k = 0 := by
      intro v k hv1 hv3 hk
      have hup := vecBound_unpkPairs hHB HBound_lt_XB (hIdx24 v k) (hIdx24_lt_24 hv1 hv3 hk)
      have hg0 : (unpkPairs 24 H24).getD (hIdx24 v k) (0, 0) = (0, 0) := by
        rw [unpkPairs, unpkPairsAux_getD 24 H24.1 H24.2 _ (hIdx24_lt_24 hv1 hv3 hk), hp1, hp2]
        simp
      have hs0 := hup.2.2
      rw [hg0, hSpecOf_hIdx24 specH hv1 hv3 hk] at hs0
      simpa using hs0.symm
    refine vecBound_congr (vecBound_zero 46 _) fun i hi => ?_
    unfold jSpecOf convEvalSpec
    symm; apply Finset.sum_eq_zero; intro k hk
    rw [Finset.mem_range] at hk
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro k1 hk1
    rw [Finset.mem_range] at hk1
    have hv1 : 1 ≤ jSlotV1 i ∧ jSlotV1 i ≤ 3 := by unfold jSlotV1; split_ifs <;> omega
    have hk1_le : k1 ≤ 9 - jSlotV1 i := by
      unfold jSlotV1 jSlotV2 jSlotM at *; split_ifs at * <;> omega
    rw [hHz _ _ hv1.1 hv1.2 hk1_le, mul_zero, zero_mul]
  · rw [if_neg h0]; dsimp only
    let u := unpkPairs 24 H24
    have hu_props : ∀ v k, 1 ≤ v → v ≤ 3 → k ≤ 9 - v →
        (u.getD (hIdx24 v k) (0, 0)).1 ≤ HBoundVK v k ∧
        (u.getD (hIdx24 v k) (0, 0)).2 ≤ HBoundVK v k ∧
        ((u.getD (hIdx24 v k) (0, 0)).1 : Int) - ((u.getD (hIdx24 v k) (0, 0)).2 : Int) = specH v k := by
      intro v k hv1 hv3 hk
      have hup := vecBound_unpkPairs hHB HBound_lt_XB (hIdx24 v k) (hIdx24_lt_24 hv1 hv3 hk)
      refine ⟨?_, ?_, ?_⟩
      · simpa only [HBound, hSlotV_hIdx24 hv1 hv3 hk, hSlotK_hIdx24 hv1 hv3 hk] using hup.1
      · simpa only [HBound, hSlotV_hIdx24 hv1 hv3 hk, hSlotK_hIdx24 hv1 hv3 hk] using hup.2.1
      · simpa only [hSpecOf_hIdx24 specH hv1 hv3 hk] using hup.2.2
    let u1 := u.take 9
    let u2 := (u.drop 9).take 8
    let u3 := u.drop 17
    have hu1 : ∀ k ≤ 8, (u1.getD k (0, 0)).1 ≤ HBoundVK 1 k ∧ (u1.getD k (0, 0)).2 ≤ HBoundVK 1 k ∧
        ((u1.getD k (0, 0)).1 : Int) - ((u1.getD k (0, 0)).2 : Int) = specH 1 k := by
      intro k hk; dsimp only [u1]; rw [show u.take 9 = (u.drop 0).take 9 from rfl, list_take_drop_getD u (0, 0) 0 9 k (by omega), Nat.zero_add]
      exact hu_props 1 k (by omega) (by omega) (by omega)
    have hu2 : ∀ k ≤ 7, (u2.getD k (0, 0)).1 ≤ HBoundVK 2 k ∧ (u2.getD k (0, 0)).2 ≤ HBoundVK 2 k ∧
        ((u2.getD k (0, 0)).1 : Int) - ((u2.getD k (0, 0)).2 : Int) = specH 2 k := by
      intro k hk; dsimp only [u2]; rw [list_take_drop_getD u (0, 0) 9 8 k (by omega)]
      exact hu_props 2 k (by omega) (by omega) (by omega)
    have hu3 : ∀ k ≤ 6, (u3.getD k (0, 0)).1 ≤ HBoundVK 3 k ∧ (u3.getD k (0, 0)).2 ≤ HBoundVK 3 k ∧
        ((u3.getD k (0, 0)).1 : Int) - ((u3.getD k (0, 0)).2 : Int) = specH 3 k := by
      intro k hk; dsimp only [u3]; rw [list_drop_getD u (0, 0) 17 k]
      exact hu_props 3 k (by omega) (by omega) (by omega)
    let rjp := if Rj == 0 then [1, 0, 0, 0, 0, 0, 0, 0, 0] else rjPowers Rj 9 1
    have hrjp : ∀ j ≤ 8, rjp.getD j 0 = Rj ^ j := rjPow_getD Rj
    let c11 := (List.range 9).map (convRow u1 u1)
    let c12 := (List.range 8).map (convRow u1 u2)
    let c13 := (List.range 7).map (convRow u1 u3)
    let c22 := (List.range 7).map (convRow u2 u2)
    have hc11 : ∀ k ≤ 8, (c11.getD k (0, 0)).1 ≤ convInnerBound 1 1 k ∧
        (c11.getD k (0, 0)).2 ≤ convInnerBound 1 1 k ∧
        ((c11.getD k (0, 0)).1 : Int) - ((c11.getD k (0, 0)).2 : Int) =
          ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH 1 k1 * specH 1 (k - k1) := by
      intro k hk
      have hg : c11.getD k (0, 0) = convRow u1 u1 k := by
        simp only [c11, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < 9)]
        rfl
      rw [hg]; exact convRow_props hk (fun k1 h1 => hu1 k1 (by omega)) (fun k2 h2 => hu1 k2 (by omega))
    have hc12 : ∀ k ≤ 7, (c12.getD k (0, 0)).1 ≤ convInnerBound 1 2 k ∧
        (c12.getD k (0, 0)).2 ≤ convInnerBound 1 2 k ∧
        ((c12.getD k (0, 0)).1 : Int) - ((c12.getD k (0, 0)).2 : Int) =
          ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH 1 k1 * specH 2 (k - k1) := by
      intro k hk
      have hg : c12.getD k (0, 0) = convRow u1 u2 k := by
        simp only [c12, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < 8)]
        rfl
      rw [hg]; exact convRow_props (by omega) (fun k1 h1 => hu1 k1 (by omega)) (fun k2 h2 => hu2 k2 (by omega))
    have hc13 : ∀ k ≤ 6, (c13.getD k (0, 0)).1 ≤ convInnerBound 1 3 k ∧
        (c13.getD k (0, 0)).2 ≤ convInnerBound 1 3 k ∧
        ((c13.getD k (0, 0)).1 : Int) - ((c13.getD k (0, 0)).2 : Int) =
          ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH 1 k1 * specH 3 (k - k1) := by
      intro k hk
      have hg : c13.getD k (0, 0) = convRow u1 u3 k := by
        simp only [c13, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < 7)]
        rfl
      rw [hg]; exact convRow_props (by omega) (fun k1 h1 => hu1 k1 (by omega)) (fun k2 h2 => hu3 k2 (by omega))
    have hc22 : ∀ k ≤ 6, (c22.getD k (0, 0)).1 ≤ convInnerBound 2 2 k ∧
        (c22.getD k (0, 0)).2 ≤ convInnerBound 2 2 k ∧
        ((c22.getD k (0, 0)).1 : Int) - ((c22.getD k (0, 0)).2 : Int) =
          ∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) * specH 2 k1 * specH 2 (k - k1) := by
      intro k hk
      have hg : c22.getD k (0, 0) = convRow u2 u2 k := by
        simp only [c22, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < 7)]
        rfl
      rw [hg]; exact convRow_props (by omega) (fun k1 h1 => hu2 k1 (by omega)) (fun k2 h2 => hu2 k2 (by omega))
    obtain ⟨f11, g11, hf11, hg11, hp11a, hp11b, hs11⟩ := evalBlock_props rjp c11 Rj hrjp 8 le_rfl _ _ hc11
    obtain ⟨f12, g12, hf12, hg12, hp12a, hp12b, hs12⟩ := evalBlock_props rjp c12 Rj hrjp 7 (by omega) _ _ hc12
    obtain ⟨f13, g13, hf13, hg13, hp13a, hp13b, hs13⟩ := evalBlock_props rjp c13 Rj hrjp 6 (by omega) _ _ hc13
    obtain ⟨f22, g22, hf22, hg22, hp22a, hp22b, hs22⟩ := evalBlock_props rjp c22 Rj hrjp 6 (by omega) _ _ hc22
    let F : Nat → Nat := fun i =>
      if i < 9 then f11 i else if i < 17 then f12 (i - 9) else if i < 25 then f12 (i - 17)
      else if i < 32 then f13 (i - 25) else if i < 39 then f22 (i - 32) else f13 (i - 39)
    let G : Nat → Nat := fun i =>
      if i < 9 then g11 i else if i < 17 then g12 (i - 9) else if i < 25 then g12 (i - 17)
      else if i < 32 then g13 (i - 25) else if i < 39 then g22 (i - 32) else g13 (i - 39)
    have hpackF : pack 46 F = (evalBlock rjp c11 8).1 + XB ^ 9 * (evalBlock rjp c12 7).1 +
        XB ^ 17 * (evalBlock rjp c12 7).1 + XB ^ 25 * (evalBlock rjp c13 6).1 +
        XB ^ 32 * (evalBlock rjp c22 6).1 + XB ^ 39 * (evalBlock rjp c13 6).1 := by
      rw [hp11a, hp12a, hp13a, hp22a]
      rw [show (46 : Nat) = 9 + 37 by rfl, pack_split]
      rw [show (37 : Nat) = 8 + 29 by rfl, pack_split]
      rw [show (29 : Nat) = 8 + 21 by rfl, pack_split]
      rw [show (21 : Nat) = 7 + 14 by rfl, pack_split]
      rw [show (14 : Nat) = 7 + 7 by rfl, pack_split]
      have p0 : pack 9 F = pack 9 f11 := pack_congr fun i hi => by simp only [F, hi, ↓reduceIte]
      have p1 : pack 8 (fun i => F (9 + i)) = pack 8 f12 := pack_congr fun i hi => by
        simp only [F, show ¬ (9 + i < 9) by omega, show 9 + i < 17 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      have p2 : pack 8 (fun i => F (9 + (8 + i))) = pack 8 f12 := pack_congr fun i hi => by
        simp only [F, show ¬ (9 + (8 + i) < 9) by omega, show ¬ (9 + (8 + i) < 17) by omega,
          show 9 + (8 + i) < 25 by omega, ↓reduceIte, show 9 + (8 + i) - 17 = i by omega]
      have p3 : pack 7 (fun i => F (9 + (8 + (8 + i)))) = pack 7 f13 := pack_congr fun i hi => by
        simp only [F, show ¬ (9 + (8 + (8 + i)) < 9) by omega, show ¬ (9 + (8 + (8 + i)) < 17) by omega,
          show ¬ (9 + (8 + (8 + i)) < 25) by omega, show 9 + (8 + (8 + i)) < 32 by omega, ↓reduceIte,
          show 9 + (8 + (8 + i)) - 25 = i by omega]
      have p4 : pack 7 (fun i => F (9 + (8 + (8 + (7 + i))))) = pack 7 f22 := pack_congr fun i hi => by
        simp only [F, show ¬ (9 + (8 + (8 + (7 + i))) < 9) by omega, show ¬ (9 + (8 + (8 + (7 + i))) < 17) by omega,
          show ¬ (9 + (8 + (8 + (7 + i))) < 25) by omega, show ¬ (9 + (8 + (8 + (7 + i))) < 32) by omega,
          show 9 + (8 + (8 + (7 + i))) < 39 by omega, ↓reduceIte,
          show 9 + (8 + (8 + (7 + i))) - 32 = i by omega]
      have p5 : pack 7 (fun i => F (9 + (8 + (8 + (7 + (7 + i)))))) = pack 7 f13 := pack_congr fun i hi => by
        simp only [F, show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 9) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 17) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 25) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 32) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 39) by omega, ↓reduceIte,
          show 9 + (8 + (8 + (7 + (7 + i)))) - 39 = i by omega]
      rw [p0, p1, p2, p3, p4, p5, show (8 + 1 : Nat) = 9 from rfl, show (7 + 1 : Nat) = 8 from rfl,
        show (6 + 1 : Nat) = 7 from rfl]; ring
    have hpackG : pack 46 G = (evalBlock rjp c11 8).2 + XB ^ 9 * (evalBlock rjp c12 7).2 +
        XB ^ 17 * (evalBlock rjp c12 7).2 + XB ^ 25 * (evalBlock rjp c13 6).2 +
        XB ^ 32 * (evalBlock rjp c22 6).2 + XB ^ 39 * (evalBlock rjp c13 6).2 := by
      rw [hp11b, hp12b, hp13b, hp22b]
      rw [show (46 : Nat) = 9 + 37 by rfl, pack_split]
      rw [show (37 : Nat) = 8 + 29 by rfl, pack_split]
      rw [show (29 : Nat) = 8 + 21 by rfl, pack_split]
      rw [show (21 : Nat) = 7 + 14 by rfl, pack_split]
      rw [show (14 : Nat) = 7 + 7 by rfl, pack_split]
      have p0 : pack 9 G = pack 9 g11 := pack_congr fun i hi => by simp only [G, hi, ↓reduceIte]
      have p1 : pack 8 (fun i => G (9 + i)) = pack 8 g12 := pack_congr fun i hi => by
        simp only [G, show ¬ (9 + i < 9) by omega, show 9 + i < 17 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      have p2 : pack 8 (fun i => G (9 + (8 + i))) = pack 8 g12 := pack_congr fun i hi => by
        simp only [G, show ¬ (9 + (8 + i) < 9) by omega, show ¬ (9 + (8 + i) < 17) by omega,
          show 9 + (8 + i) < 25 by omega, ↓reduceIte, show 9 + (8 + i) - 17 = i by omega]
      have p3 : pack 7 (fun i => G (9 + (8 + (8 + i)))) = pack 7 g13 := pack_congr fun i hi => by
        simp only [G, show ¬ (9 + (8 + (8 + i)) < 9) by omega, show ¬ (9 + (8 + (8 + i)) < 17) by omega,
          show ¬ (9 + (8 + (8 + i)) < 25) by omega, show 9 + (8 + (8 + i)) < 32 by omega, ↓reduceIte,
          show 9 + (8 + (8 + i)) - 25 = i by omega]
      have p4 : pack 7 (fun i => G (9 + (8 + (8 + (7 + i))))) = pack 7 g22 := pack_congr fun i hi => by
        simp only [G, show ¬ (9 + (8 + (8 + (7 + i))) < 9) by omega, show ¬ (9 + (8 + (8 + (7 + i))) < 17) by omega,
          show ¬ (9 + (8 + (8 + (7 + i))) < 25) by omega, show ¬ (9 + (8 + (8 + (7 + i))) < 32) by omega,
          show 9 + (8 + (8 + (7 + i))) < 39 by omega, ↓reduceIte,
          show 9 + (8 + (8 + (7 + i))) - 32 = i by omega]
      have p5 : pack 7 (fun i => G (9 + (8 + (8 + (7 + (7 + i)))))) = pack 7 g13 := pack_congr fun i hi => by
        simp only [G, show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 9) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 17) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 25) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 32) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 39) by omega, ↓reduceIte,
          show 9 + (8 + (8 + (7 + (7 + i)))) - 39 = i by omega]
      rw [p0, p1, p2, p3, p4, p5, show (8 + 1 : Nat) = 9 from rfl, show (7 + 1 : Nat) = 8 from rfl,
        show (6 + 1 : Nat) = 7 from rfl]; ring
    have hcb_rw : ∀ v1 v2 rt,
        (∑ k ∈ Finset.range (rt + 1), Nat.choose rt k * Rj ^ (rt - k) * convInnerBound v1 v2 k) ≤
          convBound v1 v2 rt := by
      intro v1 v2 rt; unfold convBound; apply Finset.sum_le_sum; intro k _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRj _))
    refine ⟨F, G, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only [F]; unfold jSlotV1 jSlotV2 jSlotM
      by_cases h1 : i < 9
      · simp only [h1, show i < 17 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact le_trans (hf11 i (by omega)) (hcb_rw 1 1 i)
      · by_cases h2 : i < 17
        · simp only [h1, h2, ↓reduceIte, show i - 6 - 1 - 2 = i - 9 by omega]
          exact le_trans (hf12 (i - 9) (by omega)) (hcb_rw 1 2 (i - 9))
        · by_cases h3 : i < 25
          · simp only [h1, h2, h3, ↓reduceIte, show i - 14 - 2 - 1 = i - 17 by omega, convBound_comm 2 1]
            exact le_trans (hf12 (i - 17) (by omega)) (hcb_rw 1 2 (i - 17))
          · by_cases h4 : i < 32
            · simp only [h1, h2, h3, h4, ↓reduceIte, show i - 21 - 1 - 3 = i - 25 by omega]
              exact le_trans (hf13 (i - 25) (by omega)) (hcb_rw 1 3 (i - 25))
            · by_cases h5 : i < 39
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 28 - 2 - 2 = i - 32 by omega]
                exact le_trans (hf22 (i - 32) (by omega)) (hcb_rw 2 2 (i - 32))
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 35 - 3 - 1 = i - 39 by omega, convBound_comm 3 1]
                exact le_trans (hf13 (i - 39) (by omega)) (hcb_rw 1 3 (i - 39))
    · intro i hi
      dsimp only [G]; unfold jSlotV1 jSlotV2 jSlotM
      by_cases h1 : i < 9
      · simp only [h1, show i < 17 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact le_trans (hg11 i (by omega)) (hcb_rw 1 1 i)
      · by_cases h2 : i < 17
        · simp only [h1, h2, ↓reduceIte, show i - 6 - 1 - 2 = i - 9 by omega]
          exact le_trans (hg12 (i - 9) (by omega)) (hcb_rw 1 2 (i - 9))
        · by_cases h3 : i < 25
          · simp only [h1, h2, h3, ↓reduceIte, show i - 14 - 2 - 1 = i - 17 by omega, convBound_comm 2 1]
            exact le_trans (hg12 (i - 17) (by omega)) (hcb_rw 1 2 (i - 17))
          · by_cases h4 : i < 32
            · simp only [h1, h2, h3, h4, ↓reduceIte, show i - 21 - 1 - 3 = i - 25 by omega]
              exact le_trans (hg13 (i - 25) (by omega)) (hcb_rw 1 3 (i - 25))
            · by_cases h5 : i < 39
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 28 - 2 - 2 = i - 32 by omega]
                exact le_trans (hg22 (i - 32) (by omega)) (hcb_rw 2 2 (i - 32))
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 35 - 3 - 1 = i - 39 by omega, convBound_comm 3 1]
                exact le_trans (hg13 (i - 39) (by omega)) (hcb_rw 1 3 (i - 39))
    · rw [J_XB9_eq, J_XB17_eq, J_XB25_eq, J_XB32_eq, J_XB39_eq] at *; exact hpackF.symm
    · rw [J_XB9_eq, J_XB17_eq, J_XB25_eq, J_XB32_eq, J_XB39_eq] at *; exact hpackG.symm
    · intro i hi
      dsimp only [F, G]; unfold jSpecOf jSlotV1 jSlotV2 jSlotM
      by_cases h1 : i < 9
      · simp only [h1, show i < 17 by omega, ↓reduceIte]
        rw [hs11 i (by omega)]; unfold convEvalSpec; simp only [show i + 2 - 1 - 1 = i by omega]
      · by_cases h2 : i < 17
        · simp only [h1, h2, ↓reduceIte]
          rw [hs12 (i - 9) (by omega)]; unfold convEvalSpec; simp only [show i - 6 - 1 - 2 = i - 9 by omega]
        · by_cases h3 : i < 25
          · simp only [h1, h2, h3, ↓reduceIte]
            rw [hs12 (i - 17) (by omega), convEvalSpec_symm]; unfold convEvalSpec
            simp only [show i - 14 - 1 - 2 = i - 17 by omega]
          · by_cases h4 : i < 32
            · simp only [h1, h2, h3, h4, ↓reduceIte]
              rw [hs13 (i - 25) (by omega)]; unfold convEvalSpec; simp only [show i - 21 - 1 - 3 = i - 25 by omega]
            · by_cases h5 : i < 39
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
                rw [hs22 (i - 32) (by omega)]; unfold convEvalSpec; simp only [show i - 28 - 2 - 2 = i - 32 by omega]
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
                rw [hs13 (i - 39) (by omega), convEvalSpec_symm]; unfold convEvalSpec
                simp only [show i - 35 - 1 - 3 = i - 39 by omega]

end CombineJ

/-! ### 5. `j4Leaf_vecBound` (`d = 4`) -/

section J4Leaf
attribute [local irreducible] BASE320 XB keptRanks tbLit pqLit bgsUnrank

private def j4LimbFn (z11 z12 z13 z22 Rj i : Nat) : Nat :=
  if i < 9 then z11 * Rj ^ i
  else if i < 17 then z12 * Rj ^ (i - 9)
  else if i < 25 then z12 * Rj ^ (i - 17)
  else if i < 32 then z13 * Rj ^ (i - 25)
  else if i < 39 then z22 * Rj ^ (i - 32)
  else z13 * Rj ^ (i - 39)

private theorem j4Pack_eq (z11 z12 z13 z22 Rj : Nat) :
    (let (s7, s8, s9) := if Rj == 0 then (1, 1, 1) else horner9 (Rj * XB)
     z11 * s9 + J_XB9 * (z12 * s8) + J_XB17 * (z12 * s8) +
       J_XB25 * (z13 * s7) + J_XB32 * (z22 * s7) + J_XB39 * (z13 * s7)) =
      pack 46 (j4LimbFn z11 z12 z13 z22 Rj) := by
  have hs : ∀ (k z : Nat), pack k (fun i => z * Rj ^ i) = z * hornerSpec k Rj := fun k z => by
    rw [← pack_smul]; congr 1
  have hRHS : pack 46 (j4LimbFn z11 z12 z13 z22 Rj) =
      z11 * hornerSpec 9 Rj + XB ^ 9 * (z12 * hornerSpec 8 Rj) + XB ^ 17 * (z12 * hornerSpec 8 Rj) +
        XB ^ 25 * (z13 * hornerSpec 7 Rj) + XB ^ 32 * (z22 * hornerSpec 7 Rj) +
        XB ^ 39 * (z13 * hornerSpec 7 Rj) := by
    rw [show (46 : Nat) = 9 + 37 by rfl, pack_split]
    rw [show (37 : Nat) = 8 + 29 by rfl, pack_split]
    rw [show (29 : Nat) = 8 + 21 by rfl, pack_split]
    rw [show (21 : Nat) = 7 + 14 by rfl, pack_split]
    rw [show (14 : Nat) = 7 + 7 by rfl, pack_split]
    have p0 : pack 9 (j4LimbFn z11 z12 z13 z22 Rj) = z11 * hornerSpec 9 Rj := by
      rw [pack_congr (f := j4LimbFn z11 z12 z13 z22 Rj) (g := fun i => z11 * Rj ^ i)
        fun i hi => by simp only [j4LimbFn, hi, ↓reduceIte], hs]
    have p1 : pack 8 (fun i => j4LimbFn z11 z12 z13 z22 Rj (9 + i)) = z12 * hornerSpec 8 Rj := by
      rw [pack_congr (g := fun i => z12 * Rj ^ i) fun i hi => by
        simp only [j4LimbFn, show ¬ (9 + i < 9) by omega, show 9 + i < 17 by omega, ↓reduceIte,
          Nat.add_sub_cancel_left], hs]
    have p2 : pack 8 (fun i => j4LimbFn z11 z12 z13 z22 Rj (9 + (8 + i))) = z12 * hornerSpec 8 Rj := by
      rw [pack_congr (g := fun i => z12 * Rj ^ i) fun i hi => by
        simp only [j4LimbFn, show ¬ (9 + (8 + i) < 9) by omega, show ¬ (9 + (8 + i) < 17) by omega,
          show 9 + (8 + i) < 25 by omega, ↓reduceIte, show 9 + (8 + i) - 17 = i by omega], hs]
    have p3 : pack 7 (fun i => j4LimbFn z11 z12 z13 z22 Rj (9 + (8 + (8 + i)))) = z13 * hornerSpec 7 Rj := by
      rw [pack_congr (g := fun i => z13 * Rj ^ i) fun i hi => by
        simp only [j4LimbFn, show ¬ (9 + (8 + (8 + i)) < 9) by omega, show ¬ (9 + (8 + (8 + i)) < 17) by omega,
          show ¬ (9 + (8 + (8 + i)) < 25) by omega, show 9 + (8 + (8 + i)) < 32 by omega, ↓reduceIte,
          show 9 + (8 + (8 + i)) - 25 = i by omega], hs]
    have p4 : pack 7 (fun i => j4LimbFn z11 z12 z13 z22 Rj (9 + (8 + (8 + (7 + i))))) = z22 * hornerSpec 7 Rj := by
      rw [pack_congr (g := fun i => z22 * Rj ^ i) fun i hi => by
        simp only [j4LimbFn, show ¬ (9 + (8 + (8 + (7 + i))) < 9) by omega,
          show ¬ (9 + (8 + (8 + (7 + i))) < 17) by omega, show ¬ (9 + (8 + (8 + (7 + i))) < 25) by omega,
          show ¬ (9 + (8 + (8 + (7 + i))) < 32) by omega, show 9 + (8 + (8 + (7 + i))) < 39 by omega, ↓reduceIte,
          show 9 + (8 + (8 + (7 + i))) - 32 = i by omega], hs]
    have p5 : pack 7 (fun i => j4LimbFn z11 z12 z13 z22 Rj (9 + (8 + (8 + (7 + (7 + i)))))) = z13 * hornerSpec 7 Rj := by
      rw [pack_congr (g := fun i => z13 * Rj ^ i) fun i hi => by
        simp only [j4LimbFn, show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 9) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 17) by omega, show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 25) by omega,
          show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 32) by omega, show ¬ (9 + (8 + (8 + (7 + (7 + i)))) < 39) by omega,
          ↓reduceIte, show 9 + (8 + (8 + (7 + (7 + i)))) - 39 = i by omega], hs]
    rw [p0, p1, p2, p3, p4, p5]; ring
  rw [hRHS]
  by_cases hRj : Rj = 0
  · simp only [hRj, beq_self_eq_true, ↓reduceIte]
    rw [hornerSpec_zero 7 (by omega), hornerSpec_zero 8 (by omega), hornerSpec_zero 9 (by omega),
      J_XB9_eq, J_XB17_eq, J_XB25_eq, J_XB32_eq, J_XB39_eq]
  · rw [if_neg (by rw [nat_beq_false hRj]; exact Bool.false_ne_true), horner9_eq Rj,
      J_XB9_eq, J_XB17_eq, J_XB25_eq, J_XB32_eq, J_XB39_eq]

private theorem j4LeafNeg_props (Am Em : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE) :
    ∀ cnt c n1 n2 n3, 1 ≤ c → c + cnt ≤ 9 →
      let res := j4LeafNeg Am Em cnt c n1 n2 n3
      res.1 = n1 + ∑ j ∈ Finset.Ico c (c + cnt),
        keptList.countP (fun r => pE r && decide (digNat r 5 = j)) *
          keptList.countP (fun r => pA r && decide (digNat r 5 < j)) ∧
      res.2.1 = n2 + ∑ j ∈ Finset.Ico c (c + cnt),
        keptList.countP (fun r => pE r && decide (digNat r 5 = j)) *
          keptList.countP (fun r => pA r && decide (digNat r 5 < j)) ^ 2 ∧
      res.2.2 = n3 + ∑ j ∈ Finset.Ico c (c + cnt),
        keptList.countP (fun r => pE r && decide (digNat r 5 = j)) *
          keptList.countP (fun r => pA r && decide (digNat r 5 < j)) ^ 3
  | 0, c, n1, n2, n3, _, _ => by simp [j4LeafNeg]
  | n + 1, c, n1, n2, n3, hc1, hcn => by
    have hc8 : c ≤ bgsCap 5 := by change c ≤ 8; omega
    have hAm5 : Am &&& pqP pqLit 5 c = bitsOf keptList (fun r => pA r && decide (digNat r 5 < c)) := by
      rw [hAm, pqP_pqLit (by omega) hc1 hc8, bitsOf_land]
    have hEm5 : Em &&& pqQ pqLit 5 c = bitsOf keptList (fun r => pE r && decide (digNat r 5 = c)) := by
      rw [hEm, pqQ_pqLit (by omega) hc1 hc8, bitsOf_land]
    have hico : Finset.Ico c (c + (n + 1)) = insert c (Finset.Ico (c + 1) (c + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : c ∉ Finset.Ico (c + 1) (c + 1 + n) := by simp only [Finset.mem_Ico]; omega
    rw [j4LeafNeg]; dsimp only
    by_cases hAz : (Am &&& pqP pqLit 5 c) = 0
    · rw [if_pos (beq_iff_eq.mpr hAz)]
      have hA0 : keptList.countP (fun r => pA r && decide (digNat r 5 < c)) = 0 :=
        countP_zero_of_bitsOf_eq_zero (hAm5 ▸ hAz)
      have ih := j4LeafNeg_props Am Em pA pE hAm hEm n (c + 1) n1 n2 n3 (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [ih.1, hico, Finset.sum_insert hnot, hA0, mul_zero, zero_add]
      · rw [ih.2.1, hico, Finset.sum_insert hnot, hA0]; simp
      · rw [ih.2.2, hico, Finset.sum_insert hnot, hA0]; simp
    · rw [if_neg (by rw [nat_beq_false hAz]; exact Bool.false_ne_true)]
      by_cases hEz : (Em &&& pqQ pqLit 5 c) = 0
      · rw [if_pos (beq_iff_eq.mpr hEz)]
        have hE0 : keptList.countP (fun r => pE r && decide (digNat r 5 = c)) = 0 :=
          countP_zero_of_bitsOf_eq_zero (hEm5 ▸ hEz)
        have ih := j4LeafNeg_props Am Em pA pE hAm hEm n (c + 1) n1 n2 n3 (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [ih.1, hico, Finset.sum_insert hnot, hE0, zero_mul, zero_add]
        · rw [ih.2.1, hico, Finset.sum_insert hnot, hE0, zero_mul, zero_add]
        · rw [ih.2.2, hico, Finset.sum_insert hnot, hE0, zero_mul, zero_add]
      · rw [if_neg (by rw [nat_beq_false hEz]; exact Bool.false_ne_true)]
        have hpopE : pop (Em &&& pqQ pqLit 5 c) =
            keptList.countP (fun r => pE r && decide (digNat r 5 = c)) := by
          rw [hEm]; exact pop_and_Q5 hc1 hc8
        have hpopA : pop (Am &&& pqP pqLit 5 c) =
            keptList.countP (fun r => pA r && decide (digNat r 5 < c)) := by
          rw [hAm]; exact pop_and_P (by omega) hc1 hc8
        have ih := j4LeafNeg_props Am Em pA pE hAm hEm n (c + 1)
          (n1 + pop (Em &&& pqQ pqLit 5 c) * pop (Am &&& pqP pqLit 5 c))
          (n2 + pop (Em &&& pqQ pqLit 5 c) * (pop (Am &&& pqP pqLit 5 c) * pop (Am &&& pqP pqLit 5 c)))
          (n3 + pop (Em &&& pqQ pqLit 5 c) * (pop (Am &&& pqP pqLit 5 c) * pop (Am &&& pqP pqLit 5 c) * pop (Am &&& pqP pqLit 5 c)))
          (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [ih.1, hico, Finset.sum_insert hnot, hpopE, hpopA]; ring
        · rw [ih.2.1, hico, Finset.sum_insert hnot, hpopE, hpopA]; ring
        · rw [ih.2.2, hico, Finset.sum_insert hnot, hpopE, hpopA]; ring

def j4BaseSpec (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) : Int :=
  let Δ : Nat → Int := fun v =>
    (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v -
      ∑ c ∈ Finset.Ico 1 9, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
        (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ v
  Δ v1 * Δ v2 * (Rj : Int) ^ (m - v1 - v2)

section
attribute [local irreducible] j4LeafNeg pop pmul horner9 J_XB9 J_XB17 J_XB25 J_XB32 J_XB39 pack

theorem j4Leaf_vecBound (Am Em Rj : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE) (hRj : Rj ≤ 30 * 2300) :
    VecBound 46 (j4Leaf Am Em Rj) J4_LEAF_BOUND (jSpecOf (j4BaseSpec pA pE Rj)) := by
  by_cases hze : (Am == 0 || Em == 0) = true
  · unfold j4Leaf; rw [if_pos hze]
    have hz : keptList.countP pA = 0 ∨ keptList.countP pE = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp hze with hA0 | hE0
      · left; exact countP_zero_of_bitsOf_eq_zero (hAm ▸ beq_iff_eq.mp hA0)
      · right; exact countP_zero_of_bitsOf_eq_zero (hEm ▸ beq_iff_eq.mp hE0)
    refine vecBound_congr (vecBound_zero 46 J4_LEAF_BOUND) fun i _ => ?_
    unfold jSpecOf j4BaseSpec
    have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
    rcases hz with hA0 | hE0
    · have ha0' : ∀ r ∈ keptList, pA r = false := fun r hr => by
        by_contra ht
        have := List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
        omega
      have hc0 : ∀ c, keptList.countP (fun r => pA r && decide (digNat r 5 < c)) = 0 := fun c =>
        List.countP_eq_zero.mpr fun r hr => by simp [ha0' r hr]
      simp [hA0, hc0, Nat.ne_of_gt hv1]
    · have he0' : ∀ r ∈ keptList, pE r = false := fun r hr => by
        by_contra ht
        have := List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
        omega
      have hc0 : ∀ c, keptList.countP (fun r => pE r && decide (digNat r 5 = c)) = 0 := fun c =>
        List.countP_eq_zero.mpr fun r hr => by simp [he0' r hr]
      simp [hE0, hc0]
  · have hpopE : pop Em = keptList.countP pE := by
      rw [hEm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpopA : pop Am = keptList.countP pA := by
      rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpE_le : pop Em ≤ 2300 := by rw [hpopE]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hn := j4LeafNeg_props Am Em pA pE hAm hEm 8 1 0 0 0 (by omega) (by omega)
    dsimp only at hn
    simp only [Nat.zero_add, show 1 + 8 = 9 by rfl] at hn
    rcases hn_val : j4LeafNeg Am Em 8 1 0 0 0 with ⟨n1, n2, n3⟩
    rw [hn_val] at hn
    dsimp only at hn
    have hcnt_le : ∀ (q : Nat → Bool), keptList.countP q ≤ 2300 := fun q =>
      le_trans List.countP_le_length (by rw [keptList_length])
    have hsum_le : ∀ v, (∑ j ∈ Finset.Ico 1 9,
        keptList.countP (fun r => pE r && decide (digNat r 5 = j)) *
          keptList.countP (fun r => pA r && decide (digNat r 5 < j)) ^ v) ≤ 8 * 2300 * 2300 ^ v := by
      intro v
      calc ∑ j ∈ Finset.Ico 1 9, _ ≤ ∑ _j ∈ Finset.Ico 1 9, 2300 * 2300 ^ v := by
            apply Finset.sum_le_sum; intro j _
            exact Nat.mul_le_mul (hcnt_le _) (Nat.pow_le_pow_left (hcnt_le _) v)
        _ = 8 * (2300 * 2300 ^ v) := by rw [Finset.sum_const, Nat.card_Ico]; simp
        _ = 8 * 2300 * 2300 ^ v := by ring
    have hn1B : n1 ≤ 9 * 2300 * 2300 ^ 1 := by
      rw [hn.1]; have := hsum_le 1; simp only [pow_one] at this ⊢; omega
    have hn2B : n2 ≤ 9 * 2300 * 2300 ^ 2 := by rw [hn.2.1]; have := hsum_le 2; omega
    have hn3B : n3 ≤ 9 * 2300 * 2300 ^ 3 := by rw [hn.2.2]; have := hsum_le 3; omega
    let em := pop Em
    let a0 := pop Am
    let a02 := a0 * a0
    let a03 := a02 * a0
    let p1 := em * a0
    let p2 := em * a02
    let p3 := em * a03
    have hp1B : p1 ≤ 9 * 2300 * 2300 ^ 1 := by
      dsimp [p1, em, a0]; calc pop Em * pop Am ≤ 2300 * 2300 := Nat.mul_le_mul hpE_le hpA_le
        _ ≤ 9 * 2300 * 2300 ^ 1 := by decide
    have hp2B : p2 ≤ 9 * 2300 * 2300 ^ 2 := by
      dsimp [p2, em, a02, a0]; rw [← pow_two (pop Am)]
      calc pop Em * pop Am ^ 2 ≤ 2300 * 2300 ^ 2 := Nat.mul_le_mul hpE_le (Nat.pow_le_pow_left hpA_le 2)
        _ ≤ 9 * 2300 * 2300 ^ 2 := by decide
    have hp3B : p3 ≤ 9 * 2300 * 2300 ^ 3 := by
      dsimp [p3, em, a03, a02, a0]; rw [show (pop Am * pop Am) * pop Am = pop Am ^ 3 by ring]
      calc pop Em * pop Am ^ 3 ≤ 2300 * 2300 ^ 3 := Nat.mul_le_mul hpE_le (Nat.pow_le_pow_left hpA_le 3)
        _ ≤ 9 * 2300 * 2300 ^ 3 := by decide
    let z11 := pmul (p1, n1) (p1, n1)
    let z12 := pmul (p1, n1) (p2, n2)
    let z13 := pmul (p1, n1) (p3, n3)
    let z22 := pmul (p2, n2) (p2, n2)
    have hz11B := pmul_bound (a := (p1, n1)) (b := (p1, n1)) hp1B hn1B hp1B hn1B
    have hz12B := pmul_bound (a := (p1, n1)) (b := (p2, n2)) hp1B hn1B hp2B hn2B
    have hz13B := pmul_bound (a := (p1, n1)) (b := (p3, n3)) hp1B hn1B hp3B hn3B
    have hz22B := pmul_bound (a := (p2, n2)) (b := (p2, n2)) hp2B hn2B hp2B hn2B
    have hj4_pack : ∀ (em' a0' m1 m2 m3 : Nat),
        let a02' := a0' * a0'; let a03' := a02' * a0'
        let p1' := em' * a0'; let p2' := em' * a02'; let p3' := em' * a03'
        let z11' := pmul (p1', m1) (p1', m1); let z12' := pmul (p1', m1) (p2', m2)
        let z13' := pmul (p1', m1) (p3', m3); let z22' := pmul (p2', m2) (p2', m2)
        (let (s7, s8, s9) := if Rj == 0 then (1, 1, 1) else horner9 (Rj * XB)
         (z11'.1 * s9 + J_XB9 * (z12'.1 * s8) + J_XB17 * (z12'.1 * s8) +
            J_XB25 * (z13'.1 * s7) + J_XB32 * (z22'.1 * s7) + J_XB39 * (z13'.1 * s7),
          z11'.2 * s9 + J_XB9 * (z12'.2 * s8) + J_XB17 * (z12'.2 * s8) +
            J_XB25 * (z13'.2 * s7) + J_XB32 * (z22'.2 * s7) + J_XB39 * (z13'.2 * s7))) =
        (pack 46 (j4LimbFn z11'.1 z12'.1 z13'.1 z22'.1 Rj),
         pack 46 (j4LimbFn z11'.2 z12'.2 z13'.2 z22'.2 Rj)) :=
      fun _ _ _ _ _ => Prod.ext (j4Pack_eq _ _ _ _ Rj) (j4Pack_eq _ _ _ _ Rj)
    have hj4_pair : j4Leaf Am Em Rj =
        (pack 46 (j4LimbFn z11.1 z12.1 z13.1 z22.1 Rj),
         pack 46 (j4LimbFn z11.2 z12.2 z13.2 z22.2 Rj)) := by
      rw [j4Leaf, if_neg hze, hn_val]
      rcases hss : (if (Rj == 0) = true then (1, 1, 1) else horner9 (Rj * XB)) with ⟨s7, s8, s9⟩
      have hhp := hj4_pack (pop Em) (pop Am) n1 n2 n3
      rw [hss] at hhp
      dsimp only [em, a0, a02, a03, p1, p2, p3, z11, z12, z13, z22] at hhp ⊢
      exact hhp
    refine ⟨j4LimbFn z11.1 z12.1 z13.1 z22.1 Rj, j4LimbFn z11.2 z12.2 z13.2 z22.2 Rj,
      ?_, ?_, congrArg Prod.fst hj4_pair,
      congrArg Prod.snd hj4_pair, ?_⟩
    · intro i _
      unfold j4LimbFn J4_LEAF_BOUND jSlotV1 jSlotV2 jSlotM
      by_cases h1 : i < 9
      · simp only [h1, show i < 17 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.mul_le_mul (le_trans hz11B.1 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
      · by_cases h2 : i < 17
        · simp only [h1, h2, ↓reduceIte, show i - 6 - 1 - 2 = i - 9 by omega]
          exact Nat.mul_le_mul (le_trans hz12B.1 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
        · by_cases h3 : i < 25
          · simp only [h1, h2, h3, ↓reduceIte, show i - 14 - 2 - 1 = i - 17 by omega]
            exact Nat.mul_le_mul (le_trans hz12B.1 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
          · by_cases h4 : i < 32
            · simp only [h1, h2, h3, h4, ↓reduceIte, show i - 21 - 1 - 3 = i - 25 by omega]
              exact Nat.mul_le_mul (le_trans hz13B.1 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
            · by_cases h5 : i < 39
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 28 - 2 - 2 = i - 32 by omega]
                exact Nat.mul_le_mul (le_trans hz22B.1 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 35 - 3 - 1 = i - 39 by omega]
                exact Nat.mul_le_mul (le_trans hz13B.1 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
    · intro i _
      unfold j4LimbFn J4_LEAF_BOUND jSlotV1 jSlotV2 jSlotM
      by_cases h1 : i < 9
      · simp only [h1, show i < 17 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.mul_le_mul (le_trans hz11B.2 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
      · by_cases h2 : i < 17
        · simp only [h1, h2, ↓reduceIte, show i - 6 - 1 - 2 = i - 9 by omega]
          exact Nat.mul_le_mul (le_trans hz12B.2 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
        · by_cases h3 : i < 25
          · simp only [h1, h2, h3, ↓reduceIte, show i - 14 - 2 - 1 = i - 17 by omega]
            exact Nat.mul_le_mul (le_trans hz12B.2 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
          · by_cases h4 : i < 32
            · simp only [h1, h2, h3, h4, ↓reduceIte, show i - 21 - 1 - 3 = i - 25 by omega]
              exact Nat.mul_le_mul (le_trans hz13B.2 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
            · by_cases h5 : i < 39
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 28 - 2 - 2 = i - 32 by omega]
                exact Nat.mul_le_mul (le_trans hz22B.2 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 35 - 3 - 1 = i - 39 by omega]
                exact Nat.mul_le_mul (le_trans hz13B.2 (le_of_eq (by ring))) (Nat.pow_le_pow_left hRj _)
    · intro i _
      have hΔ1 : (p1 : Int) - (n1 : Int) = (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ 1 -
          ∑ c ∈ Finset.Ico 1 9, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
            (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ 1 := by
        dsimp [p1, em, a0]; rw [hpopE, hpopA, hn.1]; push_cast; simp only [pow_one]
      have hΔ2 : (p2 : Int) - (n2 : Int) = (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ 2 -
          ∑ c ∈ Finset.Ico 1 9, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
            (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ 2 := by
        dsimp [p2, em, a02, a0]; rw [hpopE, hpopA, hn.2.1]; push_cast; congr 1; ring
      have hΔ3 : (p3 : Int) - (n3 : Int) = (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ 3 -
          ∑ c ∈ Finset.Ico 1 9, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
            (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ 3 := by
        dsimp [p3, em, a03, a02, a0]; rw [hpopE, hpopA, hn.2.2]; push_cast; congr 1; ring
      unfold j4LimbFn jSpecOf j4BaseSpec jSlotV1 jSlotV2 jSlotM
      by_cases h1 : i < 9
      · simp only [h1, show i < 17 by omega, ↓reduceIte, show i + 2 - 1 - 1 = i by omega]; push_cast; rw [← sub_mul]; dsimp only [z11]; rw [pmul_val, hΔ1]
      · by_cases h2 : i < 17
        · simp only [h1, h2, ↓reduceIte, show i - 6 - 1 - 2 = i - 9 by omega]; push_cast; rw [← sub_mul]; dsimp only [z12]; rw [pmul_val, hΔ1, hΔ2]
        · by_cases h3 : i < 25
          · simp only [h1, h2, h3, ↓reduceIte, show i - 14 - 2 - 1 = i - 17 by omega]; push_cast; rw [← sub_mul]; dsimp only [z12]; rw [pmul_val, hΔ1, hΔ2]; ring
          · by_cases h4 : i < 32
            · simp only [h1, h2, h3, h4, ↓reduceIte, show i - 21 - 1 - 3 = i - 25 by omega]; push_cast; rw [← sub_mul]; dsimp only [z13]; rw [pmul_val, hΔ1, hΔ3]
            · by_cases h5 : i < 39
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 28 - 2 - 2 = i - 32 by omega]; push_cast; rw [← sub_mul]; dsimp only [z22]; rw [pmul_val, hΔ2]
              · simp only [h1, h2, h3, h4, h5, ↓reduceIte, show i - 35 - 3 - 1 = i - 39 by omega]; push_cast; rw [← sub_mul]; dsimp only [z13]; rw [pmul_val, hΔ1, hΔ3]; ring

end

end J4Leaf

/-! ### 6. Low branch recursion `jLowStepSpec`, `jLowBranch_vecBound`, and bridge to `ieJSum` -/

def jLowBase (d : Fin 5) (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) : Int :=
  if d.val < 4 then
    convEvalSpec Rj (fun v k => hStepSpec (d.val + 1) pA pE 0 v k) m v1 v2
  else
    j4BaseSpec pA pE Rj m v1 v2

def jLowStepSpec (d : Fin 5) (k : Nat) (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) : Int :=
  if hk : k < d.val then
    jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA) m v1 v2 -
    ∑ c ∈ Finset.Icc 1 (bgsCap k),
      (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
         (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
       jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
         (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2)
  else
    jLowBase d pA pE Rj m v1 v2
termination_by d.val - k

theorem jLowStepSpec_base {d : Fin 5} (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) :
    jLowStepSpec d d.val pA pE Rj m v1 v2 = jLowBase d pA pE Rj m v1 v2 := by
  rw [jLowStepSpec, dif_neg (by omega)]

theorem jLowStepSpec_lt {d : Fin 5} {k : Nat} (hk : k < d.val) (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) :
    jLowStepSpec d k pA pE Rj m v1 v2 =
      jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA) m v1 v2 -
      ∑ c ∈ Finset.Icc 1 (bgsCap k),
        (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
         jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2) := by
  rw [jLowStepSpec, dif_pos hk]

def jRemWt (d k : Nat) : Nat := ∑ j ∈ Finset.Ico k d, wt5 j

theorem jRemWt_self (d : Nat) : jRemWt d d = 0 := by simp [jRemWt]

theorem jRemWt_step {d k : Nat} (hk : k < d) : wt5 k + jRemWt d (k + 1) = jRemWt d k := by
  unfold jRemWt
  have hico : Finset.Ico k d = insert k (Finset.Ico (k + 1) d) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : k ∉ Finset.Ico (k + 1) d := by simp only [Finset.mem_Ico]; omega
  rw [hico, Finset.sum_insert hnot]

theorem jRemWt_le_30 : ∀ d : Fin 5, ∀ k : Fin 5, jRemWt d.val k.val ≤ 30 := by decide

section LowMask
attribute [local irreducible] BASE320 XB keptRanks tbLit pqLit bgsUnrank

theorem jLowStepSpec_zero_left (d : Fin 5) {k : Nat} (hk : k ≤ d.val) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (Rj m v1 v2 : Nat) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) :
    jLowStepSpec d k pA pE Rj m v1 v2 = 0 := by
  induction rem : d.val - k generalizing k pA pE Rj with
  | zero =>
    have hkd : k = d.val := by omega
    subst hkd; rw [jLowStepSpec_base]; unfold jLowBase
    split_ifs
    · unfold convEvalSpec
      apply Finset.sum_eq_zero; intro j _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro k1 _
      dsimp only; rw [hStepSpec_zero_left (k := d.val + 1) (by omega) hA 0 v1 k1 hv1, mul_zero, zero_mul]
    · unfold j4BaseSpec
      have ha0' : ∀ r ∈ keptList, pA r = false := fun r hr => by
        by_contra ht
        have := List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
        omega
      have hc0 : ∀ c, keptList.countP (fun r => pA r && decide (digNat r 5 < c)) = 0 := fun c =>
        List.countP_eq_zero.mpr fun r hr => by simp [ha0' r hr]
      simp [hA, hc0, Nat.ne_of_gt hv1]
  | succ rem' ih =>
    have hkd : k < d.val := by omega
    rw [jLowStepSpec_lt hkd]
    have ha0' : ∀ r ∈ keptList, pA r = false := fun r hr => by
      by_contra ht
      have := List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (pE := pE) (by omega) hA (Rj + wt5 k * keptList.countP pA) (by omega)
    have hs : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
         jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc0 : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 :=
        List.countP_eq_zero.mpr fun r hr => by simp [ha0' r hr]
      rw [ih (k := k + 1) (pE := fun r => pE r && decide (digNat r k ≤ c)) (by omega) hc0 Rj (by omega),
        ih (k := k + 1) (pE := fun r => pE r && decide (digNat r k < c)) (by omega) hc0 Rj (by omega), sub_self]
    rw [h0, hs, sub_zero]

theorem jLowStepSpec_zero_right (d : Fin 5) {k : Nat} (hk : k ≤ d.val) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (Rj m v1 v2 : Nat) :
    jLowStepSpec d k pA pE Rj m v1 v2 = 0 := by
  induction rem : d.val - k generalizing k pA pE Rj with
  | zero =>
    have hkd : k = d.val := by omega
    subst hkd; rw [jLowStepSpec_base]; unfold jLowBase
    split_ifs
    · unfold convEvalSpec
      apply Finset.sum_eq_zero; intro j _
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro k1 _
      dsimp only; rw [hStepSpec_zero_right (k := d.val + 1) (by omega) hE 0 v1 k1, mul_zero, zero_mul]
    · unfold j4BaseSpec
      have he0' : ∀ r ∈ keptList, pE r = false := fun r hr => by
        by_contra ht
        have := List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
        omega
      have hc0 : ∀ c, keptList.countP (fun r => pE r && decide (digNat r 5 = c)) = 0 := fun c =>
        List.countP_eq_zero.mpr fun r hr => by simp [he0' r hr]
      simp [hE, hc0]
  | succ rem' ih =>
    have hkd : k < d.val := by omega
    rw [jLowStepSpec_lt hkd]
    have he0' : ∀ r ∈ keptList, pE r = false := fun r hr => by
      by_contra ht
      have := List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (pA := pA) (by omega) hE (Rj + wt5 k * keptList.countP pA) (by omega)
    have hs : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
         jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
           (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc1 : keptList.countP (fun r => pE r && decide (digNat r k ≤ c)) = 0 :=
        List.countP_eq_zero.mpr fun r hr => by simp [he0' r hr]
      have hc2 : keptList.countP (fun r => pE r && decide (digNat r k < c)) = 0 :=
        List.countP_eq_zero.mpr fun r hr => by simp [he0' r hr]
      rw [ih (k := k + 1) (pA := fun r => pA r && decide (digNat r k < c)) (by omega) hc1 Rj (by omega),
        ih (k := k + 1) (pA := fun r => pA r && decide (digNat r k < c)) (by omega) hc2 Rj (by omega), sub_self]
    rw [h0, hs, sub_zero]

private theorem jSpecOf_zero_left (d : Fin 5) {k : Nat} (hk : k ≤ d.val) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (Rj i : Nat) :
    jSpecOf (jLowStepSpec d k pA pE Rj) i = 0 := by
  unfold jSpecOf
  have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
  have hv2 : 1 ≤ jSlotV2 i := by unfold jSlotV2; split_ifs <;> omega
  exact jLowStepSpec_zero_left d hk hA Rj _ _ _ hv1 hv2

private theorem jSpecOf_zero_right (d : Fin 5) {k : Nat} (hk : k ≤ d.val) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (Rj i : Nat) :
    jSpecOf (jLowStepSpec d k pA pE Rj) i = 0 :=
  jLowStepSpec_zero_right d hk hE Rj _ _ _

private theorem jLowBranch_vecBound (d : Fin 5) {k : Nat} (hk : k < d.val)
    {next : Nat → Nat → Nat → Nat × Nat} {Bnext : Nat → Nat}
    (hnext : ∀ Am Em Rj pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      Rj ≤ (30 - jRemWt d.val (k + 1)) * 2300 →
      VecBound 46 (next Am Em Rj) Bnext (jSpecOf (jLowStepSpec d (k + 1) pA pE Rj)))
    (c u Am Em Rj : Nat) (hc : c ≤ bgsCap k) (hu : u ≤ 1)
    (pA pE : Nat → Bool) (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hRj : Rj ≤ (30 - jRemWt d.val k) * 2300) :
    VecBound 46 (jLowBranch k next c u Am Em Rj) Bnext
      (if c == 0 then
        jSpecOf (jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA))
      else if u == 0 then
        fun i => - jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k ≤ c)) Rj) i
      else
        jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k < c)) Rj)) := by
  have hk6 : k < 6 := by omega
  have hrw : jRemWt d.val k ≤ 30 := jRemWt_le_30 d ⟨k, by omega⟩
  unfold jLowBranch
  by_cases hc0 : c = 0
  · simp only [beq_iff_eq.mpr hc0, ↓reduceIte]
    have hpopA : pop Am = keptList.countP pA := by rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hw := jRemWt_step hk
    have hRj' : Rj + wt5 k * pop Am ≤ (30 - jRemWt d.val (k + 1)) * 2300 := by
      have hm := Nat.mul_le_mul_left (wt5 k) hpA_le; omega
    simpa only [hpopA] using hnext Am Em (Rj + wt5 k * pop Am) pA pE hAm hEm hRj'
  · rw [if_neg (by rw [nat_beq_false hc0]; exact Bool.false_ne_true)]
    have hc1 : 1 ≤ c := by omega
    have hw := jRemWt_step hk
    have hRj' : Rj ≤ (30 - jRemWt d.val (k + 1)) * 2300 :=
      le_trans hRj (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by omega) _))
    have hAm1 : Am &&& pqP pqLit k c = bitsOf keptList (fun r => pA r && decide (digNat r k < c)) := by
      rw [hAm, pqP_pqLit hk6 hc1 hc, bitsOf_land]
    have hcu_le : c - u ≤ bgsCap k := by omega
    have hEm1 : Em &&& pqLE pqLit tbLit.ones k (c - u) =
        bitsOf keptList (fun r => pE r && decide (digNat r k ≤ c - u)) := by
      rw [hEm, pqLE_pqLit hk6 hcu_le, bitsOf_land]
    have hb_if : (if (u == 0) = true then
        fun i => - jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k ≤ c)) Rj) i
        else
        jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k < c)) Rj)) =
        fun i => (if u = 0 then (-1 : Int) else 1) *
          jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c - u)) Rj) i := by
      rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
      · simp
      · simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show ¬ ((1 : Nat) = 0) by omega, one_mul]
        funext i; congr 3; funext r; congr 2; apply propext; constructor <;> intro h <;> omega
    have hc_false : (c == 0) = false := nat_beq_false hc0
    rw [if_neg (c := (c == 0) = true) (by rw [hc_false]; exact Bool.false_ne_true)]
    by_cases hze : (Am &&& pqP pqLit k c == 0 || Em &&& pqLE pqLit tbLit.ones k (c - u) == 0) = true
    · rw [if_pos hze]
      have hz : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 ∨
          keptList.countP (fun r => pE r && decide (digNat r k ≤ c - u)) = 0 := by
        rcases Bool.or_eq_true _ _ |>.mp hze with hA0 | hE0
        · left; exact countP_zero_of_bitsOf_eq_zero (hAm1 ▸ beq_iff_eq.mp hA0)
        · right; exact countP_zero_of_bitsOf_eq_zero (hEm1 ▸ beq_iff_eq.mp hE0)
      refine vecBound_congr (vecBound_zero 46 Bnext) fun i _ => ?_
      rw [hb_if]; dsimp only
      rcases hz with hA0 | hE0
      · rw [jSpecOf_zero_left d (k := k + 1) (by omega) hA0 Rj i, mul_zero]
      · rw [jSpecOf_zero_right d (k := k + 1) (by omega) hE0 Rj i, mul_zero]
    · rw [if_neg hze]
      have hres := hnext _ _ Rj _ _ hAm1 hEm1 hRj'
      by_cases hu0 : u = 0
      · subst hu0
        simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero]
        exact vecBound_swap hres
      · have hu1 : u = 1 := by omega
        subst hu1
        simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vecBound_congr hres fun i _ => ?_
        congr 3; funext r; congr 2; apply propext; constructor <;> intro h <;> omega

private theorem branchList_length_cap (cap : Nat) : (branchList cap).length = 2 * cap + 1 := by
  induction cap with
  | zero => rfl
  | succ c ih => simp only [branchList, List.length_append, List.length_cons, List.length_nil, ih]; omega

private theorem mem_branchList : ∀ cap b, b ∈ branchList cap → b.1 ≤ cap ∧ b.2 ≤ 1
  | 0, b, hb => by simp only [branchList, List.mem_singleton] at hb; subst hb; exact ⟨le_rfl, by omega⟩
  | c + 1, b, hb => by
    simp only [branchList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | rfl | rfl
    · have ih := mem_branchList c b h; exact ⟨by omega, ih.2⟩
    · exact ⟨le_rfl, by omega⟩
    · exact ⟨le_rfl, by omega⟩

private theorem list_sum_branchList (a : Int) (f : Nat → Nat → Int) :
    ∀ n, (List.map (fun x : Nat × Nat => if x.1 == 0 then a else if x.2 == 0 then - f x.1 0 else f x.1 1)
      (branchList n)).sum = a - ∑ c ∈ Finset.Icc 1 n, (f c 0 - f c 1)
  | 0 => by simp [branchList]
  | n + 1 => by
    rw [branchList, List.map_append, List.sum_append, list_sum_branchList a f n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hne : (n + 1 == 0) = false := nat_beq_false (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, show ((1 : Nat) == 0) = false from rfl]
    have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    rw [hi, Finset.sum_insert hnot]; ring

private theorem jLowFold_vecBound (d : Fin 5) {k : Nat} (hk : k < d.val)
    {next : Nat → Nat → Nat → Nat × Nat} {Bnext : Nat → Nat}
    (hnext : ∀ Am Em Rj pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      Rj ≤ (30 - jRemWt d.val (k + 1)) * 2300 →
      VecBound 46 (next Am Em Rj) Bnext (jSpecOf (jLowStepSpec d (k + 1) pA pE Rj)))
    (Am Em Rj : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hRj : Rj ≤ (30 - jRemWt d.val k) * 2300) :
    VecBound 46
      ((branchList (bgsCap k)).foldl (fun acc b => pairAdd acc (jLowBranch k next b.1 b.2 Am Em Rj)) (0, 0))
      (fun i => (2 * bgsCap k + 1) * Bnext i)
      (jSpecOf (jLowStepSpec d k pA pE Rj)) := by
  have hmem : ∀ b ∈ branchList (bgsCap k), b.1 ≤ bgsCap k ∧ b.2 ≤ 1 :=
    mem_branchList (bgsCap k)
  have hterm : ∀ b ∈ branchList (bgsCap k),
      VecBound 46 (jLowBranch k next b.1 b.2 Am Em Rj) Bnext
        (if b.1 == 0 then
          jSpecOf (jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA))
        else if b.2 == 0 then
          fun i => - jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < b.1))
            (fun r => pE r && decide (digNat r k ≤ b.1)) Rj) i
        else
          jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < b.1))
            (fun r => pE r && decide (digNat r k < b.1)) Rj)) := by
    intro b hb; obtain ⟨h1, h2⟩ := hmem b hb
    exact jLowBranch_vecBound d hk hnext b.1 b.2 Am Em Rj h1 h2 pA pE hAm hEm hRj
  have hfold := vecBound_foldl_const (branchList (bgsCap k)) 46 _ Bnext _ hterm
  rw [branchList_length_cap] at hfold
  refine vecBound_congr hfold fun i _ => ?_
  have hf := list_sum_branchList
    (jSpecOf (jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA)) i)
    (fun c u => if u = 0 then jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
        (fun r => pE r && decide (digNat r k ≤ c)) Rj) i
      else jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
        (fun r => pE r && decide (digNat r k < c)) Rj) i) (bgsCap k)
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega] at hf
  have hmap : (List.map (fun x : Nat × Nat => (if (x.1 == 0) = true then
        jSpecOf (jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA))
      else if (x.2 == 0) = true then fun i => - jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < x.1))
        (fun r => pE r && decide (digNat r k ≤ x.1)) Rj) i
      else jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < x.1))
        (fun r => pE r && decide (digNat r k < x.1)) Rj)) i) (branchList (bgsCap k))).sum =
      (List.map (fun x : Nat × Nat => if x.1 == 0 then
        jSpecOf (jLowStepSpec d (k + 1) pA pE (Rj + wt5 k * keptList.countP pA)) i
      else if x.2 == 0 then - jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < x.1))
        (fun r => pE r && decide (digNat r k ≤ x.1)) Rj) i
      else jSpecOf (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < x.1))
        (fun r => pE r && decide (digNat r k < x.1)) Rj) i) (branchList (bgsCap k))).sum := by
    congr 1; apply List.map_congr_left; intro x _; split_ifs <;> rfl
  rw [hmap, hf]
  unfold jSpecOf; rw [jLowStepSpec_lt hk]

end LowMask

/-! ### 7. Top-level `j0..j4` VecBound + `jLowStepSpec_eq_ieJSum` -/

section TopBridges
attribute [local irreducible] BASE320 XB keptRanks tbLit pqLit bgsUnrank

private theorem ones_bitsOf : tbLit.ones = bitsOf keptList (fun _ => true) := tbLit_valid.1

private theorem jLowStepSpec_top_eq_conv (d : Fin 5) (hd : d.val < 4)
    (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) :
    jLowStepSpec d d.val pA pE Rj m v1 v2 =
      convEvalSpec Rj (fun v k => hStepSpec (d.val + 1) pA pE 0 v k) m v1 v2 := by
  rw [jLowStepSpec_base]; unfold jLowBase; rw [if_pos hd]

private theorem jLowStepSpec_4_eq_j4Base (pA pE : Nat → Bool) (Rj m v1 v2 : Nat) :
    jLowStepSpec ⟨4, by decide⟩ 4 pA pE Rj m v1 v2 = j4BaseSpec pA pE Rj m v1 v2 := by
  unfold jLowStepSpec; rw [dif_neg (by decide)]; unfold jLowBase; rw [if_neg (by decide)]

theorem j0Run_vecBound :
    VecBound 46 j0Run J_LIMB_BOUND (jSpecOf (jLowStepSpec ⟨0, by omega⟩ 0 (fun _ => true) (fun _ => true) 0)) := by
  unfold j0Run
  have h1 := hStep1_vecBound tbLit.ones tbLit.ones 0 (fun _ => true) (fun _ => true) ones_bitsOf ones_bitsOf (Nat.zero_le _)
  have hc := combineJ46_vecBound (Rj := 0) (Nat.zero_le _) h1
  refine vecBound_mono (fun i _ => ?_) (vecBound_congr hc fun i _ => ?_)
  · unfold J_LIMB_BOUND; exact Nat.le_mul_of_pos_left _ (by decide)
  · unfold jSpecOf; exact (jLowStepSpec_top_eq_conv ⟨0, by decide⟩ (by decide) _ _ 0 _ _ _).symm

theorem j1EvalList_vecBound :
    VecBound 46 (j1EvalList j1All) J_LIMB_BOUND
      (jSpecOf (jLowStepSpec ⟨1, by omega⟩ 0 (fun _ => true) (fun _ => true) 0)) := by
  have hj1 : j1EvalList j1All = (branchList (bgsCap 0)).foldl (fun acc b => pairAdd acc
      (jLowBranch 0 (fun A1 E1 R1 => combineJ46 R1 (hStep2 A1 E1 0)) b.1 b.2 tbLit.ones tbLit.ones 0)) (0, 0) := rfl
  rw [hj1]
  have hfold := jLowFold_vecBound ⟨1, by omega⟩ (k := 0) (by simp)
    (next := fun A1 E1 R1 => combineJ46 R1 (hStep2 A1 E1 0))
    (Bnext := fun i => convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i))
    (fun A1 E1 R1 pA1 pE1 hA1 hE1 hR1 => by
      have h2 := hStep2_vecBound A1 E1 0 pA1 pE1 hA1 hE1 (Nat.zero_le _)
      have hc := combineJ46_vecBound (le_trans hR1 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) h2
      refine vecBound_congr hc fun i _ => ?_
      unfold jSpecOf; exact (jLowStepSpec_top_eq_conv ⟨1, by decide⟩ (by decide) pA1 pE1 R1 _ _ _).symm)
    tbLit.ones tbLit.ones 0 (fun _ => true) (fun _ => true) ones_bitsOf ones_bitsOf (Nat.zero_le _)
  refine vecBound_mono (fun i _ => ?_) hfold
  unfold J_LIMB_BOUND; have hc : 2 * bgsCap 0 + 1 = 11 := rfl; rw [hc]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem jLowBranch_foldl (k : Nat) {α : Type} (l : List α)
    (g : α → Nat → Nat → Nat → Nat × Nat) (c u Am Em Rj : Nat) :
    jLowBranch k (fun A E R => l.foldl (fun acc a => pairAdd acc (g a A E R)) (0, 0)) c u Am Em Rj =
      l.foldl (fun acc a => pairAdd acc (jLowBranch k (g a) c u Am Em Rj)) (0, 0) := by
  unfold jLowBranch
  by_cases hc : c = 0
  · simp only [beq_iff_eq.mpr hc, ↓reduceIte]
  · have hcb : (c == 0) = false := nat_beq_false hc
    simp only [hcb, Bool.false_eq_true, ↓reduceIte]
    by_cases hze : (Am &&& pqP pqLit k c == 0 || Em &&& pqLE pqLit tbLit.ones k (c - u) == 0) = true
    · simp only [hze, ↓reduceIte]
      exact (foldl_pairAdd_zero l).symm
    · simp only [hze, ↓reduceIte]
      by_cases hu : u = 0
      · simp only [hu, beq_self_eq_true, ↓reduceIte]
        exact pairSwap_foldl_pairAdd l _
      · have hub : (u == 0) = false := nat_beq_false hu
        simp only [hub, Bool.false_eq_true, ↓reduceIte]

private theorem foldl_flatMap_pairAdd {α β : Type} (l1 : List α) (l2 : α → List β) (f : β → Nat × Nat) :
    (l1.flatMap l2).foldl (fun acc x => pairAdd acc (f x)) (0, 0) =
      l1.foldl (fun acc a => pairAdd acc ((l2 a).foldl (fun acc2 b => pairAdd acc2 (f b)) (0, 0))) (0, 0) := by
  induction l1 with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, foldl_pairAdd_append, foldl_pairAdd_init, ih, List.foldl_cons]
    rw [foldl_pairAdd_init (init := pairAdd (0, 0) ((l2 a).foldl (fun acc2 b => pairAdd acc2 (f b)) (0, 0)))]

theorem j2EvalList_vecBound :
    VecBound 46 (j2EvalList f2Lvl2All) J_LIMB_BOUND
      (jSpecOf (jLowStepSpec ⟨2, by omega⟩ 0 (fun _ => true) (fun _ => true) 0)) := by
  unfold j2EvalList f2Lvl2All
  have hfold0 := jLowFold_vecBound ⟨2, by omega⟩ (k := 0) (by simp)
    (next := fun A1 E1 R1 => (branchList (bgsCap 1)).foldl (fun acc b1 => pairAdd acc
      (jLowBranch 1 (fun A2 E2 R2 => combineJ46 R2 (hStep3 A2 E2 0)) b1.1 b1.2 A1 E1 R1)) (0, 0))
    (Bnext := fun i => (2 * bgsCap 1 + 1) * convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i))
    (fun A1 E1 R1 pA1 pE1 hA1 hE1 hR1 =>
      jLowFold_vecBound ⟨2, by omega⟩ (k := 1) (by simp)
        (Bnext := fun i => convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i))
        (fun A2 E2 R2 pA2 pE2 hA2 hE2 hR2 => by
          have hc := combineJ46_vecBound (le_trans hR2 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
            (hStep3_vecBound A2 E2 0 pA2 pE2 hA2 hE2 (Nat.zero_le _))
          refine vecBound_congr hc fun i _ => ?_
          unfold jSpecOf; exact (jLowStepSpec_top_eq_conv ⟨2, by decide⟩ (by decide) pA2 pE2 R2 _ _ _).symm)
        A1 E1 R1 pA1 pE1 hA1 hE1 hR1)
    tbLit.ones tbLit.ones 0 (fun _ => true) (fun _ => true) ones_bitsOf ones_bitsOf (Nat.zero_le _)
  have hev : (List.foldl (fun acc it => pairAdd acc (j2EvalLvl2 it)) (0, 0)
        ((branchList 5).flatMap fun b0 => (branchList 6).map fun b1 => (b0, b1))) =
      (branchList (bgsCap 0)).foldl (fun acc b0 => pairAdd acc (jLowBranch 0 (fun A1 E1 R1 =>
        (branchList (bgsCap 1)).foldl (fun acc1 b1 => pairAdd acc1
          (jLowBranch 1 (fun A2 E2 R2 => combineJ46 R2 (hStep3 A2 E2 0)) b1.1 b1.2 A1 E1 R1)) (0, 0))
        b0.1 b0.2 tbLit.ones tbLit.ones 0)) (0, 0) := by
    rw [foldl_flatMap_pairAdd]
    have hc0 : bgsCap 0 = 5 := rfl
    have hc1 : bgsCap 1 = 6 := rfl
    rw [hc0, hc1]
    congr 1; funext acc b0; congr 1
    rw [jLowBranch_foldl, List.foldl_map]; rfl
  rw [hev]
  refine vecBound_mono (fun i _ => ?_) hfold0
  unfold J_LIMB_BOUND
  have hc0 : 2 * bgsCap 0 + 1 = 11 := rfl
  have hc1 : 2 * bgsCap 1 + 1 = 13 := rfl
  rw [hc0, hc1, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

theorem j3EvalList_vecBound :
    VecBound 46 (j3EvalList f2Lvl2All) J_LIMB_BOUND
      (jSpecOf (jLowStepSpec ⟨3, by omega⟩ 0 (fun _ => true) (fun _ => true) 0)) := by
  unfold j3EvalList f2Lvl2All
  have hfold0 := jLowFold_vecBound ⟨3, by omega⟩ (k := 0) (by simp)
    (next := fun A1 E1 R1 => (branchList (bgsCap 1)).foldl (fun acc b1 => pairAdd acc
      (jLowBranch 1 (fun A2 E2 R2 => (branchList (bgsCap 2)).foldl (fun acc2 b2 => pairAdd acc2
        (jLowBranch 2 (fun A3 E3 R3 => combineJ46 R3 (hStep4 A3 E3 0)) b2.1 b2.2 A2 E2 R2)) (0, 0))
        b1.1 b1.2 A1 E1 R1)) (0, 0))
    (Bnext := fun i => (2 * bgsCap 1 + 1) * ((2 * bgsCap 2 + 1) * convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i)))
    (fun A1 E1 R1 pA1 pE1 hA1 hE1 hR1 =>
      jLowFold_vecBound ⟨3, by omega⟩ (k := 1) (by simp)
        (Bnext := fun i => (2 * bgsCap 2 + 1) * convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i))
        (fun A2 E2 R2 pA2 pE2 hA2 hE2 hR2 =>
          jLowFold_vecBound ⟨3, by omega⟩ (k := 2) (by simp)
            (Bnext := fun i => convBound (jSlotV1 i) (jSlotV2 i) (jSlotM i - jSlotV1 i - jSlotV2 i))
            (fun A3 E3 R3 pA3 pE3 hA3 hE3 hR3 => by
              have hc := combineJ46_vecBound (le_trans hR3 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
                (hStep4_vecBound A3 E3 0 pA3 pE3 hA3 hE3 (Nat.zero_le _))
              refine vecBound_congr hc fun i _ => ?_
              unfold jSpecOf; exact (jLowStepSpec_top_eq_conv ⟨3, by decide⟩ (by decide) pA3 pE3 R3 _ _ _).symm)
            A2 E2 R2 pA2 pE2 hA2 hE2 hR2)
        A1 E1 R1 pA1 pE1 hA1 hE1 hR1)
    tbLit.ones tbLit.ones 0 (fun _ => true) (fun _ => true) ones_bitsOf ones_bitsOf (Nat.zero_le _)
  have hev : (List.foldl (fun acc it => pairAdd acc (j3EvalLvl2 it)) (0, 0)
        ((branchList 5).flatMap fun b0 => (branchList 6).map fun b1 => (b0, b1))) =
      (branchList (bgsCap 0)).foldl (fun acc b0 => pairAdd acc (jLowBranch 0 (fun A1 E1 R1 =>
        (branchList (bgsCap 1)).foldl (fun acc1 b1 => pairAdd acc1
          (jLowBranch 1 (fun A2 E2 R2 => (branchList (bgsCap 2)).foldl (fun acc2 b2 => pairAdd acc2
            (jLowBranch 2 (fun A3 E3 R3 => combineJ46 R3 (hStep4 A3 E3 0)) b2.1 b2.2 A2 E2 R2)) (0, 0))
            b1.1 b1.2 A1 E1 R1)) (0, 0))
        b0.1 b0.2 tbLit.ones tbLit.ones 0)) (0, 0) := by
    rw [foldl_flatMap_pairAdd]
    have hc0 : bgsCap 0 = 5 := rfl
    have hc1 : bgsCap 1 = 6 := rfl
    have hc2 : bgsCap 2 = 7 := rfl
    rw [hc0, hc1, hc2]
    congr 1; funext acc b0; congr 1
    rw [jLowBranch_foldl, List.foldl_map]; rfl
  rw [hev]
  refine vecBound_mono (fun i _ => ?_) hfold0
  unfold J_LIMB_BOUND
  have hc0 : 2 * bgsCap 0 + 1 = 11 := rfl
  have hc1 : 2 * bgsCap 1 + 1 = 13 := rfl
  have hc2 : 2 * bgsCap 2 + 1 = 15 := rfl
  rw [hc0, hc1, hc2, ← mul_assoc, ← mul_assoc]; exact le_rfl

theorem j4EvalList_vecBound :
    VecBound 46 (j4EvalList f2Lvl2All) J_LIMB_BOUND
      (jSpecOf (jLowStepSpec ⟨4, by omega⟩ 0 (fun _ => true) (fun _ => true) 0)) := by
  unfold j4EvalList f2Lvl2All
  have hfold0 := jLowFold_vecBound ⟨4, by omega⟩ (k := 0) (by simp)
    (next := fun A1 E1 R1 => (branchList (bgsCap 1)).foldl (fun acc b1 => pairAdd acc
      (jLowBranch 1 (fun A2 E2 R2 => (branchList (bgsCap 2)).foldl (fun acc2 b2 => pairAdd acc2
        (jLowBranch 2 (fun A3 E3 R3 => (branchList (bgsCap 3)).foldl (fun acc3 b3 => pairAdd acc3
          (jLowBranch 3 j4Leaf b3.1 b3.2 A3 E3 R3)) (0, 0)) b2.1 b2.2 A2 E2 R2)) (0, 0))
        b1.1 b1.2 A1 E1 R1)) (0, 0))
    (Bnext := fun i => (2 * bgsCap 1 + 1) * ((2 * bgsCap 2 + 1) * ((2 * bgsCap 3 + 1) * J4_LEAF_BOUND i)))
    (fun A1 E1 R1 pA1 pE1 hA1 hE1 hR1 =>
      jLowFold_vecBound ⟨4, by omega⟩ (k := 1) (by simp)
        (Bnext := fun i => (2 * bgsCap 2 + 1) * ((2 * bgsCap 3 + 1) * J4_LEAF_BOUND i))
        (fun A2 E2 R2 pA2 pE2 hA2 hE2 hR2 =>
          jLowFold_vecBound ⟨4, by omega⟩ (k := 2) (by simp)
            (Bnext := fun i => (2 * bgsCap 3 + 1) * J4_LEAF_BOUND i)
            (fun A3 E3 R3 pA3 pE3 hA3 hE3 hR3 =>
              jLowFold_vecBound ⟨4, by omega⟩ (k := 3) (by simp)
                (Bnext := J4_LEAF_BOUND)
                (fun A4 E4 R4 pA4 pE4 hA4 hE4 hR4 => by
                  have hj4 := j4Leaf_vecBound A4 E4 R4 pA4 pE4 hA4 hE4 (le_trans hR4 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
                  refine vecBound_congr hj4 fun i _ => ?_
                  unfold jSpecOf; exact (jLowStepSpec_4_eq_j4Base pA4 pE4 R4 _ _ _).symm)
                A3 E3 R3 pA3 pE3 hA3 hE3 hR3)
            A2 E2 R2 pA2 pE2 hA2 hE2 hR2)
        A1 E1 R1 pA1 pE1 hA1 hE1 hR1)
    tbLit.ones tbLit.ones 0 (fun _ => true) (fun _ => true) ones_bitsOf ones_bitsOf (Nat.zero_le _)
  have hev : (List.foldl (fun acc it => pairAdd acc (j4EvalLvl2 it)) (0, 0)
        ((branchList 5).flatMap fun b0 => (branchList 6).map fun b1 => (b0, b1))) =
      (branchList (bgsCap 0)).foldl (fun acc b0 => pairAdd acc (jLowBranch 0 (fun A1 E1 R1 =>
        (branchList (bgsCap 1)).foldl (fun acc1 b1 => pairAdd acc1
          (jLowBranch 1 (fun A2 E2 R2 => (branchList (bgsCap 2)).foldl (fun acc2 b2 => pairAdd acc2
            (jLowBranch 2 (fun A3 E3 R3 => (branchList (bgsCap 3)).foldl (fun acc3 b3 => pairAdd acc3
              (jLowBranch 3 j4Leaf b3.1 b3.2 A3 E3 R3)) (0, 0)) b2.1 b2.2 A2 E2 R2)) (0, 0))
            b1.1 b1.2 A1 E1 R1)) (0, 0))
        b0.1 b0.2 tbLit.ones tbLit.ones 0)) (0, 0) := by
    rw [foldl_flatMap_pairAdd]
    have hc0 : bgsCap 0 = 5 := rfl
    have hc1 : bgsCap 1 = 6 := rfl
    have hc2 : bgsCap 2 = 7 := rfl
    have hc3 : bgsCap 3 = 6 := rfl
    rw [hc0, hc1, hc2, hc3]
    congr 1; funext acc b0; congr 1
    rw [jLowBranch_foldl, List.foldl_map]; rfl
  rw [hev]
  refine vecBound_mono (fun i hi => ?_) hfold0
  have hc0 : 2 * bgsCap 0 + 1 = 11 := rfl
  have hc1 : 2 * bgsCap 1 + 1 = 13 := rfl
  have hc2 : 2 * bgsCap 2 + 1 = 15 := rfl
  have hc3 : 2 * bgsCap 3 + 1 = 13 := rfl
  rw [hc0, hc1, hc2, hc3]
  simpa only [show 11 * (13 * (15 * (13 * J4_LEAF_BOUND i))) = 27885 * J4_LEAF_BOUND i by ring] using J4_bound_le_J hi

/-! ### 8. Full low-branch semantic bridge: `jLowStepSpec d 0 = ieJSum _ _ _ d` -/

def extendSL (d : Nat) (hd : d ≤ 4) (k : Nat) (SL : Finset (Fin 6)) (F : Finset (Fin 6) → Int) : Int :=
  if hk : k < d then
    extendSL d hd (k + 1) SL F + extendSL d hd (k + 1) (insert ⟨k, by omega⟩ SL) F
  else
    F SL
termination_by d - k

theorem extendSL_self (d : Nat) (hd : d ≤ 4) (SL : Finset (Fin 6)) (F : Finset (Fin 6) → Int) :
    extendSL d hd d SL F = F SL := by
  rw [extendSL, dif_neg (by omega)]

theorem extendSL_lt {d : Nat} (hd : d ≤ 4) {k : Nat} (hk : k < d) (SL : Finset (Fin 6))
    (F : Finset (Fin 6) → Int) :
    extendSL d hd k SL F = extendSL d hd (k + 1) SL F + extendSL d hd (k + 1) (insert ⟨k, by omega⟩ SL) F := by
  rw [extendSL, dif_pos hk]

theorem extendSL_eq_finset {d : Nat} (hd : d ≤ 4) :
    ∀ {k : Nat} (hk : k ≤ d) (SL : Finset (Fin 6)) (hSL : ∀ i ∈ SL, i.val < k)
      (F : Finset (Fin 6) → Int),
      extendSL d hd k SL F =
        ∑ TL ∈ Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < k} = SL), F TL := by
  intro k hk SL hSL F
  induction rem : d - k generalizing k SL with
  | zero =>
    have hkd : k = d := by omega
    rw [hkd, extendSL_self]
    have hfilt : Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < d} = SL) = {SL} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hTd, hTeq⟩
        rw [← hTeq]; apply Finset.ext; intro x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hx, hTd x hx⟩, And.left⟩
      · rintro rfl; refine ⟨fun i hi => by have := hSL i hi; omega, ?_⟩
        apply Finset.ext; intro x; simp only [Finset.mem_filter]; exact ⟨And.left, fun hx => ⟨hx, by have := hSL x hx; omega⟩⟩
    rw [hfilt, Finset.sum_singleton]
  | succ rem' ih =>
    have hkd : k < d := by omega
    rw [extendSL_lt hd hkd]
    let ik : Fin 6 := ⟨k, by omega⟩
    have h1 := ih (k := k + 1) (by omega) SL (fun i hi => by have := hSL i hi; omega) (by omega)
    have h2 := ih (k := k + 1) (by omega) (insert ik SL)
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [ik]
        · have := hSL i hiS; omega)
      (by omega)
    rw [h1, h2]
    have hdisj : Disjoint
        (Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < k + 1} = SL))
        (Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < k + 1} = insert ik SL)) := by
      rw [Finset.disjoint_left]; intro T hA hB
      rw [Finset.mem_filter] at hA hB
      have hm : ik ∈ insert ik SL := Finset.mem_insert_self ik SL
      rw [← hB.2.2, hA.2.2] at hm
      exact absurd (hSL ik hm) (by simp [ik])
    have hunion :
        Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < k} = SL) =
        Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < k + 1} = SL) ∪
        Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d) ∧ {x ∈ T | x.val < k + 1} = insert ik SL) := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro ⟨hTd, hTk⟩
        by_cases hik : ik ∈ T
        · right; refine ⟨hTd, ?_⟩
          apply Finset.ext; intro x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro ⟨hxT, hxk1⟩
            by_cases hxeq : x = ik
            · left; exact hxeq
            · right; rw [← hTk]; exact Finset.mem_filter.mpr ⟨hxT, by have : x.val ≠ k := fun h => hxeq (Fin.ext h); omega⟩
          · rintro (rfl | hxS)
            · exact ⟨hik, by simp [ik]⟩
            · rw [← hTk] at hxS; have := Finset.mem_filter.mp hxS; exact ⟨this.1, by omega⟩
        · left; refine ⟨hTd, ?_⟩
          apply Finset.ext; intro x; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hxT, hxk1⟩
            rw [← hTk]; refine Finset.mem_filter.mpr ⟨hxT, ?_⟩
            by_contra hxk; exact hik (by convert hxT; exact Fin.ext (by dsimp [ik]; omega))
          · intro hxS; rw [← hTk] at hxS; have := Finset.mem_filter.mp hxS; exact ⟨this.1, by omega⟩
      · rintro (⟨hTd, hTk1⟩ | ⟨hTd, hTk1⟩)
        · refine ⟨hTd, ?_⟩; apply Finset.ext; intro x; simp only [Finset.mem_filter]; constructor
          · intro ⟨hxT, hxk⟩; rw [← hTk1]; exact Finset.mem_filter.mpr ⟨hxT, by omega⟩
          · intro hxS; have hxm := Finset.mem_filter.mp (hTk1 ▸ hxS); exact ⟨hxm.1, hSL x hxS⟩
        · refine ⟨hTd, ?_⟩; apply Finset.ext; intro x; simp only [Finset.mem_filter]; constructor
          · intro ⟨hxT, hxk⟩
            have hm : x ∈ insert ik SL := hTk1 ▸ Finset.mem_filter.mpr ⟨hxT, by omega⟩
            rcases Finset.mem_insert.mp hm with rfl | hxS
            · exact absurd hxk (by simp [ik])
            · exact hxS
          · intro hxS
            have hm : x ∈ {y ∈ T | y.val < k + 1} := hTk1.symm ▸ Finset.mem_insert_of_mem hxS
            exact ⟨(Finset.mem_filter.mp hm).1, hSL x hxS⟩
    rw [hunion, Finset.sum_union hdisj]

private def mixFull (d : Fin 5) (k : Nat) (thresh : Fin 6 → Nat) (r1 r2 : Fin BGS_N) (i : Fin 6) : Nat :=
  if i.val < k then thresh i else mix d r1 r2 i

private def RjFull (d : Fin 5) (k : Nat) (thresh : Fin 6 → Nat) (r1 r2 : Fin BGS_N) (TL : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if j.val < d.val ∧ ⟨j.val, by omega⟩ ∉ TL then
    wt j * A_vec (mixFull d k thresh r1 r2) ({x ∈ TL | x.val < j.val}) else 0

private def AhFull (d : Fin 5) (k : Nat) (thresh : Fin 6 → Nat) (r1 r2 : Fin BGS_N) (TL S1 : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if d.val < j.val ∧ ⟨j.val, by omega⟩ ∉ S1 then
    wt j * A_vec (mixFull d k thresh r1 r2) ({x ∈ TL ∪ S1 | x.val < j.val}) else 0

private theorem jLowBase_eq_sum (d : Fin 5) {SL : Finset (Fin 6)} (hSL : ∀ i ∈ SL, i.val < d.val)
    (thresh : Fin 6 → Nat) (pA pE : Nat → Bool) (Rj : Nat)
    (hpA : ∀ r ∈ keptList, pA r = decide (∀ i ∈ SL, digNat r i.val < thresh i))
    (hRj : Rj = ∑ j : Fin 5, if j.val < d.val ∧ ⟨j.val, by omega⟩ ∉ SL then
      wt j * A_vec thresh {x ∈ SL | x.val < j.val} else 0)
    {m v1 v2 : Nat} (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) :
    (-1 : Int) ^ SL.card * jLowBase d pA pE Rj m v1 v2 =
      ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
        if pE r1.val = true ∧ pE r2.val = true then
          (-1 : Int) ^ SL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
            (-1 : Int) ^ (S1.card + S2.card) *
              (A_vec (mixFull d d.val thresh r1 r2) (SL ∪ S1) : Int) ^ v1 *
              (A_vec (mixFull d d.val thresh r2 r1) (SL ∪ S2) : Int) ^ v2 *
              ((RjFull d d.val thresh r1 r2 SL + AhFull d d.val thresh r1 r2 SL S1 +
                AhFull d d.val thresh r2 r1 SL S2 : Nat) : Int) ^ (m - v1 - v2)
        else 0 := by
  have hRj_eq : ∀ r1 r2, Rj = RjFull d d.val thresh r1 r2 SL := fun r1 r2 => by
    rw [hRj]; unfold RjFull; apply Finset.sum_congr rfl; intro j _
    split_ifs with hj
    · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply and_congr_right; intro _
      have hpat : ∀ i ∈ SL, i.val < j.val → thresh i = mixFull d d.val thresh r1 r2 i := fun i hi _ => by
        have := hSL i hi; simp only [mixFull, this, ↓reduceIte]
      constructor
      · intro h i hi; rw [← hpat i hi.1 hi.2]; exact h i hi
      · intro h i hi; rw [hpat i hi.1 hi.2]; exact h i hi
    · rfl
  by_cases hd4 : d.val < 4
  · unfold jLowBase; rw [if_pos hd4]
    have hspecH : ∀ v kPow, 1 ≤ v →
        hStepSpec (d.val + 1) pA pE 0 v kPow =
          ∑ r ∈ keptRanks, if pE r.val = true then
            ∑ T ∈ Sh_set d, (-1 : Int) ^ T.card *
              (A_vec (patch d.val thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) : Int) ^ v *
              (AhAbove d.val 6 SL (patch d.val thresh (fun i => (bgsUnrank r i).val)) T : Int) ^ kPow
          else 0 := by
      intro v kPow hv
      have hs := hStepSpec_eq_sum hd4 hSL (k := d.val + 1) le_rfl (by omega) ∅
        (fun i hi => absurd hi (Finset.notMem_empty i)) thresh pA pE 0
        (by simpa only [Finset.union_empty] using hpA)
        (fun _ _ _ _ hi => absurd hi (Finset.notMem_empty _))
        (by unfold AhAbove; symm; apply Finset.sum_eq_zero; intro j _; split_ifs with hj <;> omega)
        v kPow hv
      simp only [Finset.card_empty, pow_zero, one_mul] at hs
      rw [hs]; apply Finset.sum_congr rfl; intro r _
      by_cases hr : pE r.val = true
      · rw [if_pos hr, if_pos hr, extendSum_eq_finset (by omega) ∅ (fun _ hi => absurd hi (Finset.notMem_empty _)),
          Sh_set_eq_filter]
        apply Finset.sum_congr rfl; intro T hT
        simp only [Sh_set, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hpat_SLT : ∀ i ∈ SL ∪ T, i.val ≠ d.val →
            patch (d.val + 1) thresh (fun i => (bgsUnrank r i).val) i =
              patch d.val thresh (fun i => (bgsUnrank r i).val) i := by
          intro i _ _; unfold patch; split_ifs <;> omega
        have hne_SLT : ∀ i ∈ SL ∪ T, i.val ≠ d.val := fun i hi => by
          rcases Finset.mem_union.mp hi with hiL | hiT
          · have := hSL i hiL; omega
          · have := hT i hiT; omega
        have hA_eq : A_vec (patch (d.val + 1) thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) =
            A_vec (patch d.val thresh (fun i => (bgsUnrank r i).val)) (SL ∪ T) := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _; constructor <;> intro h i hi
          · rw [← hpat_SLT i hi (hne_SLT i hi)]; exact h i hi
          · rw [hpat_SLT i hi (hne_SLT i hi)]; exact h i hi
        have hAh_eq : AhAbove d.val 6 SL (patch (d.val + 1) thresh (fun i => (bgsUnrank r i).val)) T =
            AhAbove d.val 6 SL (patch d.val thresh (fun i => (bgsUnrank r i).val)) T := by
          unfold AhAbove; apply Finset.sum_congr rfl; intro j _
          split_ifs with hj
          · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _; constructor <;> intro h i hi
            · have hi2 : i ∈ SL ∪ T := Finset.mem_union.mp hi |>.elim (fun a => Finset.mem_union_left _ a) (fun a => Finset.mem_union_right _ (Finset.mem_filter.mp a).1)
              rw [← hpat_SLT i hi2 (hne_SLT i hi2)]; exact h i hi
            · have hi2 : i ∈ SL ∪ T := Finset.mem_union.mp hi |>.elim (fun a => Finset.mem_union_left _ a) (fun a => Finset.mem_union_right _ (Finset.mem_filter.mp a).1)
              rw [hpat_SLT i hi2 (hne_SLT i hi2)]; exact h i hi
          · rfl
        rw [hA_eq, hAh_eq]
      · rw [if_neg hr, if_neg hr]
    unfold convEvalSpec
    have h_mix : ∀ (r1 r2 : Fin BGS_N),
        patch d.val thresh (fun i => (bgsUnrank r1 i).val) = mixFull d d.val thresh r1 r2 := by
      intro r1 r2; funext i; unfold patch mixFull mix
      by_cases hi : i.val < d.val <;> simp only [hi, ↓reduceIte]
    have h_Ah : ∀ (r1 r2 : Fin BGS_N) (S1 : Finset (Fin 6)), S1 ∈ Sh_set d →
        AhAbove d.val 6 SL (patch d.val thresh (fun i => (bgsUnrank r1 i).val)) S1 = AhFull d d.val thresh r1 r2 SL S1 := by
      intro r1 r2 S1 _
      unfold AhAbove AhFull; apply Finset.sum_congr rfl; intro j _
      have hj6 : j.val < 6 := by omega
      by_cases hdj : d.val < j.val
      · simp only [hdj, hj6, true_and]
        by_cases hjn : (⟨j.val, hj6⟩ : Fin 6) ∉ S1
        · rw [if_pos hjn, if_pos hjn]
          congr 2
          · exact h_mix r1 r2
          · apply Finset.ext; intro x; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · intro h
              rcases h with hxL | ⟨hx1, hxj⟩
              · exact ⟨Or.inl hxL, by have := hSL x hxL; omega⟩
              · exact ⟨Or.inr hx1, hxj⟩
            · intro ⟨hx, hxj⟩
              rcases hx with hxL | hx1
              · exact Or.inl hxL
              · exact Or.inr ⟨hx1, hxj⟩
        · rw [if_neg hjn, if_neg hjn]
      · simp only [hdj, false_and, ↓reduceIte]
    have h_inner : ∀ k,
        (∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) *
          hStepSpec (d.val + 1) pA pE 0 v1 k1 * hStepSpec (d.val + 1) pA pE 0 v2 (k - k1)) =
        ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
          if pE r1.val = true ∧ pE r2.val = true then
            ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
              (-1 : Int) ^ (S1.card + S2.card) *
                (A_vec (mixFull d d.val thresh r1 r2) (SL ∪ S1) : Int) ^ v1 *
                (A_vec (mixFull d d.val thresh r2 r1) (SL ∪ S2) : Int) ^ v2 *
                ((AhFull d d.val thresh r1 r2 SL S1 + AhFull d d.val thresh r2 r1 SL S2 : Nat) : Int) ^ k
          else 0 := by
      intro k
      simp only [hspecH v1 _ hv1, hspecH v2 _ hv2]
      calc (∑ k1 ∈ Finset.range (k + 1), (Nat.choose k k1 : Int) *
            (∑ r1 ∈ keptRanks, if pE r1.val = true then ∑ S1 ∈ Sh_set d, _ else 0) *
            (∑ r2 ∈ keptRanks, if pE r2.val = true then ∑ S2 ∈ Sh_set d, _ else 0))
          = ∑ k1 ∈ Finset.range (k + 1), ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
              if pE r1.val = true ∧ pE r2.val = true then
                ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
                  (-1 : Int) ^ (S1.card + S2.card) *
                    (A_vec (mixFull d d.val thresh r1 r2) (SL ∪ S1) : Int) ^ v1 *
                    (A_vec (mixFull d d.val thresh r2 r1) (SL ∪ S2) : Int) ^ v2 *
                    ((Nat.choose k k1 : Int) * (AhFull d d.val thresh r1 r2 SL S1 : Int) ^ k1 *
                      (AhFull d d.val thresh r2 r1 SL S2 : Int) ^ (k - k1))
              else 0 := by
            apply Finset.sum_congr rfl; intro k1 _
            rw [Finset.mul_sum (a := (Nat.choose k k1 : Int)), Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r1 _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r2 _
            by_cases hr1 : pE r1.val = true <;> by_cases hr2 : pE r2.val = true
            · simp only [hr1, hr2, and_self, ↓reduceIte]
              rw [Finset.mul_sum (a := (Nat.choose k k1 : Int)), Finset.sum_mul]
              apply Finset.sum_congr rfl; intro S1 hS1
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S2 hS2
              rw [h_Ah r1 r2 S1 hS1, h_Ah r2 r1 S2 hS2, h_mix r1 r2, h_mix r2 r1, pow_add]; ring
            · simp [hr1, hr2]
            · simp [hr1, hr2]
            · simp [hr1, hr2]
        _ = _ := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r1 _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r2 _
            by_cases hr : pE r1.val = true ∧ pE r2.val = true
            · simp only [hr, and_self, ↓reduceIte]
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S1 _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S2 _
              rw [← Finset.mul_sum]
              congr 1
              have hbin := add_pow (AhFull d d.val thresh r1 r2 SL S1 : Int) (AhFull d d.val thresh r2 r1 SL S2 : Int) k
              push_cast at hbin ⊢; rw [hbin]
              apply Finset.sum_congr rfl; intro k1 _; ring
            · simp [hr]
    simp_rw [h_inner]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum (s := keptRanks)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r2 _
    by_cases hr : pE r1.val = true ∧ pE r2.val = true
    · simp only [hr, and_self, ↓reduceIte]
      calc ∑ k ∈ Finset.range (m - v1 - v2 + 1), (-1 : Int) ^ SL.card * ((Nat.choose (m - v1 - v2) k : Int) *
              (Rj : Int) ^ (m - v1 - v2 - k) * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
              (-1 : Int) ^ (S1.card + S2.card) * (A_vec (mixFull d d.val thresh r1 r2) (SL ∪ S1) : Int) ^ v1 *
                (A_vec (mixFull d d.val thresh r2 r1) (SL ∪ S2) : Int) ^ v2 *
                ((AhFull d d.val thresh r1 r2 SL S1 + AhFull d d.val thresh r2 r1 SL S2 : Nat) : Int) ^ k)
          = (-1 : Int) ^ SL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
              (-1 : Int) ^ (S1.card + S2.card) *
                (A_vec (mixFull d d.val thresh r1 r2) (SL ∪ S1) : Int) ^ v1 *
                (A_vec (mixFull d d.val thresh r2 r1) (SL ∪ S2) : Int) ^ v2 *
                ∑ k ∈ Finset.range (m - v1 - v2 + 1),
                  ((AhFull d d.val thresh r1 r2 SL S1 + AhFull d d.val thresh r2 r1 SL S2 : Nat) : Int) ^ k *
                    (Rj : Int) ^ (m - v1 - v2 - k) * (Nat.choose (m - v1 - v2) k : Int) := by
            rw [← Finset.mul_sum]; congr 1
            have hswap : ∀ f : Nat → Finset (Fin 6) → Finset (Fin 6) → Int,
                (∑ k ∈ Finset.range (m - v1 - v2 + 1), ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d, f k S1 S2) =
                ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d, ∑ k ∈ Finset.range (m - v1 - v2 + 1), f k S1 S2 := by
              intro f; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S1 _
              rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]; rw [hswap]
            apply Finset.sum_congr rfl; intro S1 _
            apply Finset.sum_congr rfl; intro S2 _
            apply Finset.sum_congr rfl; intro k _; ring
        _ = _ := by
            congr 1; apply Finset.sum_congr rfl; intro S1 _
            apply Finset.sum_congr rfl; intro S2 _
            congr 1
            rw [← hRj_eq r1 r2]
            have hbin := add_pow ((AhFull d d.val thresh r1 r2 SL S1 + AhFull d d.val thresh r2 r1 SL S2 : Nat) : Int)
              (Rj : Int) (m - v1 - v2)
            rw [← hbin]; congr 1; push_cast; ring
    · simp [hr]
  · have hd4_val : d.val = 4 := by have := d.isLt; omega
    have hd_eq4 : d = ⟨4, by decide⟩ := Fin.ext hd4_val
    subst hd_eq4
    unfold jLowBase; rw [if_neg (by decide)]; unfold j4BaseSpec
    have hSh4 : Sh_set ⟨4, by decide⟩ = {∅, {⟨5, by decide⟩}} := by
      apply Finset.ext; intro S; simp only [Sh_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        by_cases h5 : (⟨5, by decide⟩ : Fin 6) ∈ S
        · right; apply Finset.ext; intro x; simp only [Finset.mem_singleton]; constructor
          · intro hx; have h4 : 4 < x.val := h x hx; have h6 : x.val < 6 := x.isLt
            exact Fin.ext (show x.val = 5 by omega)
          · intro hx; rw [hx]; exact h5
        · left; apply Finset.ext; intro x; simp only [Finset.notMem_empty, iff_false]; intro hx
          have h4 : 4 < x.val := h x hx; have h6 : x.val < 6 := x.isLt
          have hx5 : x = ⟨5, by decide⟩ := Fin.ext (show x.val = 5 by omega)
          exact h5 (hx5 ▸ hx)
      · rintro (rfl | rfl) i hi
        · exact absurd hi (Finset.notMem_empty i)
        · rw [Finset.mem_singleton.mp hi]; simp
    have hAh0 : ∀ r1 r2 SL S1, AhFull ⟨4, by decide⟩ 4 thresh r1 r2 SL S1 = 0 := fun r1 r2 SL S1 => by
      unfold AhFull; apply Finset.sum_eq_zero; intro j _; split_ifs with hj <;> [omega; rfl]
    have hΔ_eq : ∀ v, 1 ≤ v →
        ((keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v -
          ∑ c ∈ Finset.Ico 1 9, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
            (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ v) =
        ∑ r ∈ keptRanks, if pE r.val = true then
          ∑ S1 ∈ ({∅, {⟨5, by decide⟩}} : Finset (Finset (Fin 6))),
            (-1 : Int) ^ S1.card * (A_vec (mixFull ⟨4, by decide⟩ 4 thresh r r) (SL ∪ S1) : Int) ^ v
        else 0 := by
      intro v hv
      have hne5 : ({⟨5, by decide⟩} : Finset (Fin 6)) ≠ ∅ := Finset.singleton_ne_empty _
      have hA0 : keptList.countP pA = A_vec (mixFull ⟨4, by decide⟩ 4 thresh ⟨0, by decide⟩ ⟨0, by decide⟩) SL := by
        have hsub : {x ∈ SL | x.val < 4} = SL := by
          apply Finset.ext; intro i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hSL i hi⟩⟩
        have ha := A_vec_patch_of_sub hsub hpA hSL (fun i => (bgsUnrank ⟨0, by decide⟩ i).val)
        have hm : A_vec (patch 4 thresh (fun i => (bgsUnrank ⟨0, by decide⟩ i).val)) SL =
            A_vec (mixFull ⟨4, by decide⟩ 4 thresh ⟨0, by decide⟩ ⟨0, by decide⟩) SL := by
          unfold A_vec; congr 1; apply Finset.ext; intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor <;> intro h i hi <;> have h1 := h i hi <;>
            simpa only [patch, mixFull, hSL i hi, ↓reduceIte] using h1
        rw [hm] at ha; exact ha.symm
      have hE : (∑ r ∈ keptRanks, if pE r.val = true then (1 : Int) else 0) = (keptList.countP pE : Int) :=
        sum_keptRanks_ite pE
      have hpos : (keptList.countP pE : Int) * (keptList.countP pA : Int) ^ v =
          ∑ r ∈ keptRanks, if pE r.val = true then (A_vec (mixFull ⟨4, by decide⟩ 4 thresh r r) SL : Int) ^ v else 0 := by
        rw [← hE, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
        by_cases hr : pE r.val = true
        · rw [if_pos hr, if_pos hr, one_mul, hA0]; congr 2
          unfold A_vec; congr 1; apply Finset.ext; intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _; constructor <;> intro h i hi <;> have h1 := h i hi <;>
            simpa only [mixFull, hSL i hi, ↓reduceIte] using h1
        · rw [if_neg hr, if_neg hr, zero_mul]
      have hneg : (∑ c ∈ Finset.Ico 1 9, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
            (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ v) =
          ∑ r ∈ keptRanks, if pE r.val = true then
            (A_vec (mixFull ⟨4, by decide⟩ 4 thresh r r) (SL ∪ {⟨5, by decide⟩}) : Int) ^ v else 0 := by
        have hterm : ∀ c, (keptList.countP (fun r => pE r && decide (digNat r 5 = c)) : Int) *
              (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ v =
            ∑ r ∈ keptRanks, if pE r.val = true ∧ digNat r.val 5 = c then
              (keptList.countP (fun r' => pA r' && decide (digNat r' 5 < c)) : Int) ^ v else 0 := by
          intro c
          have hs := sum_keptRanks_ite (fun r => pE r && decide (digNat r 5 = c))
          push_cast at hs ⊢
          rw [← hs, Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
          by_cases h : pE r.val = true ∧ digNat r.val 5 = c
          · have hb : (pE r.val && decide (digNat r.val 5 = c)) = true := by simp [h]
            rw [if_pos hb, if_pos h, one_mul]
          · have hb : ¬ ((pE r.val && decide (digNat r.val 5 = c)) = true) := by simp [h]
            rw [if_neg hb, if_neg h, zero_mul]
        rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        by_cases hr : pE r.val = true
        · rw [if_pos hr]
          have hAc : ∀ c, c = digNat r.val 5 →
              keptList.countP (fun r' => pA r' && decide (digNat r' 5 < c)) =
                A_vec (mixFull ⟨4, by decide⟩ 4 thresh r r) (SL ∪ {⟨5, by decide⟩}) := by
            intro c hc
            let thresh' : Fin 6 → Nat := fun j => if j.val = 5 then c else thresh j
            have hpA' : ∀ r' ∈ keptList, (pA r' && decide (digNat r' 5 < c)) =
                decide (∀ i ∈ SL ∪ {⟨5, by decide⟩}, digNat r' i.val < thresh' i) := by
              intro r' hr'; rw [hpA r' hr']
              by_cases h1 : (∀ i ∈ SL, digNat r' i.val < thresh i)
              · by_cases h2 : digNat r' 5 < c
                · have ha : ∀ i ∈ SL ∪ {⟨5, by decide⟩}, digNat r' i.val < thresh' i := fun i hi => by
                    rcases Finset.mem_union.mp hi with hiL | hi5
                    · have := hSL i hiL; simp only [thresh', show i.val ≠ 5 by omega, ↓reduceIte]; exact h1 i hiL
                    · rw [Finset.mem_singleton.mp hi5]; simp only [thresh', ↓reduceIte]; exact h2
                  rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true ha]; rfl
                · have hna : ¬ (∀ i ∈ SL ∪ {⟨5, by decide⟩}, digNat r' i.val < thresh' i) := fun ha =>
                    h2 (by simpa [thresh'] using ha ⟨5, by decide⟩ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
                  rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hna]; rfl
              · have hna : ¬ (∀ i ∈ SL ∪ {⟨5, by decide⟩}, digNat r' i.val < thresh' i) := fun ha => h1 fun i hi => by
                  have := hSL i hi; simpa only [thresh', show i.val ≠ 5 by omega, ↓reduceIte] using ha i (Finset.mem_union_left _ hi)
                rw [decide_eq_false h1, decide_eq_false hna]; rfl
            have hsub : {x ∈ SL ∪ {⟨5, by decide⟩} | x.val < 6} = SL ∪ {⟨5, by decide⟩} := by
              apply Finset.ext; intro i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, i.isLt⟩⟩
            have ha := A_vec_patch_of_sub hsub hpA' (fun i _ => i.isLt) thresh'
            have hm : A_vec (patch 6 thresh' thresh') (SL ∪ {⟨5, by decide⟩}) =
                A_vec (mixFull ⟨4, by decide⟩ 4 thresh r r) (SL ∪ {⟨5, by decide⟩}) := by
              unfold A_vec; congr 1; apply Finset.ext; intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              have hpat : ∀ i ∈ SL ∪ {⟨5, by decide⟩}, patch 6 thresh' thresh' i = mixFull ⟨4, by decide⟩ 4 thresh r r i := by
                intro i hi; unfold patch mixFull mix thresh'
                rcases Finset.mem_union.mp hi with hiL | hi5
                · have hi4 := hSL i hiL; dsimp only at hi4; simp only [show i.val < 6 by omega, show i.val < 4 by omega, show i.val ≠ 5 by omega, ↓reduceIte]
                · rw [Finset.mem_singleton.mp hi5]; simp only [show (5 : Nat) < 6 by omega, show ¬ ((5 : Nat) < 4) by omega, ↓reduceIte, hc, ← digNat_fin]
              constructor
              · intro h i hi; rw [← hpat i hi]; exact h i hi
              · intro h i hi; rw [hpat i hi]; exact h i hi
            rw [hm] at ha; exact ha.symm
          by_cases h0 : digNat r.val 5 = 0
          · have hsum0 : (∑ c ∈ Finset.Ico 1 9, if pE r.val = true ∧ digNat r.val 5 = c then
                (keptList.countP (fun r' => pA r' && decide (digNat r' 5 < c)) : Int) ^ v else 0) = 0 := by
              apply Finset.sum_eq_zero; intro c hc; rw [Finset.mem_Ico] at hc; rw [if_neg (by omega)]
            have hA50 : A_vec (mixFull ⟨4, by decide⟩ 4 thresh r r) (SL ∪ {⟨5, by decide⟩}) = 0 := by
              rw [← hAc 0 h0.symm]; exact List.countP_eq_zero.mpr fun r' _ => by simp
            rw [hsum0, hA50, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv)]
          · have hmem : digNat r.val 5 ∈ Finset.Ico 1 9 := by
              rw [Finset.mem_Ico]; have hle := digNat_le_cap r ⟨5, by decide⟩; dsimp only at hle
              have hc5 : bgsCap 5 = 8 := rfl; omega
            rw [Finset.sum_eq_single (digNat r.val 5)]
            · rw [if_pos ⟨hr, rfl⟩, hAc _ rfl]
            · intro c _ hc; rw [if_neg (fun h => hc h.2.symm)]
            · intro hbad; exact absurd hmem hbad
        · rw [if_neg hr]; apply Finset.sum_eq_zero; intro c _; rw [if_neg (fun h => hr h.1)]
      rw [hpos, hneg, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      by_cases hr : pE r.val = true
      · rw [if_pos hr, if_pos hr, if_pos hr, Finset.sum_pair hne5.symm]
        simp only [Finset.union_empty, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one, neg_one_mul]
        ring
      · rw [if_neg hr, if_neg hr, if_neg hr, sub_self]
    dsimp only; rw [hΔ_eq v1 hv1, hΔ_eq v2 hv2, hSh4]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r1 _
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r2 _
    by_cases hr1 : pE r1.val = true <;> by_cases hr2 : pE r2.val = true
    · simp only [hr1, hr2, and_self, ↓reduceIte]
      have hm1 : mixFull ⟨4, by decide⟩ 4 thresh r1 r1 = mixFull ⟨4, by decide⟩ 4 thresh r1 r2 := by
        funext i; unfold mixFull mix; split_ifs <;> rfl
      have hm2 : mixFull ⟨4, by decide⟩ 4 thresh r2 r2 = mixFull ⟨4, by decide⟩ 4 thresh r2 r1 := by
        funext i; unfold mixFull mix; split_ifs <;> rfl
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro S1 _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro S2 _
      rw [hm1, hm2, hAh0, hAh0, ← hRj_eq r1 r2, add_zero, add_zero, pow_add]; ring
    · simp [hr1, hr2]
    · simp [hr1, hr2]
    · simp [hr1, hr2]

theorem jLowStepSpec_eq_sum (d : Fin 5) :
    ∀ {k : Nat} (hk : k ≤ d.val) (SL : Finset (Fin 6)) (hSL : ∀ i ∈ SL, i.val < k)
      (thresh : Fin 6 → Nat) (pA pE : Nat → Bool) (Rj : Nat)
      (hpA : ∀ r ∈ keptList, pA r = decide (∀ i ∈ SL, digNat r i.val < thresh i))
      (hRj : Rj = ∑ j : Fin 5, if j.val < k ∧ ⟨j.val, by omega⟩ ∉ SL then
        wt j * A_vec thresh {x ∈ SL | x.val < j.val} else 0)
      {m v1 v2 : Nat} (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2),
      (-1 : Int) ^ SL.card * jLowStepSpec d k pA pE Rj m v1 v2 =
        ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
          if pE r1.val = true ∧ pE r2.val = true then
            extendSL d.val (by omega) k SL (fun TL =>
              (-1 : Int) ^ TL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
                (-1 : Int) ^ (S1.card + S2.card) *
                  (A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) : Int) ^ v1 *
                  (A_vec (mixFull d k thresh r2 r1) (TL ∪ S2) : Int) ^ v2 *
                  ((RjFull d k thresh r1 r2 TL + AhFull d k thresh r1 r2 TL S1 +
                    AhFull d k thresh r2 r1 TL S2 : Nat) : Int) ^ (m - v1 - v2))
          else 0 := by
  intro k hk SL hSL thresh pA pE Rj hpA hRj m v1 v2 hv1 hv2
  induction rem : d.val - k generalizing k SL thresh pA pE Rj with
  | zero =>
    have hkd : k = d.val := by omega
    subst hkd; rw [jLowStepSpec_base, jLowBase_eq_sum d hSL thresh pA pE Rj hpA hRj hv1 hv2]
    apply Finset.sum_congr rfl; intro r1 _
    apply Finset.sum_congr rfl; intro r2 _
    split_ifs <;> [rw [extendSL_self]; rfl]
  | succ rem' ih =>
    have hkd : k < d.val := by omega
    have hk6 : k < 6 := by omega
    let ik : Fin 6 := ⟨k, hk6⟩
    have hik_not : ik ∉ SL := fun hin => by have := hSL ik hin; simp [ik] at this
    rw [jLowStepSpec_lt hkd]
    have hsplit_rhs :
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if pE r1.val = true ∧ pE r2.val = true then
          extendSL d.val (by omega) k SL (fun TL =>
            (-1 : Int) ^ TL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d, (-1 : Int) ^ (S1.card + S2.card) *
              (A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) : Int) ^ v1 *
              (A_vec (mixFull d k thresh r2 r1) (TL ∪ S2) : Int) ^ v2 *
              ((RjFull d k thresh r1 r2 TL + AhFull d k thresh r1 r2 TL S1 +
                AhFull d k thresh r2 r1 TL S2 : Nat) : Int) ^ (m - v1 - v2)) else 0) =
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if pE r1.val = true ∧ pE r2.val = true then
          extendSL d.val (by omega) (k + 1) SL (fun TL =>
            (-1 : Int) ^ TL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d, (-1 : Int) ^ (S1.card + S2.card) *
              (A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) : Int) ^ v1 *
              (A_vec (mixFull d k thresh r2 r1) (TL ∪ S2) : Int) ^ v2 *
              ((RjFull d k thresh r1 r2 TL + AhFull d k thresh r1 r2 TL S1 +
                AhFull d k thresh r2 r1 TL S2 : Nat) : Int) ^ (m - v1 - v2)) else 0) +
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if pE r1.val = true ∧ pE r2.val = true then
          extendSL d.val (by omega) (k + 1) (insert ik SL) (fun TL =>
            (-1 : Int) ^ TL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d, (-1 : Int) ^ (S1.card + S2.card) *
              (A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) : Int) ^ v1 *
              (A_vec (mixFull d k thresh r2 r1) (TL ∪ S2) : Int) ^ v2 *
              ((RjFull d k thresh r1 r2 TL + AhFull d k thresh r1 r2 TL S1 +
                AhFull d k thresh r2 r1 TL S2 : Nat) : Int) ^ (m - v1 - v2)) else 0) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r1 _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r2 _
      by_cases hr : pE r1.val = true ∧ pE r2.val = true
      · rw [if_pos hr, if_pos hr, if_pos hr, extendSL_lt _ hkd]
      · rw [if_neg hr, if_neg hr, if_neg hr, zero_add]
    rw [hsplit_rhs, mul_sub, sub_eq_add_neg]
    congr 1
    · -- Branch 1: k ∉ TL
      have hA_eq : A_vec thresh SL = keptList.countP pA := by
        have hsub : {x ∈ SL | x.val < k} = SL := by
          ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hSL i hi⟩⟩
        have ha := A_vec_patch_of_sub hsub hpA hSL thresh
        have hp : A_vec (patch k thresh thresh) SL = A_vec thresh SL := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _; constructor <;> intro h i hi <;>
            [simpa only [patch, hSL i hi, ↓reduceIte] using h i hi; simpa only [patch, hSL i hi, ↓reduceIte] using h i hi]
        rw [hp] at ha; exact ha
      have hRj' : Rj + wt5 k * keptList.countP pA =
          ∑ j : Fin 5, if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ SL then
            wt j * A_vec thresh {x ∈ SL | x.val < j.val} else 0 := by
        rw [hRj]
        let jk : Fin 5 := ⟨k, by omega⟩
        have hSLfil : SL.filter (·.val < jk.val) = SL := by
          ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hSL i hi⟩⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk)]
        have hL : (if jk.val < k ∧ ⟨jk.val, by omega⟩ ∉ SL then wt jk * A_vec thresh {x ∈ SL | x.val < jk.val} else 0) = 0 := by
          simp [jk]
        have hR : (if jk.val < k + 1 ∧ ⟨jk.val, by omega⟩ ∉ SL then wt jk * A_vec thresh {x ∈ SL | x.val < jk.val} else 0) =
            wt5 k * keptList.countP pA := by
          have hn : (⟨jk.val, by omega⟩ : Fin 6) ∉ SL := hik_not
          simp only [jk, Nat.lt_succ_self, hn, not_false_eq_true, and_self, ↓reduceIte, hSLfil, hA_eq]
          congr 1; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        have hrest : ∑ j ∈ Finset.univ.erase jk,
            (if j.val < k ∧ ⟨j.val, by omega⟩ ∉ SL then wt j * A_vec thresh {x ∈ SL | x.val < j.val} else 0) =
          ∑ j ∈ Finset.univ.erase jk,
            (if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ SL then wt j * A_vec thresh {x ∈ SL | x.val < j.val} else 0) := by
          apply Finset.sum_congr rfl; intro j hj
          have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hjk : j.val < k
          · simp only [hjk, show j.val < k + 1 by omega]
          · simp only [hjk, show ¬ (j.val < k + 1) by omega, false_and, ↓reduceIte]
        rw [hL, hR, zero_add, hrest]; omega
      have hih := ih (k := k + 1) (by omega) SL (fun i hi => by have := hSL i hi; omega)
        thresh pA pE (Rj + wt5 k * keptList.countP pA) hpA hRj' (by omega)
      rw [hih]; apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro r2 _
      by_cases hr : pE r1.val = true ∧ pE r2.val = true
      · rw [if_pos hr, if_pos hr]
        rw [extendSL_eq_finset (by omega) (by omega) SL (fun i hi => by have := hSL i hi; omega)]
        rw [extendSL_eq_finset (by omega) (by omega) SL (fun i hi => by have := hSL i hi; omega)]
        apply Finset.sum_congr rfl; intro TL hTL
        rw [Finset.mem_filter] at hTL
        have hTLnot : ik ∉ TL := fun hin => by
          have hm : ik ∈ {x ∈ TL | x.val < k + 1} := Finset.mem_filter.mpr ⟨hin, by simp [ik]⟩
          rw [hTL.2.2] at hm; exact hik_not hm
        have hpat : ∀ (a b : Fin BGS_N) (i : Fin 6), i.val ≠ k →
            mixFull d (k + 1) thresh a b i = mixFull d k thresh a b i := by
          intro a b i hne; unfold mixFull; split_ifs <;> omega
        have hRjTL : RjFull d (k + 1) thresh r1 r2 TL = RjFull d k thresh r1 r2 TL := by
          unfold RjFull; apply Finset.sum_congr rfl; intro j _; split_ifs with hj
          · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            have hne : ∀ i ∈ TL, i.val ≠ k := fun i hi heq =>
              hTLnot (by convert hi; exact Fin.ext heq.symm)
            constructor
            · intro h i hi; rw [← hpat r1 r2 i (hne i hi.1)]; exact h i hi
            · intro h i hi; rw [hpat r1 r2 i (hne i hi.1)]; exact h i hi
          · rfl
        rw [hRjTL]
        congr 1
        apply Finset.sum_congr rfl; intro S1 hS1
        have hS1' : ∀ i ∈ S1, d.val < i.val := by simpa [Sh_set] using hS1
        apply Finset.sum_congr rfl; intro S2 hS2
        have hS2' : ∀ i ∈ S2, d.val < i.val := by simpa [Sh_set] using hS2
        have hne1 : ∀ i ∈ TL ∪ S1, i.val ≠ k := fun i hi heq => by
          rcases Finset.mem_union.mp hi with hiL | hiS1
          · exact hTLnot (by convert hiL; exact Fin.ext heq.symm)
          · have := hS1' i hiS1; omega
        have hne2 : ∀ i ∈ TL ∪ S2, i.val ≠ k := fun i hi heq => by
          rcases Finset.mem_union.mp hi with hiL | hiS2
          · exact hTLnot (by convert hiL; exact Fin.ext heq.symm)
          · have := hS2' i hiS2; omega
        have hA1 : A_vec (mixFull d (k + 1) thresh r1 r2) (TL ∪ S1) = A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor
          · intro h i hi; rw [← hpat r1 r2 i (hne1 i hi)]; exact h i hi
          · intro h i hi; rw [hpat r1 r2 i (hne1 i hi)]; exact h i hi
        have hA2 : A_vec (mixFull d (k + 1) thresh r2 r1) (TL ∪ S2) = A_vec (mixFull d k thresh r2 r1) (TL ∪ S2) := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor
          · intro h i hi; rw [← hpat r2 r1 i (hne2 i hi)]; exact h i hi
          · intro h i hi; rw [hpat r2 r1 i (hne2 i hi)]; exact h i hi
        have hAh1 : AhFull d (k + 1) thresh r1 r2 TL S1 = AhFull d k thresh r1 r2 TL S1 := by
          unfold AhFull; apply Finset.sum_congr rfl; intro j _; split_ifs with hj
          · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor
            · intro h i hi
              rw [← hpat r1 r2 i (hne1 i hi.1)]
              exact h i hi
            · intro h i hi
              rw [hpat r1 r2 i (hne1 i hi.1)]
              exact h i hi
          · rfl
        have hAh2 : AhFull d (k + 1) thresh r2 r1 TL S2 = AhFull d k thresh r2 r1 TL S2 := by
          unfold AhFull; apply Finset.sum_congr rfl; intro j _; split_ifs with hj
          · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor
            · intro h i hi
              rw [← hpat r2 r1 i (hne2 i hi.1)]
              exact h i hi
            · intro h i hi
              rw [hpat r2 r1 i (hne2 i hi.1)]
              exact h i hi
          · rfl
        rw [hA1, hA2, hAh1, hAh2]
      · rw [if_neg hr, if_neg hr]
    · -- Branch 2: k ∈ TL
      have hsign : - ((-1 : Int) ^ SL.card * ∑ c ∈ Finset.Icc 1 (bgsCap k),
            (jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
               (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
             jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
               (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2)) =
          ∑ c ∈ Finset.Icc 1 (bgsCap k),
            ((-1 : Int) ^ (insert ik SL).card *
               jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
                 (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
             (-1 : Int) ^ (insert ik SL).card *
               jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
                 (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.card_insert_of_notMem hik_not, pow_succ]; ring
      rw [hsign]
      have h_ih_sum : ∀ c ∈ Finset.Icc 1 (bgsCap k),
          (-1 : Int) ^ (insert ik SL).card *
            jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k ≤ c)) Rj m v1 v2 -
          (-1 : Int) ^ (insert ik SL).card *
            jLowStepSpec d (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k < c)) Rj m v1 v2 =
          ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
            if (pE r1.val = true ∧ pE r2.val = true) ∧
               ((digNat r1.val k ≤ c ∧ digNat r2.val k ≤ c) ∧ ¬ (digNat r1.val k < c ∧ digNat r2.val k < c)) then
              let thresh' : Fin 6 → Nat := fun j => if j.val = k then c else thresh j
              extendSL d.val (by omega) (k + 1) (insert ik SL) (fun TL =>
                (-1 : Int) ^ TL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d,
                  (-1 : Int) ^ (S1.card + S2.card) *
                    (A_vec (mixFull d (k + 1) thresh' r1 r2) (TL ∪ S1) : Int) ^ v1 *
                    (A_vec (mixFull d (k + 1) thresh' r2 r1) (TL ∪ S2) : Int) ^ v2 *
                    ((RjFull d (k + 1) thresh' r1 r2 TL + AhFull d (k + 1) thresh' r1 r2 TL S1 +
                      AhFull d (k + 1) thresh' r2 r1 TL S2 : Nat) : Int) ^ (m - v1 - v2))
            else 0 := by
        intro c _
        let thresh' : Fin 6 → Nat := fun j => if j.val = k then c else thresh j
        have hpA' : ∀ r ∈ keptList, (pA r && decide (digNat r k < c)) =
            decide (∀ i ∈ insert ik SL, digNat r i.val < thresh' i) := by
          intro r hr; rw [hpA r hr]
          by_cases h1 : (∀ i ∈ SL, digNat r i.val < thresh i)
          · by_cases h2 : digNat r k < c
            · have ha : ∀ i ∈ insert ik SL, digNat r i.val < thresh' i := fun i hi => by
                rcases Finset.mem_insert.mp hi with rfl | hiS
                · simp [ik, thresh', h2]
                · have := hSL i hiS; simp only [thresh', show i.val ≠ k by omega, ↓reduceIte]; exact h1 i hiS
              rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true ha]; rfl
            · have hna : ¬ (∀ i ∈ insert ik SL, digNat r i.val < thresh' i) := fun ha =>
                h2 (by simpa [ik, thresh'] using ha ik (Finset.mem_insert_self ik SL))
              rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hna]; rfl
          · have hna : ¬ (∀ i ∈ insert ik SL, digNat r i.val < thresh' i) := fun ha => h1 fun i hi => by
              have := hSL i hi; simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using ha i (Finset.mem_insert_of_mem hi)
            rw [decide_eq_false h1, decide_eq_false hna]; rfl
        have hRj' : Rj = ∑ j : Fin 5, if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik SL then
            wt j * A_vec thresh' {x ∈ insert ik SL | x.val < j.val} else 0 := by
          rw [hRj]; apply Finset.sum_congr rfl; intro j _
          by_cases hjk : j.val < k
          · have hnot : (⟨j.val, by omega⟩ : Fin 6) ∉ insert ik SL ↔ (⟨j.val, by omega⟩ : Fin 6) ∉ SL := by
              simp [Finset.mem_insert, Fin.ext_iff, ik]; omega
            have hfil : {x ∈ insert ik SL | x.val < j.val} = {x ∈ SL | x.val < j.val} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, ik]
              exact ⟨fun ⟨hx, hxlt⟩ => hx.elim (fun h => by omega) (fun hxS => ⟨hxS, hxlt⟩),
                fun ⟨hxS, hxlt⟩ => ⟨Or.inr hxS, hxlt⟩⟩
            simp only [hjk, show j.val < k + 1 by omega, hnot, hfil]
            split_ifs
            · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor
              · intro h i hi; have := hSL i hi.1
                have h1 := h i hi; simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using h1
              · intro h i hi; have := hSL i hi.1
                have h1 := h i hi; simpa only [thresh', show i.val ≠ k by omega, ↓reduceIte] using h1
            · rfl
          · by_cases hjeq : j.val = k
            · have hm_eq : (⟨j.val, by omega⟩ : Fin 6) = ik := Fin.ext hjeq
              have hm : (⟨j.val, by omega⟩ : Fin 6) ∈ insert ik SL := hm_eq ▸ Finset.mem_insert_self ik SL
              simp [hjk, hm]
            · simp [hjk, show ¬ (j.val < k + 1) by omega]
        have h1 := ih (k := k + 1) (by omega) (insert ik SL)
          (fun i hi => by rcases Finset.mem_insert.mp hi with rfl | hiS; { simp [ik] }; { have := hSL i hiS; omega })
          thresh' (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k ≤ c)) Rj hpA' hRj' (by omega)
        have h2 := ih (k := k + 1) (by omega) (insert ik SL)
          (fun i hi => by rcases Finset.mem_insert.mp hi with rfl | hiS; { simp [ik] }; { have := hSL i hiS; omega })
          thresh' (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k < c)) Rj hpA' hRj' (by omega)
        rw [h1, h2, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r1 _
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r2 _
        by_cases hr : pE r1.val = true ∧ pE r2.val = true
        · by_cases hle : digNat r1.val k ≤ c ∧ digNat r2.val k ≤ c
          · by_cases hlt : digNat r1.val k < c ∧ digNat r2.val k < c
            · have hb1 : (pE r1.val && decide (digNat r1.val k ≤ c)) = true ∧ (pE r2.val && decide (digNat r2.val k ≤ c)) = true := by simp [hr, hle]
              have hb2 : (pE r1.val && decide (digNat r1.val k < c)) = true ∧ (pE r2.val && decide (digNat r2.val k < c)) = true := by simp [hr, hlt]
              rw [if_pos hb1, if_pos hb2, sub_self, if_neg (by tauto)]
            · have hb1 : (pE r1.val && decide (digNat r1.val k ≤ c)) = true ∧ (pE r2.val && decide (digNat r2.val k ≤ c)) = true := by simp [hr, hle]
              have hb2 : ¬ ((pE r1.val && decide (digNat r1.val k < c)) = true ∧ (pE r2.val && decide (digNat r2.val k < c)) = true) := by simp [hr, hlt]
              rw [if_pos hb1, if_neg hb2, sub_zero, if_pos ⟨hr, hle, hlt⟩]
          · have hlt : ¬ (digNat r1.val k < c ∧ digNat r2.val k < c) := fun h => hle ⟨by omega, by omega⟩
            have hb1 : ¬ ((pE r1.val && decide (digNat r1.val k ≤ c)) = true ∧ (pE r2.val && decide (digNat r2.val k ≤ c)) = true) := by simp [hr, hle]
            have hb2 : ¬ ((pE r1.val && decide (digNat r1.val k < c)) = true ∧ (pE r2.val && decide (digNat r2.val k < c)) = true) := by simp [hr, hlt]
            rw [if_neg hb1, if_neg hb2, sub_self, if_neg (by tauto)]
        · have hb1 : ¬ ((pE r1.val && decide (digNat r1.val k ≤ c)) = true ∧ (pE r2.val && decide (digNat r2.val k ≤ c)) = true) :=
            fun h => hr ⟨(Bool.and_eq_true _ _ |>.mp h.1).1, (Bool.and_eq_true _ _ |>.mp h.2).1⟩
          have hb2 : ¬ ((pE r1.val && decide (digNat r1.val k < c)) = true ∧ (pE r2.val && decide (digNat r2.val k < c)) = true) :=
            fun h => hr ⟨(Bool.and_eq_true _ _ |>.mp h.1).1, (Bool.and_eq_true _ _ |>.mp h.2).1⟩
          rw [if_neg hb1, if_neg hb2, sub_self, if_neg (fun h => hr h.1)]
      rw [Finset.sum_congr rfl h_ih_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r2 _
      by_cases hr : pE r1.val = true ∧ pE r2.val = true
      · simp only [hr, true_and, ↓reduceIte]
        let mk := max (digNat r1.val k) (digNat r2.val k)
        have hiff : ∀ c, ((digNat r1.val k ≤ c ∧ digNat r2.val k ≤ c) ∧ ¬ (digNat r1.val k < c ∧ digNat r2.val k < c)) ↔ mk = c := fun c => by
          dsimp [mk]; omega
        by_cases hmk0 : mk = 0
        · have hext0 : extendSL d.val (by omega) (k + 1) (insert ik SL) (fun TL =>
                (-1 : Int) ^ TL.card * ∑ S1 ∈ Sh_set d, ∑ S2 ∈ Sh_set d, (-1 : Int) ^ (S1.card + S2.card) *
                  (A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) : Int) ^ v1 *
                  (A_vec (mixFull d k thresh r2 r1) (TL ∪ S2) : Int) ^ v2 *
                  ((RjFull d k thresh r1 r2 TL + AhFull d k thresh r1 r2 TL S1 +
                    AhFull d k thresh r2 r1 TL S2 : Nat) : Int) ^ (m - v1 - v2)) = 0 := by
            rw [extendSL_eq_finset (by omega) (by omega) (insert ik SL)
              (fun i hi => by rcases Finset.mem_insert.mp hi with rfl | hiS; { simp [ik] }; { have := hSL i hiS; omega })]
            apply Finset.sum_eq_zero; intro TL hTL
            rw [Finset.mem_filter] at hTL
            have hikTL : ik ∈ TL := (Finset.mem_filter.mp (hTL.2.2 ▸ Finset.mem_insert_self ik SL)).1
            have hA0 : ∀ S1 : Finset (Fin 6), A_vec (mixFull d k thresh r1 r2) (TL ∪ S1) = 0 := fun S1 => by
              unfold A_vec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro u _ hbad; have hu := hbad ik (Finset.mem_union_left _ hikTL)
              have hm0 : mixFull d k thresh r1 r2 ik = 0 := by
                simp only [mixFull, ik, Nat.lt_irrefl, ↓reduceIte, mix, show k < d.val from hkd, ← digNat_fin]
                dsimp [mk] at hmk0; omega
              rw [hm0] at hu; omega
            apply mul_eq_zero_of_right
            apply Finset.sum_eq_zero
            intro S1 _; apply Finset.sum_eq_zero; intro S2 _
            rw [hA0 S1, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv1), mul_zero, zero_mul, zero_mul]
          rw [Finset.sum_eq_zero (fun c hc => if_neg (by rw [Finset.mem_Icc] at hc; rw [hiff c]; omega)), hext0]
        · have hmk_le : mk ≤ bgsCap k := by
            dsimp [mk]; exact max_le (digNat_le_cap r1 ⟨k, hk6⟩) (digNat_le_cap r2 ⟨k, hk6⟩)
          have hmem : mk ∈ Finset.Icc 1 (bgsCap k) := Finset.mem_Icc.mpr ⟨by omega, hmk_le⟩
          rw [Finset.sum_eq_single mk]
          · rw [if_pos ((hiff mk).mpr rfl)]
            congr 1; funext TL; congr 1; apply Finset.sum_congr rfl; intro S1 _
            apply Finset.sum_congr rfl; intro S2 _
            have hm_eq1 : mixFull d (k + 1) (fun j => if j.val = k then mk else thresh j) r1 r2 = mixFull d k thresh r1 r2 := by
              funext i; unfold mixFull; by_cases hik : i.val < k
              · simp only [hik, show i.val < k + 1 by omega, show i.val ≠ k by omega, ↓reduceIte]
              · by_cases hieq : i.val = k
                · simp only [hik, hieq, show k < k + 1 by omega, ↓reduceIte, mix, hkd, ← digNat_fin]
                  have hi_eq : i = ⟨k, hk6⟩ := Fin.ext hieq
                  rw [hi_eq]; simp [mk]
                · simp only [hik, show ¬ (i.val < k + 1) by omega, ↓reduceIte]
            have hm_eq2 : mixFull d (k + 1) (fun j => if j.val = k then mk else thresh j) r2 r1 = mixFull d k thresh r2 r1 := by
              funext i; unfold mixFull; by_cases hik : i.val < k
              · simp only [hik, show i.val < k + 1 by omega, show i.val ≠ k by omega, ↓reduceIte]
              · by_cases hieq : i.val = k
                · simp only [hik, hieq, show k < k + 1 by omega, ↓reduceIte, mix, hkd, ← digNat_fin]
                  have hi_eq : i = ⟨k, hk6⟩ := Fin.ext hieq
                  rw [hi_eq, max_comm]; simp [mk]
                · simp only [hik, show ¬ (i.val < k + 1) by omega, ↓reduceIte]
            have hRj_eq : RjFull d (k + 1) (fun j => if j.val = k then mk else thresh j) r1 r2 TL = RjFull d k thresh r1 r2 TL := by
              unfold RjFull; simp only [hm_eq1]
            have hAh_eq1 : AhFull d (k + 1) (fun j => if j.val = k then mk else thresh j) r1 r2 TL S1 = AhFull d k thresh r1 r2 TL S1 := by
              unfold AhFull; simp only [hm_eq1]
            have hAh_eq2 : AhFull d (k + 1) (fun j => if j.val = k then mk else thresh j) r2 r1 TL S2 = AhFull d k thresh r2 r1 TL S2 := by
              unfold AhFull; simp only [hm_eq2]
            rw [hm_eq1, hm_eq2, hRj_eq, hAh_eq1, hAh_eq2]
          · intro c _ hc; rw [if_neg (by rw [hiff c]; exact Ne.symm hc)]
          · intro hbad; exact absurd hmem hbad
      · simp [hr]

theorem jLowStepSpec_0_eq_ieJSum (d : Fin 5) {m v1 v2 : Nat} (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) :
    jLowStepSpec d 0 (fun _ => true) (fun _ => true) 0 m v1 v2 = ieJSum m v1 v2 d := by
  have hs := jLowStepSpec_eq_sum d (k := 0) (Nat.zero_le _) ∅
    (fun i hi => absurd hi (Finset.notMem_empty i)) (fun _ => 0) (fun _ => true) (fun _ => true) 0
    (fun _ _ => rfl) (by symm; apply Finset.sum_eq_zero; intro j _; split_ifs with hj <;> [omega; rfl])
    (m := m) hv1 hv2
  simp only [Finset.card_empty, pow_zero, one_mul] at hs
  rw [hs]; unfold ieJSum
  have hSL : Finset.univ.filter (fun T : Finset (Fin 6) => (∀ i ∈ T, i.val < d.val) ∧ {x ∈ T | x.val < 0} = ∅) = SL_set d := by
    ext T; simp [SL_set]
  have hm0 : ∀ r1 r2, mixFull d 0 (fun _ => 0) r1 r2 = mix d r1 r2 := fun r1 r2 => by
    funext i; unfold mixFull; simp
  have hRj0 : ∀ r1 r2 TL, RjFull d 0 (fun _ => 0) r1 r2 TL = Rj_low d r1 r2 TL := fun r1 r2 TL => by
    unfold RjFull Rj_low; simp only [hm0]
  have hAh0 : ∀ r1 r2 TL S1, AhFull d 0 (fun _ => 0) r1 r2 TL S1 = Ah d r1 r2 TL S1 := fun r1 r2 TL S1 => by
    unfold AhFull Ah; simp only [hm0]
  rw [Finset.sum_comm]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r1 _
  apply Finset.sum_congr rfl; intro r2 _
  simp only [eq_self_iff_true, and_self, ↓reduceIte]
  rw [extendSL_eq_finset (by omega) (Nat.zero_le _) ∅ (fun i hi => absurd hi (Finset.notMem_empty i)), hSL]
  apply Finset.sum_congr rfl; intro SL _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S2 _
  rw [hm0 r1 r2, hm0 r2 r1, hRj0 r1 r2 SL, hAh0 r1 r2 SL S1, hAh0 r2 r1 SL S2, pow_add, pow_add]; ring

theorem j0Run_eq_ieJSum :
    VecBound 46 j0Run J_LIMB_BOUND (jSpecOf (fun m v1 v2 => ieJSum m v1 v2 0)) := by
  refine vecBound_congr j0Run_vecBound fun i _ => ?_
  unfold jSpecOf
  have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
  have hv2 : 1 ≤ jSlotV2 i := by unfold jSlotV2; split_ifs <;> omega
  exact jLowStepSpec_0_eq_ieJSum ⟨0, by omega⟩ hv1 hv2

theorem j1EvalList_eq_ieJSum :
    VecBound 46 (j1EvalList j1All) J_LIMB_BOUND (jSpecOf (fun m v1 v2 => ieJSum m v1 v2 1)) := by
  refine vecBound_congr j1EvalList_vecBound fun i _ => ?_
  unfold jSpecOf
  have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
  have hv2 : 1 ≤ jSlotV2 i := by unfold jSlotV2; split_ifs <;> omega
  exact jLowStepSpec_0_eq_ieJSum ⟨1, by omega⟩ hv1 hv2

theorem j2EvalList_eq_ieJSum :
    VecBound 46 (j2EvalList f2Lvl2All) J_LIMB_BOUND (jSpecOf (fun m v1 v2 => ieJSum m v1 v2 2)) := by
  refine vecBound_congr j2EvalList_vecBound fun i _ => ?_
  unfold jSpecOf
  have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
  have hv2 : 1 ≤ jSlotV2 i := by unfold jSlotV2; split_ifs <;> omega
  exact jLowStepSpec_0_eq_ieJSum ⟨2, by omega⟩ hv1 hv2

theorem j3EvalList_eq_ieJSum :
    VecBound 46 (j3EvalList f2Lvl2All) J_LIMB_BOUND (jSpecOf (fun m v1 v2 => ieJSum m v1 v2 3)) := by
  refine vecBound_congr j3EvalList_vecBound fun i _ => ?_
  unfold jSpecOf
  have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
  have hv2 : 1 ≤ jSlotV2 i := by unfold jSlotV2; split_ifs <;> omega
  exact jLowStepSpec_0_eq_ieJSum ⟨3, by omega⟩ hv1 hv2

theorem j4EvalList_eq_ieJSum :
    VecBound 46 (j4EvalList f2Lvl2All) J_LIMB_BOUND (jSpecOf (fun m v1 v2 => ieJSum m v1 v2 4)) := by
  refine vecBound_congr j4EvalList_vecBound fun i _ => ?_
  unfold jSpecOf
  have hv1 : 1 ≤ jSlotV1 i := by unfold jSlotV1; split_ifs <;> omega
  have hv2 : 1 ≤ jSlotV2 i := by unfold jSlotV2; split_ifs <;> omega
  exact jLowStepSpec_0_eq_ieJSum ⟨4, by omega⟩ hv1 hv2

end TopBridges

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
