import ShrincsGolfCandidate.R2a.DigitsCarry

namespace ShrincsGolfCandidate.V3.Digits

open ShrincsGolfCandidate.R2a.Digits

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def plainLo (l : Fin 4) (lo : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (lo.toNat % htLimLo l)

def plainHi (l : Fin 4) (lo hi : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (hi.toNat % htLimHiC l + htLimHiC l * (htTargetSum l - carryPrefix l lo hi))

private theorem plain_limits (l : Fin 4) (lo hi : BitVec 64) (v : wotsValidC l lo hi = true) :
    hi.toNat % htLimHiC l + htLimHiC l * (htTargetSum l - carryPrefix l lo hi) < htLimHi l := by
  have cap := (show htTargetSum l - carryPrefix l lo hi < htW l by
    simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at v; exact v.2)
  have rem := Nat.mod_lt hi.toNat (htLimHiC_pos l)
  have fact : htLimHi l = htLimHiC l * htW l := by fin_cases l <;> decide
  rw [fact]
  calc
    _ < htLimHiC l * (htTargetSum l - carryPrefix l lo hi) + htLimHiC l := by omega
    _ = htLimHiC l * ((htTargetSum l - carryPrefix l lo hi) + 1) := by rw [Nat.mul_succ]
    _ ≤ _ := Nat.mul_le_mul_left _ cap

theorem plainLo_val (l : Fin 4) (lo : BitVec 64) :
    (plainLo l lo).toNat = lo.toNat % htLimLo l := by
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (htLimLo_pos l)).trans_le (by fin_cases l <;> decide))

theorem plainHi_val (l : Fin 4) (lo hi : BitVec 64) (v : wotsValidC l lo hi = true) :
    (plainHi l lo hi).toNat = hi.toNat % htLimHiC l + htLimHiC l * (htTargetSum l - carryPrefix l lo hi) := by
  exact Nat.mod_eq_of_lt ((plain_limits l lo hi v).trans_le (by fin_cases l <;> decide))

theorem plainDigit (l : Fin 4) (lo hi : BitVec 64) (v : wotsValidC l lo hi = true) (c : Fin (htL l)) :
    extractDigit l (plainLo l lo) (plainHi l lo hi) c = extractDigitC l lo hi c := by
  have len := htL_eq l
  have hc := c.isLt
  have cap : htTargetSum l - carryPrefix l lo hi < htW l := by
    simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at v; exact v.2
  by_cases low : c.val < htLLo l
  · have pre : c.val < htL l - 1 := by omega
    simp only [extractDigit, extractDigitC, carryDigit, low, pre, if_true, plainLo_val]
    exact baseWDigit_mod _ _ _ _ low
  · simp only [extractDigit, low, if_false, plainHi_val _ _ _ v]
    by_cases pre : c.val < htL l - 1
    · simp only [extractDigitC, pre, if_true, carryDigit, low, if_false, htLimHiC]
      rw [baseWDigit_add_mul _ _ _ _ _ (by omega), baseWDigit_mod _ _ _ _ (by omega)]
    · simp only [extractDigitC, pre, if_false, baseWDigit,
        show c.val - htLLo l = htLHiC l by omega]
      change (_ + htLimHiC l * _) / htLimHiC l % htW l = _
      rw [Nat.add_mul_div_left _ _ (htLimHiC_pos l), Nat.div_eq_of_lt (Nat.mod_lt _ (htLimHiC_pos l)),
        Nat.zero_add, Nat.mod_eq_of_lt cap]

theorem plainAccept (l : Fin 4) (lo hi : BitVec 64) (v : wotsValidC l lo hi = true) :
    wotsAccept l (plainLo l lo) (plainHi l lo hi) = true := by
  simp only [wotsAccept, Bool.and_eq_true, decide_eq_true_eq, plainLo_val, plainHi_val _ _ _ v]
  refine ⟨⟨Nat.mod_lt _ (htLimLo_pos l), plain_limits l lo hi v⟩, ?_⟩
  simpa only [digitSum, plainDigit _ _ _ v] using extractDigitC_sum l lo hi v

theorem payloadWordBound (l : Fin 4) (lo hi : BitVec 64) : payloadC l lo hi < 2 ^ 64 := by
  have hlo := lo.isLt
  have hhi := hi.isLt
  have b : lo.toNat / htLimLo l + htR l * (hi.toNat / htLimHiC l) ≤
      (2^64-1) / htLimLo l + htR l * ((2^64-1) / htLimHiC l) :=
    Nat.add_le_add (Nat.div_le_div_right (by omega)) (Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega)))
  exact b.trans_lt (by fin_cases l <;> decide)

theorem prefixWordBound (l : Fin 4) (lo hi : BitVec 64) : carryPrefix l lo hi < 2 ^ 64 := by
  have le : carryPrefix l lo hi ≤ (htL l - 1) * htW l := by
    unfold carryPrefix
    calc
      _ ≤ ∑ _ ∈ Finset.range (htL l - 1), htW l := Finset.sum_le_sum fun i _ => (carryDigit_lt l lo hi i).le
      _ = _ := by simp
  exact le.trans_lt (by fin_cases l <;> decide)

end ShrincsGolfCandidate.V3.Digits
