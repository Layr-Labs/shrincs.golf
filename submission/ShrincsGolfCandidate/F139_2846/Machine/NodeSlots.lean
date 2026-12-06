import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxHeartbeats 800000

/-- Three aligned words hold the request words and the remaining NodeC bit.
    The high bit of the second word is needed for radix digits 128–138. -/
def chainSlot (n : NodeC) : BitVec 64 × BitVec 64 × BitVec 64 :=
  ((nodeCWords n).1, (nodeCWords n).2, BitVec.ofNat 64 (nodeCBit120 n))

theorem chainSlot_injective : Function.Injective chainSlot := by
  intro a b h
  apply nodeCWords_bit120_injective
  · apply Prod.ext
    · exact congrArg (fun x : BitVec 64 × BitVec 64 × BitVec 64 => x.1) h
    · exact congrArg (fun x => x.2.1) h
  · have hh := congrArg (fun x => x.2.2.toNat) h
    simp only [chainSlot, BitVec.toNat_ofNat] at hh
    have ha := nodeCBit120_lt a
    have hb := nodeCBit120_lt b
    omega

/-- The arithmetic used by the RV64 sequence of three unsigned remainders. -/
def digitWord (w2 w3 : BitVec 64) : BitVec 64 :=
  let r2 := w2 % 139
  let r3 := w3 % 139
  (((r3 <<< 2) + r3 + (r3 <<< 3)) + r2) % 139

theorem digitWord_toNat (w2 w3 : BitVec 64) :
    (digitWord w2 w3).toNat = (w2.toNat % 139 + 13 * (w3.toNat % 139)) % 139 := by
  unfold digitWord
  simp only [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (139 : BitVec 64).toNat = 139 from rfl]
  change (((((w3.toNat % 139 * 4) % 2 ^ 64 + w3.toNat % 139) % 2 ^ 64 +
    (w3.toNat % 139 * 8) % 2 ^ 64) % 2 ^ 64 + w2.toNat % 139) % 2 ^ 64) % 139 = _
  have hb : w3.toNat % 139 < 139 := Nat.mod_lt _ (by decide)
  have hc : w2.toNat % 139 < 139 := Nat.mod_lt _ (by decide)
  simp only [Nat.mod_eq_of_lt (show w3.toNat % 139 * 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show w3.toNat % 139 * 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show w3.toNat % 139 * 4 + w3.toNat % 139 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show w3.toNat % 139 * 4 + w3.toNat % 139 +
      w3.toNat % 139 * 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show w3.toNat % 139 * 4 + w3.toNat % 139 +
      w3.toNat % 139 * 8 + w2.toNat % 139 < 2 ^ 64 by omega)]
  congr 1
  omega

theorem digitWord_answer (a : BitVec 256) :
    digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64) =
      BitVec.ofNat 64 (digit139 a).val := by
  apply BitVec.eq_of_toNat_eq
  rw [digitWord_toNat]
  have hd : (digit139 a).val < 2 ^ 64 := by
    have := (digit139 a).isLt
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  rfl

theorem packNodeM_high (n : NodeM) :
    (packNodeM n).2 =
      n.2.1.zeroExtend 64 ||| (BitVec.ofNat 64 n.2.2.val <<< 56) := by
  have hlo := n.2.1.isLt
  have hhi := n.2.2.isLt
  have hz : n.2.1.zeroExtend 64 = BitVec.ofNat 64 n.2.1.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [hz]
  change BitVec.ofNat 64 (n.2.1.toNat + n.2.2.val * 2 ^ 56) =
    BitVec.ofNat 64 n.2.1.toNat ||| (BitVec.ofNat 64 n.2.2.val <<< 56)
  exact (bv_or_shift_eq_add hlo (by decide) (by omega)).symm

private theorem answerLowHigh (a : BitVec 256) :
    ((a.extractLsb' 64 57).extractLsb' 0 56).zeroExtend 64 =
      (a.extractLsb' 64 64 <<< 8) >>> 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 56
  · simp [hi, h, show i < 57 by omega, show 8 + i < 64 by omega]
  · simp [h, show ¬ 8 + i < 64 by omega]

private theorem topBit {w : Nat} (a : BitVec w) :
    BitVec.ofNat 64 ((a.extractLsb' 64 57).toNat / 2 ^ 56) =
      (a.extractLsb' 64 64 <<< 7) >>> 63 := by
  have hz : BitVec.ofNat 64 ((a.extractLsb' 64 57).toNat / 2 ^ 56) =
      (a.extractLsb' 64 57 >>> 56).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [hz]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  by_cases h : i = 0
  · subst i
    rfl
  · simp [show ¬ 56 + i < 57 by omega, show ¬ 63 + i < 64 by omega]

theorem chainSlot_answer (a : BitVec 256) :
    chainSlot (loNodeC a) =
      (a.extractLsb' 0 64,
        ((a.extractLsb' 64 64 <<< 8) >>> 8) |||
          (digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64) <<< 56),
        (a.extractLsb' 64 64 <<< 7) >>> 63) := by
  rw [digitWord_answer]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (packNodeM (_, (a.extractLsb' 64 57).extractLsb' 0 56, digit139 a)).2 = _
    rw [packNodeM_high]
    rw [answerLowHigh]
  · exact topBit a

private theorem seedHigh (a : BitVec 128) :
    ((a.extractLsb' 64 57).extractLsb' 0 56).zeroExtend 64 |||
      ((a.extractLsb' 121 7).zeroExtend 64 <<< 56) =
      (a.extractLsb' 64 64 &&& 0x00ffffffffffffff#64) |||
        ((a.extractLsb' 64 64 >>> 1) &&& 0x7f00000000000000#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hLow : (0x00ffffffffffffff#64).getLsbD i = decide (i < 56) := by
    interval_cases i <;> decide
  have hHigh : (0x7f00000000000000#64).getLsbD i = decide (56 ≤ i ∧ i < 63) := by
    interval_cases i <;> decide
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, hLow, hHigh, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases h : i < 56
  · simp [hi, h, show i < 57 by omega, show ¬ 56 ≤ i by omega]
  · by_cases h' : i < 63
    · simp [hi, h, h', show i - 56 < 7 by omega, show 56 ≤ i by omega,
        show i - 56 < 64 by omega, show 1 + i < 64 by omega,
        show 121 + (i - 56) = 64 + (1 + i) by omega]
    · simp [h, h', show ¬ i - 56 < 7 by omega]

theorem chainSlot_seed (a : BitVec 128) :
    chainSlot (seedNodeC a) =
      (a.extractLsb' 0 64,
        (a.extractLsb' 64 64 &&& 0x00ffffffffffffff#64) |||
          ((a.extractLsb' 64 64 >>> 1) &&& 0x7f00000000000000#64),
        (a.extractLsb' 64 64 <<< 7) >>> 63) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (packNodeM (a.extractLsb' 0 64, (a.extractLsb' 64 57).extractLsb' 0 56,
      (seedNodeC a).2.2)).2 = _
    rw [packNodeM_high]
    have hd : BitVec.ofNat 64 (seedNodeC a).2.2.val = (a.extractLsb' 121 7).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [seedNodeC, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [hd]
    exact seedHigh a
  · exact topBit a

end ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
