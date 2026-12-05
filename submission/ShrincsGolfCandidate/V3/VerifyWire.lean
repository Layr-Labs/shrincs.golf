import ShrincsGolfCandidate.V3.WireViews
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyWire

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 CounterWire RvCommon

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def fields (a b c : Word) : Groups :=
  ⟨a.extractLsb' 43 21, b.extractLsb' 0 15, b.extractLsb' 15 15,
   b.extractLsb' 30 15, b.extractLsb' 45 15, c.extractLsb' 0 21⟩

theorem fields_wire (w : Bytes 2935) :
    fields (w.extractLsb' 23296 64) (w.extractLsb' 23360 64) (w.extractLsb' 23424 64) =
      (readShort w).2 := by
  apply Groups.ext <;>
    simp (discharger := decide) only [fields, readShort, splitAt, extract_inside, Nat.reduceAdd, Nat.zero_add]

theorem rank_slice (c : Word) :
    (c <<< (43 : Nat)) >>> (43 : Nat) = (c.extractLsb' 0 21).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 21
  · simp [h, hi, show 43 + i < 64 by omega, show 43 ≤ 43 + i by omega]
  · by_cases h2 : 43 + i < 64
    · omega
    · simp [h, h2, hi]

theorem lo0_slice (b : Word) :
    (b <<< (49 : Nat)) >>> (49 : Nat) = (b.extractLsb' 0 15).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 15
  · simp [h, hi, show 49 + i < 64 by omega, show 49 ≤ 49 + i by omega]
  · simp [h, hi, show ¬(49 + i < 64) by omega]

theorem lo1_slice (b : Word) :
    (b <<< (34 : Nat)) >>> (49 : Nat) = (b.extractLsb' 15 15).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 15
  · simp [h, hi, show 49 + i < 64 by omega, show 34 ≤ 49 + i by omega, show 49 + i - 34 = 15 + i by omega]
  · simp [h, hi, show ¬(49 + i < 64) by omega]

theorem lo2_slice (b : Word) :
    (b <<< (19 : Nat)) >>> (49 : Nat) = (b.extractLsb' 30 15).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 15
  · simp [h, hi, show 49 + i < 64 by omega, show 19 ≤ 49 + i by omega, show 49 + i - 19 = 30 + i by omega]
  · simp [h, hi, show ¬(49 + i < 64) by omega]

theorem lo3_slice (b : Word) :
    (b <<< (4 : Nat)) >>> (49 : Nat) = (b.extractLsb' 45 15).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < 15
  · simp [h, hi, show 49 + i < 64 by omega, show 4 ≤ 49 + i by omega, show 49 + i - 4 = 45 + i by omega]
  · simp [h, hi, show ¬(49 + i < 64) by omega]

theorem gF_slice (a : Word) :
    a >>> (43 : Nat) = (a.extractLsb' 43 21).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 21
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge a (43 + i) (by omega)]

theorem forest_value (w : Bytes 2935) :
    (w.extractLsb' 23360 64 >>> (60 : Nat)) ||| ((w.extractLsb' 23424 64 >>> (21 : Nat)) <<< (4 : Nat)) =
      (readShort w).1.bgs.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', readShort, splitAt, BitVec.getLsbD_append]
  by_cases h4 : i < 4
  · simp [h4, hi, show ¬(4 ≤ i) by omega, show 60 + i < 64 by omega,
      show 23360 + (60 + i) = 23420 + i by omega,
      show 23420 + i < 23424 by omega, show 23420 + i < 23445 by omega]
  · by_cases h39 : i < 39
    · have hge : 4 ≤ i := by omega
      simp only [h4, h39, hge, hi, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.false_or, Bool.not_false, if_false, if_true, show ¬(60 + i < 64) by omega,
        show 21 + (i - 4) < 64 by omega, show i - 4 < 35 by omega,
        show 23424 + (21 + (i - 4)) = 23445 + (i - 4) by omega]
    · have hge : 4 ≤ i := by omega
      have hbig : 23480 ≤ 23424 + (21 + (i - 4)) := by omega
      simp only [h4, h39, hge, hi, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.false_or, Bool.not_false, if_false, show ¬(60 + i < 64) by omega,
        BitVec.getLsbD_of_ge w _ hbig]
      by_cases h64 : 21 + (i - 4) < 64 <;> simp [h64, show ¬(i - 4 < 35) by omega]

theorem gather_ht (lo : BitVec 15) (hi : Nat) (k : Nat) (hhi : hi ≤ 81) (hk : k ≤ 10) :
    (lo.zeroExtend 64 ||| (BitVec.ofNat 64 hi <<< (15 : Nat))) * BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k * (lo.toNat + 32768 * hi)) := by
  have maxLo : lo.toNat < 32768 := lo.isLt
  have hlo : lo.zeroExtend 64 = BitVec.ofNat 64 lo.toNat := (BitVec.ofNat_toNat 64 _).symm
  rw [hlo, word_or_shift _ _ _ maxLo (by omega), ofNat64_mul]
  exact congrArg (BitVec.ofNat 64) (by rw [Nat.mul_comm, show 2 ^ 15 = 32768 by decide, Nat.mul_comm hi 32768])

theorem gather_fts (gF : BitVec 21) :
    gF.zeroExtend 64 * BitVec.ofNat 64 10 = BitVec.ofNat 64 (10 * gF.toNat) := by
  have hgf : gF.zeroExtend 64 = BitVec.ofNat 64 gF.toNat := (BitVec.ofNat_toNat 64 _).symm
  rw [hgf, ofNat64_mul]
  exact congrArg (BitVec.ofNat 64) (Nat.mul_comm _ _)

end ShrincsGolfCandidate.V3.VerifyWire
