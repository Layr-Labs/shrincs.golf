import ShrincsGolfCandidate.ShrincsWotsReferenceDigits
import Mathlib.Algebra.BigOperators.Fin

namespace ShrincsGolfCandidate.ShrincsWotsChecksumRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsWotsChecksumState
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def message (s : MachineState) : Bytes 16 := s.getReg .x11 ++ s.getReg .x10

private theorem nibbles_nat (x : BitVec 8) :
    ((x.setWidth 64 &&& 15#64) + (x.setWidth 64 >>> 4)).toNat = x.toNat%16 + x.toNat/16 := by
  have hx := x.isLt
  have hm := Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  norm_num only [Nat.reducePow, Nat.reduceSub] at hm
  norm_num only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 18446744073709551616), hm]
  omega

private theorem byte_value (s : MachineState) (i : Fin 16) :
    byteWord s i.val = ((message s).extractLsb' (8*i.val) 8).setWidth 64 := by
  fin_cases i <;> norm_num only [byteWord, message, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceLT, if_true, if_false]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      BitVec.getLsbD_ushiftRight]
    interval_cases j <;> simp

theorem nibble_value (s : MachineState) (i : Fin 16) :
    (nibbleWord s i.val).toNat = ((message s).extractLsb' (8*i.val) 8).toNat%16 +
      ((message s).extractLsb' (8*i.val) 8).toNat/16 := by
  rw [nibbleWord, byte_value, nibbles_nat]

theorem digits_sum (s : MachineState) :
    (ShrincsWotsReferenceDigits.digits (message s)).sum =
      (Finset.range 16).sum (fun i => (nibbleWord s i).toNat) := by
  rw [← ShrincsWotsReferenceDigits.reference_digits]
  change (SLHDSA.base2b (ShrincsBytes.unpack (message s)).toList 4 32).sum = _
  have hh := ShrincsWotsReferenceDigits.base2b_nibbles (ShrincsBytes.unpack (message s)).toList 0
  rw [Vector.length_toList] at hh
  change SLHDSA.base2bGo 4 32 (ShrincsBytes.unpack (message s)).toList 0 0 = _ at hh
  rw [SLHDSA.base2b, hh, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  simp_rw [nibble_value]
  simp only [ShrincsBytes.unpack, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, UInt8.toNat_ofBitVec, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.reduceMul]
  ac_rfl

private theorem checksum_sum (f : Nat → Nat) (n : Nat) (hf : ∀ i, i < n → f i ≤ 30) :
    ShrincsWotsChecksum.checksum f n + (Finset.range n).sum f = 30*n := by
  induction n with
  | zero => simp [ShrincsWotsChecksum.checksum]
  | succ n ih =>
    have hprev := ih (by intro i hi; exact hf i (by omega))
    have hlast := hf n (by omega)
    rw [Finset.sum_range_succ]
    change (ShrincsWotsChecksum.checksum f n + 30 - f n) +
      ((Finset.range n).sum f + f n) = 30*(n+1)
    calc
      _ = (ShrincsWotsChecksum.checksum f n + (Finset.range n).sum f) + 30 := by omega
      _ = 30*(n+1) := by rw [hprev]; omega

theorem register_checksum (s : MachineState) :
    ((beforeDigits.res.toState s).getReg .x12).toNat =
      SLHDSA.WotsChecksum.wotsChecksumValue 16
        (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s))) := by
  have hcomp := checksum_sum (fun i => (nibbleWord s i).toNat) 16
    (by intro i hi; exact nibble_bound s i)
  have href := SLHDSA.WotsChecksum.wotsChecksumValue_add_sum_eq 16
    (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s)))
    (SLHDSA.wotsMsgDigitsCore_mem_lt ShrincsSha2.primitives.core _)
  rw [SLHDSA.wotsMsgDigitsCore_length] at href
  change SLHDSA.WotsChecksum.wotsChecksumValue 16
      (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s))) +
      (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s))).sum = 480 at href
  rw [ShrincsWotsReferenceDigits.reference_digits, digits_sum] at href
  rw [register_nat]
  rw [ShrincsWotsReferenceDigits.reference_digits]
  omega

theorem checksum_digit (s : MachineState) (i : Fin 3) :
    (ShrincsWotsChecksumDigits.checksumDigit s i).toNat =
      (SLHDSA.WotsChecksum.digitsOfBaseW (SLHDSA.WotsChecksum.wotsChecksumValue 16
        (SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack (message s))))
        16 3).getD i.val 0 := by
  rw [← register_checksum s]
  have hb := register_bound s
  unfold ShrincsWotsChecksumDigits.checksumDigit
  generalize hc : (beforeDigits.res.toState s).getReg .x12 = c at hb ⊢
  fin_cases i <;>
    norm_num [ShrincsWotsChecksumDigits.checksumDigit, SLHDSA.WotsChecksum.digitsOfBaseW,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;> omega

end ShrincsGolfCandidate.ShrincsWotsChecksumRefinement
#print axioms ShrincsGolfCandidate.ShrincsWotsChecksumRefinement.register_checksum
#print axioms ShrincsGolfCandidate.ShrincsWotsChecksumRefinement.checksum_digit
