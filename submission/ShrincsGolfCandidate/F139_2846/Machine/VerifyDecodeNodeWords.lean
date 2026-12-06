import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec
import ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodeWords

open ShrincsGolf
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open private fromChain fromMerkle from ShrincsGolfCandidate.F139_2846.Wire

theorem extract_extract {n : Nat} (raw : BitVec n) (p width index size : Nat)
    (h : index + size ≤ width) :
    (raw.extractLsb' p width).extractLsb' index size = raw.extractLsb' (p + index) size := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, show index + j < width by omega,
    decide_true, Bool.true_and, Nat.add_assoc]

/-- Mask the extra byte of a 64-bit load from the upper end of a packed node. -/
theorem mask_payload {n : Nat} (raw : BitVec n) (p : Nat) :
    (raw.extractLsb' p 64 &&& 0x00ffffffffffffff#64) = (raw.extractLsb' p 56).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0x00ffffffffffffff#64 : BitVec 64).getLsbD i = decide (i < 56) := by
    interval_cases i <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    hm, hi, decide_true, Bool.true_and, Bool.and_comm]

private theorem chain_high (low : BitVec 120) (bit : BitVec 1) (d : Fin 139) :
    (fromChain low bit d).2.1.extractLsb' 0 56 = low.extractLsb' 64 56 := by
  apply BitVec.eq_of_toNat_eq
  simp only [fromChain, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Connect the three machine words to the chain node reconstructed by the wire codec. -/
theorem chain {n : Nat} (raw : BitVec n) (p : Nat) (bit : BitVec 1) (d : Fin 139) :
    let node := fromChain (raw.extractLsb' p 120) bit d
    (nodeCWords node).1 = raw.extractLsb' p 64 ∧
      (nodeCWords node).2 =
        (raw.extractLsb' (p + 64) 64 &&& 0x00ffffffffffffff#64) |||
          (BitVec.ofNat 64 d.val <<< (56 : Nat)) ∧ nodeCBit120 node = bit.toNat := by
  dsimp only
  constructor
  · exact extract_extract raw p 120 0 64 (by decide)
  · constructor
    · change (packNodeM (_, (fromChain (raw.extractLsb' p 120) bit d).2.1.extractLsb' 0 56, d)).2 = _
      rw [packNodeM_high, chain_high, extract_extract raw p 120 64 56 (by decide), mask_payload]
    · have hLow := (raw.extractLsb' p 120).isLt
      have hBit := bit.isLt
      simp only [nodeCBit120, fromChain, BitVec.toNat_ofNat]
      omega

/-- Connect the two stored words to a reconstructed Merkle sibling. -/
theorem merkle {n : Nat} (raw : BitVec n) (p : Nat) (d : Fin 139) :
    let node := fromMerkle (raw.extractLsb' p 120) d
    (packNodeM node).1 = raw.extractLsb' p 64 ∧
      (packNodeM node).2 =
        (raw.extractLsb' (p + 64) 64 &&& 0x00ffffffffffffff#64) |||
          (BitVec.ofNat 64 d.val <<< (56 : Nat)) := by
  dsimp only
  constructor
  · exact extract_extract raw p 120 0 64 (by decide)
  · rw [packNodeM_high]
    change ((raw.extractLsb' p 120).extractLsb' 64 56).zeroExtend 64 ||| _ = _
    rw [extract_extract raw p 120 64 56 (by decide), mask_payload]
    rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodeWords
