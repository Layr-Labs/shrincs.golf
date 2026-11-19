import ShrincsGolfCandidate.ShrincsWotsChecksumDigits
import ShrincsGolfCandidate.ShrincsWotsSecurity

namespace ShrincsGolfCandidate.ShrincsWotsReferenceDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem filled (xs : List UInt8) (total bits : Nat) (h : 4 ≤ bits) :
    SLHDSA.base2bFill 4 xs total bits = (xs, total, bits) := by
  cases xs <;> simp [SLHDSA.base2bFill, h]

private theorem fill_byte (x : UInt8) (xs : List UInt8) (total : Nat) :
    SLHDSA.base2bFill 4 (x :: xs) total 0 = (xs, total*256+x.toNat, 8) := by
  simp only [SLHDSA.base2bFill, show ¬ 4 ≤ 0 by decide, if_false, Nat.zero_add]
  exact filled xs _ 8 (by decide)

theorem base2b_nibbles (xs : List UInt8) (total : Nat) :
    SLHDSA.base2bGo 4 (2*xs.length) xs total 0 =
      xs.flatMap (fun x => [x.toNat/16, x.toNat%16]) := by
  induction xs generalizing total with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, show 2*(xs.length+1) = (2*xs.length+1)+1 by omega]
    simp only [SLHDSA.base2bGo, fill_byte, Nat.reduceSub, filled xs _ 4 (by decide),
      Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.div_one, ih, List.flatMap_cons,
      List.cons_append, List.nil_append]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    congr 1
    · omega
    · congr 1
      omega

private theorem nibble_hi (x : BitVec 8) : (x.extractLsb' 4 4).toNat = x.toNat / 16 := by
  have hx := x.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  norm_num at hx ⊢
  omega

private theorem nibble_lo (x : BitVec 8) : (x.extractLsb' 0 4).toNat = x.toNat % 16 := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem slice_nibble (x : BitVec 128) (off shift : Nat) (h : shift+4 ≤ 8) :
    (x.extractLsb' off 8).extractLsb' shift 4 = x.extractLsb' (off+shift) 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have hb : shift+i < 8 := by omega
  simp [hi, hb, Nat.add_assoc]

def digits (x : Bytes 16) : List Nat := List.ofFn fun i : Fin 32 =>
  (x.extractLsb' (8*(i.val/2) + if i.val%2 = 0 then 4 else 0) 4).toNat

theorem reference_digits (x : Bytes 16) :
    SLHDSA.wotsMsgDigitsCore ShrincsSha2.primitives.core (ShrincsBytes.unpack x) = digits x := by
  change SLHDSA.base2b (ShrincsBytes.unpack x).toList 4 32 = _
  have hh := base2b_nibbles (ShrincsBytes.unpack x).toList 0
  rw [Vector.length_toList] at hh
  change SLHDSA.base2bGo 4 32 (ShrincsBytes.unpack x).toList 0 0 = _ at hh
  rw [SLHDSA.base2b, hh]
  simp only [ShrincsBytes.unpack, Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    UInt8.toNat_ofBitVec, digits]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_mk, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false,
    ← nibble_hi, ← nibble_lo]
  simp only [slice_nibble x _ 4 (by decide), slice_nibble x _ 0 (by decide),
    Nat.reduceAdd, Nat.add_zero, Nat.one_ne_zero, if_false]

end ShrincsGolfCandidate.ShrincsWotsReferenceDigits
#print axioms ShrincsGolfCandidate.ShrincsWotsReferenceDigits.reference_digits
