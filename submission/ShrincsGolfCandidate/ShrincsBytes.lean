import ShrincsGolfCandidate.LegacyGolf
import ShrincsGolfCandidate.SlhDsa.Encoding

/-!
# Byte representation at the competition boundary

The reference uses vectors of UInt8; the competition uses little-endian BitVecs.
These conversions preserve every bit and do not truncate or reverse message bytes.
-/

namespace ShrincsGolfCandidate.ShrincsBytes

def unpack {n : Nat} (value : LegacyGolf.Bytes n) : SLHDSA.Bytes n :=
  Vector.ofFn fun i => UInt8.ofBitVec (value.extractLsb' (8 * i.val) 8)

def pack {n : Nat} (bytes : SLHDSA.Bytes n) : LegacyGolf.Bytes n :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin (8 * n) =>
    (bytes[i.val / 8]'(by omega)).toBitVec.getLsbD (i.val % 8))).cast (by simp)

theorem getLsbD_pack {n : Nat} (bytes : SLHDSA.Bytes n) (i : Nat) (hi : i < 8 * n) :
    (pack bytes).getLsbD i =
      (bytes[i / 8]'(by omega)).toBitVec.getLsbD (i % 8) := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, hi]

@[simp] theorem unpack_pack {n : Nat} (bytes : SLHDSA.Bytes n) :
    unpack (pack bytes) = bytes := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hbit : 8 * i + j < 8 * n := by omega
  simp only [unpack, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [getLsbD_pack bytes _ hbit]
  have hdiv : (8 * i + j) / 8 = i := by omega
  have hmod : (8 * i + j) % 8 = j := by omega
  simp [hdiv, hmod]

@[simp] theorem pack_unpack {n : Nat} (value : LegacyGolf.Bytes n) :
    pack (unpack value) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_pack _ _ hi]
  simp only [unpack, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    BitVec.getLsbD_extractLsb']
  have hmod : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have heq : 8 * (i / 8) + i % 8 = i := by omega
  simp [hmod, heq]

def equiv (n : Nat) : SLHDSA.Bytes n ≃ LegacyGolf.Bytes n where
  toFun := pack
  invFun := unpack
  left_inv := unpack_pack
  right_inv := pack_unpack

theorem pack_injective {n : Nat} : Function.Injective (@pack n) :=
  (equiv n).injective

example : pack (#v[0x12, 0x34, 0x56, 0x78] : SLHDSA.Bytes 4) = 0x78563412 := by decide

end ShrincsGolfCandidate.ShrincsBytes

#print axioms ShrincsGolfCandidate.ShrincsBytes.unpack_pack
#print axioms ShrincsGolfCandidate.ShrincsBytes.pack_unpack
