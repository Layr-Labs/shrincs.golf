import ShrincsGolfCandidate.ShrincsKeygenEncoding
import ShrincsGolfCandidate.SlhDsa.Xmss
/-! Bounded child indices and reference addresses for the key-generation tree. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTreeIndices
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxHeartbeats 1000000

theorem index_bound (n i : Nat) (hn : n ≤ 9) (hi : i < 2^(9-n)) : i < 512 := by
  interval_cases n <;> norm_num at hi <;> omega

theorem children_bound (n i : Nat) (hn : n < 9) (hi : i < 2^(9-(n+1))) :
    2*i < 2^(9-n) ∧ 2*i+1 < 2^(9-n) := by
  interval_cases n <;> norm_num at hi ⊢ <;> omega

theorem widen_leaf (i : Nat) (hi : i < 512) :
    (BitVec.ofNat 9 i).setWidth 64 = BitVec.ofNat 64 i :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) hi

theorem widen_index (i : Nat) (hi : i < 512) :
    (BitVec.ofNat 17 i).setWidth 64 = BitVec.ofNat 64 i :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem widen_height (n : Nat) (hn : n ≤ 9) :
    (BitVec.ofNat 6 n).setWidth 64 = BitVec.ofNat 64 n :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem double_word (i : Nat) (hi : i < 512) :
    ((BitVec.ofNat 64 i).setWidth 32 <<< 1).signExtend 64 = BitVec.ofNat 64 (2*i) := by
  rw [BitVec.setWidth_ofNat_of_le (by decide)]
  have hs : (BitVec.ofNat 32 i <<< 1) = BitVec.ofNat 32 (2*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [hs]
  have hm : (BitVec.ofNat 32 (2*i)).msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem right_word (i : Nat) (hi : i < 512) :
    ((BitVec.ofNat 64 i).setWidth 32 <<< 1).signExtend 64 + 1 = BitVec.ofNat 64 (2*i+1) := by
  rw [double_word i hi]
  change BitVec.ofNat 64 (2*i) + BitVec.ofNat 64 1 = _
  rw [← BitVec.ofNat_add]

def baseAddress : SLHDSA.Adrs := ShrincsKeygenEncoding.address 0 0 0 0

theorem leaf_address (i : Nat) (hi : i < 512) :
    SLHDSA.wotsLeafAdrs baseAddress i = ShrincsKeygenEncoding.address 0 (BitVec.ofNat 9 i) 0 0 := by
  have hm : i % 512 = i := Nat.mod_eq_of_lt hi
  simp [SLHDSA.wotsLeafAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    baseAddress, ShrincsKeygenEncoding.address, SLHDSA.AddrType.toCode, hm]

theorem parent_address (n i : Nat) (hn : n ≤ 9) (hi : i < 512) :
    SLHDSA.xmssNodeAdrs baseAddress n i =
      ShrincsKeygenEncoding.address 2 0 (BitVec.ofNat 6 n) (BitVec.ofNat 17 i) := by
  have hn' : n % 64 = n := Nat.mod_eq_of_lt (by omega)
  have hi' : i % 131072 = i := Nat.mod_eq_of_lt (by omega)
  simp [SLHDSA.xmssNodeAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setTreeHeight,
    SLHDSA.Adrs.setTreeIndex, baseAddress, ShrincsKeygenEncoding.address, SLHDSA.AddrType.toCode, hn', hi']
end ShrincsGolfCandidate.ShrincsKeygenTreeIndices
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeIndices.double_word
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeIndices.parent_address
