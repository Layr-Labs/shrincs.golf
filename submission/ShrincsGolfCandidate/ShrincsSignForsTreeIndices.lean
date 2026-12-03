import ShrincsGolfCandidate.ShrincsBoundedAddress
import ShrincsGolfCandidate.SlhDsa.Fors
/-! Bounded child indices and reference addresses for the signing FORS trees. -/
namespace ShrincsGolfCandidate.ShrincsSignForsTreeIndices
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxHeartbeats 1000000

theorem index_bound (n i : Nat) (hn : n ≤ 15) (hi : i < 2^(19-n)) : i < 524288 := by
  interval_cases n <;> norm_num at hi <;> omega

theorem children_bound (n i : Nat) (hn : n < 15) (hi : i < 2^(19-(n+1))) :
    2*i < 2^(19-n) ∧ 2*i+1 < 2^(19-n) := by
  interval_cases n <;> norm_num at hi ⊢ <;> omega

theorem widen_index (i : Nat) (hi : i < 524288) :
    (BitVec.ofNat 19 i).setWidth 64 = BitVec.ofNat 64 i :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem widen_height (n : Nat) (hn : n ≤ 15) :
    (BitVec.ofNat 6 n).setWidth 64 = BitVec.ofNat 64 n :=
  BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem double_word (i : Nat) (hi : i < 524288) :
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

theorem right_word (i : Nat) (hi : i < 524288) :
    ((BitVec.ofNat 64 i).setWidth 32 <<< 1).signExtend 64 + 1 = BitVec.ofNat 64 (2*i+1) := by
  rw [double_word i hi]
  change BitVec.ofNat 64 (2*i) + BitVec.ofNat 64 1 = _
  rw [← BitVec.ofNat_add]

def baseAddress (tree : BitVec 36) (leaf : BitVec 9) : SLHDSA.Adrs :=
  ShrincsBoundedAddress.address 0 tree 3 leaf 0 0

theorem parent_address (tree : BitVec 36) (leaf : BitVec 9) (n i : Nat) (hn : n ≤ 15) (hi : i < 524288) :
    SLHDSA.forsNodeAdrs (baseAddress tree leaf) n i =
      ShrincsBoundedAddress.address19 0 tree 3 leaf (BitVec.ofNat 6 n) (BitVec.ofNat 19 i) := by
  have hn' : n % 64 = n := Nat.mod_eq_of_lt (by omega)
  have hi' : i % 524288 = i := Nat.mod_eq_of_lt (by omega)
  simp [SLHDSA.forsNodeAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setTreeHeight,
    SLHDSA.Adrs.setTreeIndex, baseAddress, ShrincsBoundedAddress.address, ShrincsBoundedAddress.address19, SLHDSA.AddrType.toCode, hn', hi']
end ShrincsGolfCandidate.ShrincsSignForsTreeIndices
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeIndices.double_word
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeIndices.parent_address
