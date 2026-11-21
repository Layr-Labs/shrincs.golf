import ShrincsGolfCandidate.ShrincsKeygenTreeIndices
import ShrincsGolfCandidate.ShrincsBoundedAddress
namespace ShrincsGolfCandidate.ShrincsSignTreeIndices
set_option maxHeartbeats 1000000

def baseAddress (layer : BitVec 3) (tree : BitVec 36) : SLHDSA.Adrs := ShrincsBoundedAddress.address layer tree 0 0 0 0

theorem leaf_address (layer : BitVec 3) (tree : BitVec 36) (i : Nat) (hi : i < 512) :
    SLHDSA.wotsLeafAdrs (baseAddress layer tree) i = ShrincsBoundedAddress.address layer tree 0 (BitVec.ofNat 9 i) 0 0 := by
  have hm : i % 512 = i := Nat.mod_eq_of_lt hi
  simp [SLHDSA.wotsLeafAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    baseAddress, ShrincsBoundedAddress.address, SLHDSA.AddrType.toCode, hm]

theorem parent_address (layer : BitVec 3) (tree : BitVec 36) (n i : Nat) (hn : n ≤ 9) (hi : i < 512) :
    SLHDSA.xmssNodeAdrs (baseAddress layer tree) n i =
      ShrincsBoundedAddress.address layer tree 2 0 (BitVec.ofNat 6 n) (BitVec.ofNat 17 i) := by
  have hn' : n % 64 = n := Nat.mod_eq_of_lt (by omega)
  have hi' : i % 131072 = i := Nat.mod_eq_of_lt (by omega)
  simp [SLHDSA.xmssNodeAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setTreeHeight,
    SLHDSA.Adrs.setTreeIndex, baseAddress, ShrincsBoundedAddress.address, SLHDSA.AddrType.toCode, hn', hi']
end ShrincsGolfCandidate.ShrincsSignTreeIndices
#print axioms ShrincsGolfCandidate.ShrincsSignTreeIndices.parent_address
