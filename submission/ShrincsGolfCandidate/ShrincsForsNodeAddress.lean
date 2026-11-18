import ShrincsGolfCandidate.ShrincsForsPairEncoding

/-! Typed FORS node addresses and their compiled compact representation. -/
namespace ShrincsGolfCandidate.ShrincsForsNodeAddress
open ShrincsGolfCandidate ShrincsRawOracle ShrincsInputEncoding
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def nodeAddress (tree : BitVec 36) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17) : SLHDSA.Adrs :=
  ⟨0, tree.toNat, 3, leaf.toNat, height.toNat, index.toNat⟩

theorem node_fits (tree : BitVec 36) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17) :
    CompactFits (nodeAddress tree leaf height index) := by
  have ht := tree.isLt
  have hl := leaf.isLt
  have hi := index.isLt
  have hh := height.isLt
  simp only [CompactFits, nodeAddress]
  omega

def addressBits (tree : BitVec 36) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17) : ShrincsGolf.Bytes 10 :=
  (index ++ (height ++ (leaf ++ (3#3 ++ (tree ++ 0#3))))).setWidth 80

theorem compact_node (tree : BitVec 36) (leaf : BitVec 9) (height : BitVec 6) (index : BitVec 17) :
    compactAddress (addressBytes (nodeAddress tree leaf height index)) = addressBits tree leaf height index := by
  obtain ⟨hl, ht, hy, h1, h2, h3⟩ := node_fits tree leaf height index
  have hd : SLHDSA.Adrs.fromCompressedSha2 (addressBytes (nodeAddress tree leaf height index)).toList =
      nodeAddress tree leaf height index := by
    simpa [addressBytes] using SLHDSA.Adrs.fromCompressedSha2_compressSha2
      (nodeAddress tree leaf height index)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
      (by simp [SLHDSA.Adrs.Fits]; omega) (by simp [SLHDSA.Adrs.Fits]; omega)
  rw [compactAddress, hd]
  simp only [nodeAddress, addressBits, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end ShrincsGolfCandidate.ShrincsForsNodeAddress

#print axioms ShrincsGolfCandidate.ShrincsForsNodeAddress.compact_node
