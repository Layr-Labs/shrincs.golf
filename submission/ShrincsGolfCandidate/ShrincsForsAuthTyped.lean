import ShrincsGolfCandidate.ShrincsForsNodeAddress

/-! The compiled authentication frame encodes the typed two-node FORS hash. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthTyped
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthHashFrame ShrincsForsNodeAddress
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem packed_address (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 17)
    (hz : s.getMem 16776120#64 = 0)
    (ht : s.getMem 16776128#64 = tree.setWidth 64)
    (hy : ((s.getMem 16776136#64).setWidth 32).setWidth 64 = 3)
    (hl : (s.getMem 16776136#64 >>> 32) = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getMem 16776112#64 = index.setWidth 64) :
    packedAddress s = addressBits tree leaf height index := by
  unfold packedAddress word32
  rw [hz, ht, hy, hl, hh, hi]
  unfold addressBits
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem typed_query (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 17) (left right : Bytes 16)
    (hz : s.getMem 16776120#64 = 0)
    (ht : s.getMem 16776128#64 = tree.setWidth 64)
    (hy : ((s.getMem 16776136#64).setWidth 32).setWidth 64 = 3)
    (hl : (s.getMem 16776136#64 >>> 32) = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : s.getMem 16776112#64 = index.setWidth 64)
    (hp : ShrincsForsAuthSelect.pairBytes s = right ++ left) :
    pairQuery s = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
      (ShrincsRawOracle.addressBytes (nodeAddress tree leaf height index))
      [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) := by
  rw [ShrincsForsPairEncoding.pair_request _ (node_fits tree leaf height index), compact_node]
  unfold pairQuery
  rw [hp, packed_address s tree leaf height index hz ht hy hl hh hi]

end ShrincsGolfCandidate.ShrincsForsAuthTyped
#print axioms ShrincsGolfCandidate.ShrincsForsAuthTyped.packed_address
#print axioms ShrincsGolfCandidate.ShrincsForsAuthTyped.typed_query
