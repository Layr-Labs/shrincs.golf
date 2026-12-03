import ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafQuery
import ShrincsGolfCandidate.ShrincsSignForsRecoveryArguments
import ShrincsGolfCandidate.ShrincsForsLeafRefinement
/-! The signer hashes the stored secret at its decoded FORS address. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafValue
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRecoveryLeafQuery (callHash calledView leafQuery)
open ShrincsSignForsRecoveryArguments (indexWord)
open ShrincsForsAuthRoot (inputNode)
open ShrincsBoundedAddress (address19 addressBits19)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem fields (s : MachineState) (j : Fin 8) :
    (calledView j s).getMem 16770616#64 = replaceWord32 (s.getMem 16776344#64) 0 0 ∧
    (calledView j s).getMem 16770624#64 = s.getReg .x8 ∧
    (calledView j s).getMem 16770632#64 = replaceWord32 (replaceWord32 (s.getMem 16776360#64) 0 3) 1
      ((s.getReg .x9).setWidth 32) ∧
    (calledView j s).getMem 16770640#64 = replaceWord32 (replaceWord32 (s.getMem 16776368#64) 0 0) 1
      ((indexWord s j).setWidth 32) ∧
    ((calledView j s).getMem 16770608#64 ++ (calledView j s).getMem 16770600#64) = inputNode s (240+272*j.val) 0 := by
  have idx (i : Fin 8) : ((callHash i).st.regs.get .x19).eval s = indexWord s i := by
    have he : (callHash i).st.regs.get .x19 = (ShrincsSignForsRecoveryLeaf.frame i).st.regs.get .x19 := by
      fin_cases i <;> rfl
    rw [he]
    exact ShrincsSignForsRecoveryArguments.returned_index i s 0
  have addr (i : Fin 8) : (calledView i s).getMem 16770640#64 =
      replaceWord32 (replaceWord32 (s.getMem 16776368#64) 0 0) 1
        (((callHash i).st.regs.get .x19).eval s |>.setWidth 32) := by fin_cases i <;> rfl
  have h3 := addr j
  rw [idx] at h3
  fin_cases j <;> exact ⟨rfl,rfl,rfl,h3,rfl⟩

theorem packed (s : MachineState) (j : Fin 8) (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : indexWord s j = index.setWidth 64) : ShrincsKeygenChainQuery.packedAddress (calledView j s) =
      addressBits19 0 tree 3 leaf 0 index := by
  have h := fields s j
  unfold ShrincsKeygenChainQuery.packedAddress
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,ht,hl,hi]
  unfold ShrincsKeygenChainQuery.low32 ShrincsKeygenChainQuery.high32 replaceWord32 addressBits19
  apply BitVec.eq_of_getLsbD_eq
  intro i h'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp [BitVec.getElem_signExtend]

theorem query (s : MachineState) (j : Fin 8) (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : indexWord s j = index.setWidth 64) : hashInput ((ShrincsSignForsRecoveryLeaf.frame j).toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (address19 0 tree 3 leaf 0 index))
        [(ShrincsSignatureMemory.forsTree s j).sk])) := by
  change hashInput _ = ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (address19 0 tree 3 leaf 0 index))
    [ShrincsBytes.unpack (inputNode s (240+272*j.val) 0)]))
  rw [ShrincsSignForsRecoveryLeafQuery.frame_query, ShrincsBoundedAddress.leaf_request19,
    leafQuery, ShrincsKeygenChainQuery.chainQuery, (fields s j).2.2.2.2, packed s j tree leaf index ht hl hi]

theorem value (hash : Hash) (s : MachineState) (j : Fin 8) (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : indexWord s j = index.setWidth 64) :
    ShrincsBytes.unpack (ShrincsForsAuthStep.currentNode (ShrincsSignForsRecoveryIteration.start hash s j)) =
      (ShrincsForsAuthRecovery.publicPrimitives hash).F ShrincsMachine.publicSeed (address19 0 tree 3 leaf 0 index)
        (ShrincsSignatureMemory.forsTree s j).sk := by
  rw [ShrincsSignForsRecoveryIteration.start,ShrincsSignForsRecoveryArguments.node,
    ShrincsSignForsRecoveryIteration.answer, query s j tree leaf index ht hl hi]
  exact (ShrincsForsLeafRefinement.public_leaf hash tree leaf index (inputNode s (240+272*j.val) 0)).symm

end ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafValue
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafValue.value
