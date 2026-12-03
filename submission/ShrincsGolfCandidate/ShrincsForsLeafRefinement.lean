import ShrincsGolfCandidate.ShrincsForsAuthRecovery
import ShrincsGolfCandidate.ShrincsForsLeafEncoding
import ShrincsGolfCandidate.ShrincsAuthBoundedContext
import ShrincsGolfCandidate.ShrincsSignatureMemory

/-! Exact public FORS leaf query at every decoded tree index. -/
namespace ShrincsGolfCandidate.ShrincsForsLeafRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsLeafExecution (called)
open ShrincsBoundedAddress (address address19 addressBits19)
open ShrincsForsAuthRoot (inputNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

private theorem word0 (s : MachineState) (i : Fin 8) :
    (called s i).getMem 16776344#64 = replaceWord32 (s.getMem 16776344#64) 0 0 := by
  fin_cases i <;> rfl

private theorem word1 (s : MachineState) (i : Fin 8) :
    (called s i).getMem 16776352#64 = s.getReg .x8 := by
  fin_cases i <;> rfl

private theorem word2 (s : MachineState) (i : Fin 8) :
    (called s i).getMem 16776360#64 =
      replaceWord32 (replaceWord32 (s.getMem 16776360#64) 0 3) 1
        ((s.getReg .x9).setWidth 32) := by
  fin_cases i <;> rfl

private theorem word3 (s : MachineState) (i : Fin 8) :
    (called s i).getMem 16776368#64 =
      replaceWord32 (replaceWord32 (s.getMem 16776368#64) 0 0) 1
        (((called s i).getReg .x19).setWidth 32) := by
  fin_cases i <;> rfl

private theorem packed_address (s : MachineState) (i : Fin 8)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ShrincsForsLeafCall.globalIndex s i = index.setWidth 64) :
    ShrincsForsLeafHelperFrame.packedAddress (called s i) =
      addressBits19 0 tree 3 leaf 0 index := by
  unfold ShrincsForsLeafHelperFrame.packedAddress
  have hindex : (called s i).getReg .x19 = index.setWidth 64 :=
    (ShrincsForsLeafCall.loaded_index s i).trans hi
  rw [word0, word1, word2, word3, hindex, ht, hl]
  unfold ShrincsForsLeafHelperFrame.low32 ShrincsForsLeafHelperFrame.high32
  unfold replaceWord32 addressBits19
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend]

theorem called_secret (s : MachineState) (i : Fin 8) :
    (called s i).getMem ((called s i).getReg .x11+8) ++
      (called s i).getMem ((called s i).getReg .x11) =
        inputNode s (240+272*i.val) 0 := by
  have hp : (called s i).getReg .x11 = BitVec.ofNat 64 (240+272*i.val) :=
    (ShrincsForsLeafCall.arguments s i).2.2.2.1
  rw [hp]
  have ha : BitVec.ofNat 64 (240+272*i.val)+8 =
      BitVec.ofNat 64 (240+272*i.val+8) := by
    change BitVec.ofNat 64 (240+272*i.val)+BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
  rw [ha]
  unfold inputNode
  simp only [Nat.mul_zero, Nat.add_zero]
  apply congrArg₂ BitVec.append
  all_goals
    apply ShrincsForsInputMemory.leaf_call_input
    simp only [BitVec.toNat_ofNat]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    have := i.isLt
    omega

theorem query (s : MachineState) (i : Fin 8)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ShrincsForsLeafCall.globalIndex s i = index.setWidth 64) :
    ShrincsForsLeafHelperFrame.leafQuery (called s i) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (address19 0 tree 3 leaf 0 index))
        [ShrincsBytes.unpack (inputNode s (240+272*i.val) 0)])) := by
  rw [ShrincsForsLeafEncoding.single_leaf_request _
    (ShrincsBoundedAddress.address19_fits _ _ _ _ _ _),
    ShrincsBoundedAddress.compact_address19, ShrincsForsLeafHelperFrame.leafQuery,
    called_secret, packed_address s i tree leaf index ht hl hi]

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem public_leaf (hash : Hash) (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (value : Bytes 16) :
    (ShrincsForsAuthRecovery.publicPrimitives hash).F ShrincsMachine.publicSeed
        (address19 0 tree 3 leaf 0 index) (ShrincsBytes.unpack value) =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (address19 0 tree 3 leaf 0 index))
          [ShrincsBytes.unpack value])))).extractLsb' 0 128) := by
  change (ShrincsWotsSecurity.rawPrimitives hash).F ShrincsMachine.publicSeed
    (address19 0 tree 3 leaf 0 index) (ShrincsBytes.unpack value) = _
  simp only [SLHDSA.Primitives.F, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query,
    id_map_apply, ShrincsRawOracle.output]
  rw [ShrincsAuthClimbReference.address19_key 0 tree 3 leaf 0 index (Or.inr rfl)]

/-- One compiled FORS tree recovers the root of its loaded signature component. -/
theorem tree_root (hash : Hash) (s : MachineState) (i : Fin 8)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ShrincsForsLeafCall.globalIndex s i = index.setWidth 64) :
    ShrincsBytes.unpack (ShrincsForsAuthStep.currentNode (ShrincsForsTreeAdvance.returned hash s i)) =
      PerfectMerkleTree.climb
        (SLHDSA.forsNodeHash (ShrincsForsAuthRecovery.publicPrimitives hash) ShrincsMachine.publicSeed
          (address 0 tree 3 leaf 0 0))
        index.toNat
        ((ShrincsForsAuthRecovery.publicPrimitives hash).F ShrincsMachine.publicSeed
          (address19 0 tree 3 leaf 0 index) (ShrincsSignatureMemory.forsTree s i).sk)
        (ShrincsSignatureMemory.forsTree s i).auth.toList := by
  rw [ShrincsForsAuthRecovery.tree_root hash s i tree leaf index ht hl hi]
  have hf : ShrincsBytes.unpack ((ShrincsForsTreeExecution.leafAnswer hash s i).extractLsb' 0 128) =
      (ShrincsForsAuthRecovery.publicPrimitives hash).F ShrincsMachine.publicSeed
        (address19 0 tree 3 leaf 0 index) (ShrincsSignatureMemory.forsTree s i).sk := by
    have hanswer : ShrincsForsTreeExecution.leafAnswer hash s i =
        hash (ShrincsForsLeafHelperFrame.leafQuery (called s i)) := rfl
    rw [hanswer, query s i tree leaf index ht hl hi]
    exact (public_leaf hash tree leaf index _).symm
  rw [hf]
  simp only [ShrincsSignatureMemory.forsTree, Vector.toList_ofFn]

end ShrincsGolfCandidate.ShrincsForsLeafRefinement
#print axioms ShrincsGolfCandidate.ShrincsForsLeafRefinement.query
#print axioms ShrincsGolfCandidate.ShrincsForsLeafRefinement.tree_root
