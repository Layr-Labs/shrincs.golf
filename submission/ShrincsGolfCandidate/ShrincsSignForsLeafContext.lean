import ShrincsGolfCandidate.ShrincsSignForsLeafPayload
import ShrincsGolfCandidate.ShrincsSignForsFirstValues
/-! The public FORS leaf call hashes the generated secret at its intended address. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeafContext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsLeafQuery (calledView leafQuery)
open ShrincsSignForsLeafWords (offset address_word addressExpr word0 word1 word2 word3)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem shifted_reg (s : MachineState) (o : Word) (r : Reg) :
    (ShrincsRelocatedReads.shifted s o).getReg r = s.getReg r := rfl

theorem shifted_index (depth : Fin 13) (s : MachineState) :
    (ShrincsRelocatedReads.shifted s (offset depth)).getMem 16775912#64 =
      s.getMem (BitVec.ofNat 64 (stack depth-8)) := by
  change s.getMem (16775912#64 + offset depth) = s.getMem (BitVec.ofNat 64 (stack depth-8))
  apply congrArg s.getMem
  fin_cases depth <;> decide

theorem packed_address (depth : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (htree : s.getReg .x18 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getMem (BitVec.ofNat 64 (stack depth-8)) = index.setWidth 64) :
    ShrincsKeygenChainQuery.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits 0 tree 3 leaf 0 index := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  have hidx : (ShrincsRelocatedReads.shifted s (offset depth)).getMem 16775912#64 = index.setWidth 64 :=
    (shifted_index depth s).trans hi
  rw [ShrincsKeygenChainQuery.packedAddress, h0, h1, h2, h3]
  norm_num [ShrincsKeygenChainQuery.low32, ShrincsKeygenChainQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    shifted_reg, htree, hleaf, hidx, ShrincsBoundedAddress.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem query (depth : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17) (value : Bytes 16)
    (htree : s.getReg .x18 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hi : s.getMem (BitVec.ofNat 64 (stack depth-8)) = index.setWidth 64)
    (hv : (calledView depth s).getMem 16770608#64 ++ (calledView depth s).getMem 16770600#64 = value) :
    hashInput ((ShrincsSignForsLeaf.leafFrame depth).toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address 0 tree 3 leaf 0 index))
        [ShrincsBytes.unpack value])) := by
  rw [ShrincsSignForsLeafQuery.frame_query, ShrincsBoundedAddress.leaf_request]
  rw [leafQuery, ShrincsKeygenChainQuery.chainQuery, hv,
    packed_address depth s tree leaf index htree hleaf hi]

theorem after_first_query (hash : Hash) (depth : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    hashInput ((ShrincsSignForsLeaf.leafFrame depth).toState (ShrincsSignForsLeaf.afterFirst hash depth s)) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address 0 tree 3 leaf 0 index))
        [ShrincsBytes.unpack ((ShrincsSignForsLeaf.firstAnswer hash depth s).extractLsb' 0 128)])) :=
  query depth (ShrincsSignForsLeaf.afterFirst hash depth s) tree leaf index _
    ((ShrincsSignForsFirstValues.tree hash depth s).trans htree)
    ((ShrincsSignForsFirstValues.leaf hash depth s).trans hleaf)
    ((ShrincsSignForsFirstValues.counter hash depth s).trans hi)
    (ShrincsSignForsLeafPayload.after_first hash depth s)

end ShrincsGolfCandidate.ShrincsSignForsLeafContext
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeafContext.after_first_query
