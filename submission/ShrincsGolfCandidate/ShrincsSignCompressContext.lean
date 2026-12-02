import ShrincsGolfCandidate.ShrincsSignCompressPayload
import ShrincsGolfCandidate.ShrincsKeygenCompressEncoding
import ShrincsGolfCandidate.ShrincsSignInputFrames
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! Signing compression calls select the intended WOTS public-key address. -/
namespace ShrincsGolfCandidate.ShrincsSignCompressContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignCompressHelper (stack)
open ShrincsSignLeafExecution (callCompress)
open ShrincsSignCompressPayload (payload)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def offset (depth : Fin 10) : Word := BitVec.ofNat 64 (stack depth) - 16775408

def calledView (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsRvRelocate.view (ShrincsSignCompressQuery.relocate depth) ((callCompress depth).toState s)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16776016⟩ (callCompress 0).st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16776024⟩ (callCompress 0).st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16776032⟩ (callCompress 0).st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16776040⟩ (callCompress 0).st.mem).getD (.c 0, [])).1

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (depth : Fin 10) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth+608+8*i.val)⟩ (callCompress depth).st.mem =
      some (ShrincsRelocatedReads.relocate (offset depth) (addressExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 10) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770616+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have ha : ShrincsSignCompressQuery.relocate depth (BitVec.ofNat 64 (16770616+8*i.val)) =
      BitVec.ofNat 64 (stack depth+608+8*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  change ((callCompress depth).toState s).getMem
    (ShrincsSignCompressQuery.relocate depth (BitVec.ofNat 64 (16770616+8*i.val))) = _
  rw [ha]
  exact (Result.toState_getMem_of_read (callCompress depth) s (address_read depth i)
    (by simp [Oblig.all])).trans
    (ShrincsRelocatedReads.relocate_eval _ s _ (by fin_cases i <;> rfl))

theorem packed_address (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) :
    ShrincsKeygenCompressFrame.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits layer tree 1 leaf 0 0 := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenCompressFrame.packedAddress, h0, h1, h2, h3]
  change s.regs .x18 = layer.setWidth 64 at hlayer
  change s.regs .x9 = tree.setWidth 64 at htree
  change s.regs .x8 = leaf.setWidth 64 at hleaf
  norm_num [ShrincsKeygenCompressFrame.low32, ShrincsKeygenCompressFrame.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    ShrincsRelocatedReads.shifted, MachineState.getReg,
    hlayer, htree, hleaf, ShrincsBoundedAddress.addressBits]
  try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem query (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList = (ShrincsBytes.unpack (payload depth s)).toList) :
    hashInput ((ShrincsSignCompressHelper.frame depth).toState ((callCompress depth).toState s)) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 1 leaf 0 0)) nodes)) := by
  rw [ShrincsSignCompressQuery.frame_query, ShrincsKeygenCompressEncoding.compression_request _
    (ShrincsBoundedAddress.address_fits _ _ _ _ _ _) _ _ hnodes, ShrincsBoundedAddress.compact_address]
  change ShrincsKeygenCompressFrame.compressQuery (calledView depth s) = _
  rw [ShrincsKeygenCompressFrame.compressQuery, packed_address depth s layer tree leaf hlayer htree hleaf]
  change ShrincsOracleWire.encode (n := 586) 0
    (payload depth ((callCompress depth).toState s) ++
      ShrincsBoundedAddress.addressBits layer tree 1 leaf 0 0 ++ 0x2f2e2d2c2b2a29282726252423222120#128) = _
  rw [ShrincsSignCompressPayload.call_payload]

end ShrincsGolfCandidate.ShrincsSignCompressContext
#print axioms ShrincsGolfCandidate.ShrincsSignCompressContext.query
