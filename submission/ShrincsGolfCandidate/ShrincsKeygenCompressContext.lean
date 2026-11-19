import ShrincsGolfCandidate.ShrincsKeygenCompressFrame
import ShrincsGolfCandidate.ShrincsKeygenCompressEncoding
import ShrincsGolfCandidate.ShrincsKeygenMemoryRegions

/-! The compression caller supplies the WOTS public-key address and endpoint bytes. -/
namespace ShrincsGolfCandidate.ShrincsKeygenCompressContext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

shrincs_expr address0 :=
  ((readMem {} ⟨none, 16770616⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem).getD (.c 0, [])).1

private theorem address_word0 (s : MachineState) :
    (ShrincsKeygenLeafExecution.callCompress.res.toState s).getMem 16770616#64 = address0.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenLeafExecution.callCompress.res s
    (show readMem {} ⟨none, 16770616⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem =
      some (address0.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address0)
    (by simp [Oblig.all])

shrincs_expr address1 :=
  ((readMem {} ⟨none, 16770624⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem).getD (.c 0, [])).1

private theorem address_word1 (s : MachineState) :
    (ShrincsKeygenLeafExecution.callCompress.res.toState s).getMem 16770624#64 = address1.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenLeafExecution.callCompress.res s
    (show readMem {} ⟨none, 16770624⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem =
      some (address1.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address1)
    (by simp [Oblig.all])

shrincs_expr address2 :=
  ((readMem {} ⟨none, 16770632⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem).getD (.c 0, [])).1

private theorem address_word2 (s : MachineState) :
    (ShrincsKeygenLeafExecution.callCompress.res.toState s).getMem 16770632#64 = address2.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenLeafExecution.callCompress.res s
    (show readMem {} ⟨none, 16770632⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem =
      some (address2.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address2)
    (by simp [Oblig.all])

shrincs_expr address3 :=
  ((readMem {} ⟨none, 16770640⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem).getD (.c 0, [])).1

private theorem address_word3 (s : MachineState) :
    (ShrincsKeygenLeafExecution.callCompress.res.toState s).getMem 16770640#64 = address3.res.eval s :=
  Result.toState_getMem_of_read ShrincsKeygenLeafExecution.callCompress.res s
    (show readMem {} ⟨none, 16770640⟩ ShrincsKeygenLeafExecution.callCompress.res.st.mem =
      some (address3.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address3)
    (by simp [Oblig.all])

theorem compression_address (s : MachineState) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64) :
    ShrincsKeygenCompressFrame.packedAddress (ShrincsKeygenLeafExecution.callCompress.res.toState s) =
      ShrincsKeygenEncoding.addressBits 1 leaf 0 0 := by
  rw [ShrincsKeygenCompressFrame.packedAddress, address_word0, address_word1,
    address_word2, address_word3]
  norm_num [ShrincsKeygenCompressFrame.low32, ShrincsKeygenCompressFrame.high32,
    address0.res, address1.res, address2.res, address3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    hlayer, hleaf, ShrincsKeygenEncoding.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem compression_payload (s : MachineState) :
    ShrincsKeygenCompressFrame.payload (ShrincsKeygenLeafExecution.callCompress.res.toState s) =
      ShrincsKeygenCompressFrame.payload s := by
  unfold ShrincsKeygenCompressFrame.payload
  simp (disch := decide) only [ShrincsKeygenMemoryRegions.compress_call]

theorem compression_request (s : MachineState) (leaf : BitVec 9)
    (hlayer : s.getReg .x18 = 4) (hleaf : s.getReg .x8 = leaf.setWidth 64)
    (nodes : List ShrincsSha2.Node)
    (hnodes : nodes.flatMap Vector.toList =
      (ShrincsBytes.unpack (ShrincsKeygenCompressFrame.payload s)).toList) :
    ShrincsKeygenCompressFrame.compressQuery (ShrincsKeygenLeafExecution.callCompress.res.toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 1 leaf 0 0)) nodes)) := by
  rw [ShrincsKeygenCompressEncoding.compression_request _
    (ShrincsKeygenEncoding.address_fits 1 leaf 0 0) _ _ hnodes,
    ShrincsKeygenCompressFrame.compressQuery, compression_payload,
    compression_address s leaf hlayer hleaf, ShrincsKeygenEncoding.compact_address]

end ShrincsGolfCandidate.ShrincsKeygenCompressContext
#print axioms ShrincsGolfCandidate.ShrincsKeygenCompressContext.compression_request
