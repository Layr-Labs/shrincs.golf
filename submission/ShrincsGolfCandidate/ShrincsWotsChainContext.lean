import ShrincsGolfCandidate.ShrincsBoundedAddress
import ShrincsGolfCandidate.ShrincsWotsChainStep

/-! Typed WOTS addresses and node inputs at the verifier's chain calls. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

shrincs_expr address0 :=
  ((readMem {} ⟨none, 16777064⟩ ShrincsWotsChainCall.callHash.res.st.mem).getD (.c 0, [])).1

private theorem address_word0 (s : MachineState) :
    (ShrincsWotsChainCall.callHash.res.toState s).getMem 16777064#64 = address0.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsChainCall.callHash.res s
    (show readMem {} ⟨none, 16777064⟩ ShrincsWotsChainCall.callHash.res.st.mem =
      some (address0.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address0)
    (by simp [Oblig.all])

shrincs_expr address1 :=
  ((readMem {} ⟨none, 16777072⟩ ShrincsWotsChainCall.callHash.res.st.mem).getD (.c 0, [])).1

private theorem address_word1 (s : MachineState) :
    (ShrincsWotsChainCall.callHash.res.toState s).getMem 16777072#64 = address1.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsChainCall.callHash.res s
    (show readMem {} ⟨none, 16777072⟩ ShrincsWotsChainCall.callHash.res.st.mem =
      some (address1.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address1)
    (by simp [Oblig.all])

shrincs_expr address2 :=
  ((readMem {} ⟨none, 16777080⟩ ShrincsWotsChainCall.callHash.res.st.mem).getD (.c 0, [])).1

private theorem address_word2 (s : MachineState) :
    (ShrincsWotsChainCall.callHash.res.toState s).getMem 16777080#64 = address2.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsChainCall.callHash.res s
    (show readMem {} ⟨none, 16777080⟩ ShrincsWotsChainCall.callHash.res.st.mem =
      some (address2.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address2)
    (by simp [Oblig.all])

shrincs_expr address3 :=
  ((readMem {} ⟨none, 16777088⟩ ShrincsWotsChainCall.callHash.res.st.mem).getD (.c 0, [])).1

private theorem address_word3 (s : MachineState) :
    (ShrincsWotsChainCall.callHash.res.toState s).getMem 16777088#64 = address3.res.eval s :=
  Result.toState_getMem_of_read ShrincsWotsChainCall.callHash.res s
    (show readMem {} ⟨none, 16777088⟩ ShrincsWotsChainCall.callHash.res.st.mem =
      some (address3.res, []) from congrArg (fun e => some (e, ([] : List Oblig))) address3)
    (by simp [Oblig.all])

theorem packed_address (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 7)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x8 = tree.setWidth 64)
    (hleaf : s.getReg .x9 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hstep : s.getReg .x20 = step.setWidth 64) :
    ShrincsWotsChainFrame.packedAddress (ShrincsWotsChainCall.callHash.res.toState s) =
      ShrincsBoundedAddress.addressBits layer tree 0 leaf chain (step.setWidth 17) := by
  rw [ShrincsWotsChainFrame.packedAddress, address_word0, address_word1, address_word2, address_word3]
  norm_num [ShrincsWotsChainFrame.low32, ShrincsWotsChainFrame.high32,
    address0.res, address1.res, address2.res, address3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    hlayer, htree, hleaf, hchain, hstep, ShrincsBoundedAddress.addressBits]
  all_goals try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

def value (s : MachineState) : Bytes 16 := s.getMem 16777104#64 ++ s.getMem 16777096#64

theorem call_input (s : MachineState) (i : Fin 2) :
    (ShrincsWotsChainCall.callHash.res.toState s).getMem (BitVec.ofNat 64 (16777096+8*i.val)) =
      s.getMem (BitVec.ofNat 64 (16777096+8*i.val)) := by
  have hr : readMem {} ⟨none, BitVec.ofNat 64 (16777096+8*i.val)⟩
      ShrincsWotsChainCall.callHash.res.st.mem =
      some (.ld (.c (BitVec.ofNat 64 (16777096+8*i.val))), []) := by fin_cases i <;> rfl
  exact Result.toState_getMem_of_read _ s hr (by simp [Oblig.all])

theorem chain_query (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 7)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x8 = tree.setWidth 64)
    (hleaf : s.getReg .x9 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hstep : s.getReg .x20 = step.setWidth 64) :
    ShrincsWotsChainFrame.chainQuery (ShrincsWotsChainCall.callHash.res.toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 0 leaf chain (step.setWidth 17)))
        [ShrincsBytes.unpack (value s)])) := by
  rw [ShrincsBoundedAddress.leaf_request, ShrincsWotsChainFrame.chainQuery,
    packed_address s layer tree leaf chain step hlayer htree hleaf hchain hstep]
  have h0 := call_input s (⟨0, by decide⟩ : Fin 2)
  have h1 := call_input s (⟨1, by decide⟩ : Fin 2)
  norm_num only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd] at h0 h1
  rw [h0, h1]
  rfl

theorem next_value (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    value (ShrincsWotsChainStep.next s i a) = a.extractLsb' 0 128 := by
  have h := ShrincsWotsChainAdvance.stored_node (ShrincsWotsChainStep.afterHash s i a) i
  exact (congrArg₂ BitVec.append h.2 h.1).trans
    (ShrincsWotsChainReturn.returned_node (ShrincsWotsChainStep.called s i) a)

end ShrincsGolfCandidate.ShrincsWotsChainContext
#print axioms ShrincsGolfCandidate.ShrincsWotsChainContext.chain_query
#print axioms ShrincsGolfCandidate.ShrincsWotsChainContext.next_value
