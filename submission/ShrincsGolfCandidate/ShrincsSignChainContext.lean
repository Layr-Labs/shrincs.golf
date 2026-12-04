import ShrincsGolfCandidate.ShrincsSignChainQuery
import ShrincsGolfCandidate.ShrincsSignInputFrames
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! Signing chain calls select the intended WOTS step and node at every depth. -/
namespace ShrincsGolfCandidate.ShrincsSignChainContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainHelper (stack)
open ShrincsSignChainCall (callHash)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def offset (depth : Fin 10) : Word := BitVec.ofNat 64 (stack depth) - 16775408

def calledView (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsRvRelocate.view (ShrincsSignChainQuery.relocate depth) ((callHash depth).toState s)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16776016⟩ (callHash 0).st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16776024⟩ (callHash 0).st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16776032⟩ (callHash 0).st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16776040⟩ (callHash 0).st.mem).getD (.c 0, [])).1

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (depth : Fin 10) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth+608+8*i.val)⟩ (callHash depth).st.mem =
      some (ShrincsRelocatedReads.relocate (offset depth) (addressExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 10) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770616+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have ha : ShrincsSignChainQuery.relocate depth (BitVec.ofNat 64 (16770616+8*i.val)) =
      BitVec.ofNat 64 (stack depth+608+8*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  change ((callHash depth).toState s).getMem
    (ShrincsSignChainQuery.relocate depth (BitVec.ofNat 64 (16770616+8*i.val))) = _
  rw [ha]
  exact (Result.toState_getMem_of_read (callHash depth) s (address_read depth i)
    (by simp [Oblig.all])).trans
    (ShrincsRelocatedReads.relocate_eval _ s _ (by fin_cases i <;> rfl))

theorem packed_address (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hstep : s.getReg .x24 = step.setWidth 64) :
    ShrincsKeygenChainQuery.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits layer tree 0 leaf chain step := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenChainQuery.packedAddress, h0, h1, h2, h3]
  change s.regs .x18 = layer.setWidth 64 at hlayer
  change s.regs .x9 = tree.setWidth 64 at htree
  change s.regs .x8 = leaf.setWidth 64 at hleaf
  change s.regs .x19 = chain.setWidth 64 at hchain
  change s.regs .x24 = step.setWidth 64 at hstep
  norm_num [ShrincsKeygenChainQuery.low32, ShrincsKeygenChainQuery.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    ShrincsRelocatedReads.shifted, MachineState.getReg,
    hlayer, htree, hleaf, hchain, hstep, ShrincsBoundedAddress.addressBits]
  try simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

def value (depth : Fin 10) (s : MachineState) : Bytes 16 :=
  s.getMem (BitVec.ofNat 64 (stack depth+600)) ++ s.getMem (BitVec.ofNat 64 (stack depth+592))

theorem input_word (depth : Fin 10) (s : MachineState) (i : Fin 2) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770600+8*i.val)) =
      s.getMem (BitVec.ofNat 64 (stack depth+592+8*i.val)) := by
  have ha : ShrincsSignChainQuery.relocate depth (BitVec.ofNat 64 (16770600+8*i.val)) =
      BitVec.ofNat 64 (stack depth+592+8*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  change ((callHash depth).toState s).getMem
    (ShrincsSignChainQuery.relocate depth (BitVec.ofNat 64 (16770600+8*i.val))) = _
  rw [ha]
  have hr : readMem {} ⟨none, BitVec.ofNat 64 (stack depth+592+8*i.val)⟩ (callHash depth).st.mem =
      some (.ld (.c (BitVec.ofNat 64 (stack depth+592+8*i.val))), []) := by
    fin_cases depth <;> fin_cases i <;> rfl
  exact Result.toState_getMem_of_read (callHash depth) s hr (by simp [Oblig.all])

theorem query (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (chain : BitVec 6) (step : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hleaf : s.getReg .x8 = leaf.setWidth 64) (hchain : s.getReg .x19 = chain.setWidth 64)
    (hstep : s.getReg .x24 = step.setWidth 64) :
    hashInput ((ShrincsSignChainHelper.frame depth).toState ((callHash depth).toState s)) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 0 leaf chain step))
        [ShrincsBytes.unpack (value depth s)])) := by
  rw [ShrincsSignChainQuery.frame_query, ShrincsBoundedAddress.leaf_request]
  change ShrincsKeygenChainQuery.chainQuery (calledView depth s) = _
  rw [ShrincsKeygenChainQuery.chainQuery,
    packed_address depth s layer tree leaf chain step hlayer htree hleaf hchain hstep]
  have h0 := input_word depth s ⟨0, by decide⟩
  have h1 := input_word depth s ⟨1, by decide⟩
  change (calledView depth s).getMem 16770600#64 = s.getMem (BitVec.ofNat 64 (stack depth+592)) at h0
  have ha : stack depth+592+8 = stack depth+600 := by omega
  simp only [Nat.mul_one, ha] at h1
  change (calledView depth s).getMem 16770608#64 = s.getMem (BitVec.ofNat 64 (stack depth+600)) at h1
  rw [h0, h1]
  rfl

end ShrincsGolfCandidate.ShrincsSignChainContext
#print axioms ShrincsGolfCandidate.ShrincsSignChainContext.query
