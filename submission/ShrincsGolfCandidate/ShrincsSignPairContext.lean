import ShrincsGolfCandidate.ShrincsSignPairQuery
import ShrincsGolfCandidate.ShrincsLegacyKeygenPairContext
import ShrincsGolfCandidate.ShrincsSignInputFrames
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! Signing compression calls select the intended WOTS public-key address. -/
namespace ShrincsGolfCandidate.ShrincsSignPairContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignPairHelper (stack)
open ShrincsSignPairCall (result)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def offset (depth : Fin 10) : Word := BitVec.ofNat 64 (stack depth) - 16775408

def calledView (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsRvRelocate.view (ShrincsSignPairQuery.relocate depth) ((result depth).toState s)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16776016⟩ (result 0).st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16776024⟩ (result 0).st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16776032⟩ (result 0).st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16776040⟩ (result 0).st.mem).getD (.c 0, [])).1

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (depth : Fin 10) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack depth+608+8*i.val)⟩ (result depth).st.mem =
      some (ShrincsRelocatedReads.relocate (offset depth) (addressExpr i), []) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 10) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16771336+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have ha : ShrincsSignPairQuery.relocate depth (BitVec.ofNat 64 (16771336+8*i.val)) =
      BitVec.ofNat 64 (stack depth+608+8*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  change ((result depth).toState s).getMem
    (ShrincsSignPairQuery.relocate depth (BitVec.ofNat 64 (16771336+8*i.val))) = _
  rw [ha]
  exact (Result.toState_getMem_of_read (result depth) s (address_read depth i)
    (by simp [Oblig.all])).trans
    (ShrincsRelocatedReads.relocate_eval _ s _ (by fin_cases i <;> rfl))


theorem packed_address (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsKeygenPairFrame.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits layer tree 2 0 field index := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenPairFrame.packedAddress, h0, h1, h2, h3]
  change s.regs .x18 = layer.setWidth 64 at hlayer
  change s.regs .x9 = tree.setWidth 64 at htree
  change s.regs .x23 = field.setWidth 64 at hf
  change s.regs .x8 = index.setWidth 64 at hi
  norm_num [ShrincsKeygenPairFrame.low32, ShrincsKeygenPairFrame.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    ShrincsRelocatedReads.shifted, MachineState.getReg,
    hlayer, htree, hf, hi, ShrincsBoundedAddress.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem payload_word (depth : Fin 10) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770760+8*i.val)) =
      s.getReg (ShrincsSignPairCall.payloadReg i) := by
  have ha : ShrincsSignPairQuery.relocate depth (BitVec.ofNat 64 (16770760+8*i.val)) =
      BitVec.ofNat 64 (stack depth+32+8*i.val) := by fin_cases depth <;> fin_cases i <;> rfl
  change ((result depth).toState s).getMem
    (ShrincsSignPairQuery.relocate depth (BitVec.ofNat 64 (16770760+8*i.val))) = _
  rw [ha]
  exact ShrincsSignPairCall.stored_payload s depth i

theorem payload_value (depth : Fin 10) (s : MachineState) :
    ShrincsKeygenPairFrame.payload (calledView depth s) =
      (s.getReg .x11 ++ s.getReg .x10) ++ (s.getReg .x19 ++ s.getReg .x22) := by
  have h0 := payload_word depth s ⟨0, by decide⟩
  have h1 := payload_word depth s ⟨1, by decide⟩
  have h2 := payload_word depth s ⟨2, by decide⟩
  have h3 := payload_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, ShrincsSignPairCall.payloadReg] at h0 h1 h2 h3
  rw [ShrincsKeygenPairFrame.payload, h0, h1, h2, h3]
  simpa only [BitVec.cast_eq] using BitVec.append_assoc
    (x₁ := s.getReg .x11 ++ s.getReg .x10) (x₂ := s.getReg .x19) (x₃ := s.getReg .x22)

theorem query (depth : Fin 10) (s : MachineState)
    (layer : BitVec 3) (tree : BitVec 36) (field : BitVec 6) (index : BitVec 17)
    (hlayer : s.getReg .x18 = layer.setWidth 64) (htree : s.getReg .x9 = tree.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    hashInput ((ShrincsSignPairHelper.frame depth).toState ((result depth).toState s)) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 2 0 field index))
        [ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22),
          ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)])) := by
  rw [ShrincsSignPairQuery.frame_query, ShrincsBoundedAddress.pair_request]
  change ShrincsKeygenPairFrame.baseQuery (calledView depth s) = _
  rw [ShrincsKeygenPairFrame.baseQuery, payload_value,
    packed_address depth s layer tree field index hlayer htree hf hi]

end ShrincsGolfCandidate.ShrincsSignPairContext
#print axioms ShrincsGolfCandidate.ShrincsSignPairContext.query
