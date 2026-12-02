import ShrincsGolfCandidate.ShrincsSignForsPairQuery
import ShrincsGolfCandidate.ShrincsLegacyKeygenPairContext
import ShrincsGolfCandidate.ShrincsLegacyKeygenPairCall
import ShrincsGolfCandidate.ShrincsBoundedAddress

/-! The compiled FORS parent selects the intended address and both child nodes. -/
namespace ShrincsGolfCandidate.ShrincsSignForsPairContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack)
open ShrincsSignForsPairCall (callHash)
open ShrincsSignForsPairQuery (calledView inputMem)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def offset (depth : Fin 13) : Word := BitVec.ofNat 64 (stack depth) - 16775920

shrincs_expr word0 := inputMem 0 16771336#64
shrincs_expr word1 := inputMem 0 16771344#64
shrincs_expr word2 := inputMem 0 16771352#64
shrincs_expr word3 := inputMem 0 16771360#64

def addressExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | _ => word3.res

theorem address_read (depth : Fin 13) (i : Fin 4) :
    inputMem depth (BitVec.ofNat 64 (16771336+8*i.val)) =
      ShrincsRelocatedReads.relocate (offset depth) (addressExpr i) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem address_word (depth : Fin 13) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16771336+8*i.val)) =
      (addressExpr i).eval (ShrincsRelocatedReads.shifted s (offset depth)) := by
  have hv := ShrincsRvRebind.view_mem (callHash depth).st.regs.get
    (inputMem depth) s (BitVec.ofNat 64 (16771336+8*i.val))
  have h := congrArg (fun e : E => e.eval s) (address_read depth i)
  exact hv.trans (h.trans (ShrincsRelocatedReads.relocate_eval
    (addressExpr i) s (offset depth) (by fin_cases i <;> rfl)))


theorem packed_address (depth : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (field : BitVec 6) (index : BitVec 17)
    (htree : s.getReg .x18 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    ShrincsKeygenPairFrame.packedAddress (calledView depth s) =
      ShrincsBoundedAddress.addressBits 0 tree 3 leaf field index := by
  have h0 := address_word depth s ⟨0, by decide⟩
  have h1 := address_word depth s ⟨1, by decide⟩
  have h2 := address_word depth s ⟨2, by decide⟩
  have h3 := address_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, addressExpr] at h0 h1 h2 h3
  rw [ShrincsKeygenPairFrame.packedAddress, h0, h1, h2, h3]
  change s.regs .x18 = tree.setWidth 64 at htree
  change s.regs .x9 = leaf.setWidth 64 at hleaf
  change s.regs .x23 = field.setWidth 64 at hf
  change s.regs .x8 = index.setWidth 64 at hi
  norm_num [ShrincsKeygenPairFrame.low32, ShrincsKeygenPairFrame.high32,
    word0.res, word1.res, word2.res, word3.res, E.eval, BinOp.eval, UnOp.eval,
    wordResult, StoreKind.merge, LoadKind.fromWord, alignToDword, byteOffset,
    ShrincsRelocatedReads.shifted, MachineState.getReg,
    htree, hleaf, hf, hi, ShrincsBoundedAddress.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

def payloadReg (i : Fin 4) : Reg :=
  match i.val with
  | 0 => .x22
  | 1 => .x19
  | 2 => .x10
  | _ => .x11

theorem payload_read (depth : Fin 13) (i : Fin 4) :
    inputMem depth (BitVec.ofNat 64 (16770760+8*i.val)) =
      ShrincsLegacyKeygenPairCall.storedExpr (BitVec.ofNat 64 (stack depth+104+8*i.val)) (payloadReg i) := by
  fin_cases depth <;> fin_cases i <;> shrincs_kernel_rfl

theorem payload_word (depth : Fin 13) (s : MachineState) (i : Fin 4) :
    (calledView depth s).getMem (BitVec.ofNat 64 (16770760+8*i.val)) =
      s.getReg (payloadReg i) := by
  have hv := ShrincsRvRebind.view_mem (callHash depth).st.regs.get
    (inputMem depth) s (BitVec.ofNat 64 (16770760+8*i.val))
  have h := congrArg (fun e : E => e.eval s) (payload_read depth i)
  exact hv.trans (h.trans (ShrincsLegacyKeygenPairCall.storedExpr_eval s _ _))

theorem payload_value (depth : Fin 13) (s : MachineState) :
    ShrincsKeygenPairFrame.payload (calledView depth s) =
      (s.getReg .x11 ++ s.getReg .x10) ++ (s.getReg .x19 ++ s.getReg .x22) := by
  have h0 := payload_word depth s ⟨0, by decide⟩
  have h1 := payload_word depth s ⟨1, by decide⟩
  have h2 := payload_word depth s ⟨2, by decide⟩
  have h3 := payload_word depth s ⟨3, by decide⟩
  simp only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, payloadReg] at h0 h1 h2 h3
  rw [ShrincsKeygenPairFrame.payload, h0, h1, h2, h3]
  simpa only [BitVec.cast_eq] using BitVec.append_assoc
    (x₁ := s.getReg .x11 ++ s.getReg .x10) (x₂ := s.getReg .x19) (x₃ := s.getReg .x22)

theorem query (depth : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (field : BitVec 6) (index : BitVec 17)
    (htree : s.getReg .x18 = tree.setWidth 64) (hleaf : s.getReg .x9 = leaf.setWidth 64)
    (hf : s.getReg .x23 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    hashInput ((ShrincsSignForsPair.frame depth).toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address 0 tree 3 leaf field index))
        [ShrincsBytes.unpack (s.getReg .x19 ++ s.getReg .x22),
          ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)])) := by
  rw [ShrincsSignForsPairQuery.frame_query, ShrincsBoundedAddress.pair_request]
  change ShrincsKeygenPairFrame.baseQuery (calledView depth s) = _
  rw [ShrincsKeygenPairFrame.baseQuery, payload_value,
    packed_address depth s tree leaf field index htree hleaf hf hi]

end ShrincsGolfCandidate.ShrincsSignForsPairContext
#print axioms ShrincsGolfCandidate.ShrincsSignForsPairContext.query
