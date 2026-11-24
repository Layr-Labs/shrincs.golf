import ShrincsGolfCandidate.ShrincsSignForsRootCompression
import ShrincsGolfCandidate.ShrincsSignForsSelectedValues
import ShrincsGolfCandidate.ShrincsSignForsCompressionQuery
import ShrincsGolfCandidate.ShrincsSignForsRecovery
/-! The return from FORS compression writes the oracle result into the first hypertree message. -/
namespace ShrincsGolfCandidate.ShrincsSignForsCompressionMessage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRootCompression (frame returnFrame returned)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def message (s : MachineState) : Bytes 16 := s.getMem 16776152#64 ++ s.getMem 16776160#64

shrincs_expr storedLow := ((readMem {} ⟨none,16776160#64⟩ returnFrame.res.st.mem).getD (.c 0, [])).1
shrincs_expr storedHigh := ((readMem {} ⟨none,16776152#64⟩ returnFrame.res.st.mem).getD (.c 0, [])).1

private theorem stored_low (s : MachineState) : (returnFrame.res.toState s).getMem 16776160#64 = s.getMem 16775448#64 := by
  have hr := Result.toState_getMem_of_read returnFrame.res s
    (show readMem {} ⟨none,16776160#64⟩ returnFrame.res.st.mem = some (storedLow.res,[]) by shrincs_kernel_rfl) (by simp [Oblig.all])
  refine hr.trans ?_
  norm_num [storedLow.res,E.eval,BinOp.eval,UnOp.eval,wordResult,StoreKind.merge,LoadKind.fromWord,alignToDword,byteOffset]
  simp only [extractByte,replaceByte,replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [BitVec.getElem_signExtend]

private theorem stored_high (s : MachineState) : (returnFrame.res.toState s).getMem 16776152#64 = s.getMem 16775456#64 := by
  have hr := Result.toState_getMem_of_read returnFrame.res s
    (show readMem {} ⟨none,16776152#64⟩ returnFrame.res.st.mem = some (storedHigh.res,[]) by shrincs_kernel_rfl) (by simp [Oblig.all])
  refine hr.trans ?_
  norm_num [storedHigh.res,E.eval,BinOp.eval,UnOp.eval,wordResult,StoreKind.merge,LoadKind.fromWord,alignToDword,byteOffset]
  simp only [extractByte,replaceByte,replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [BitVec.getElem_signExtend]

theorem returned_message (s : MachineState) (a : BitVec 256) : message (returned s a) = a.extractLsb' 0 128 := by
  rw [message,returned,stored_high,stored_low]
  have h := ShrincsSignForsSelectedValues.hash_word_at (frame.res.toState s) a
  have h0 : (writeHash (frame.res.toState s) a).getMem 16775448#64 = a.extractLsb' 0 64 := h 0 rfl
  have h1 : (writeHash (frame.res.toState s) a).getMem 16775456#64 = a.extractLsb' 64 64 := h 1 rfl
  rw [h0,h1,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

theorem completed_value (hash : Hash) (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (ht : (ShrincsSignForsRecovery.recovery hash s).state.getReg .x8 = tree.setWidth 64)
    (hl : (ShrincsSignForsRecovery.recovery hash s).state.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (message (ShrincsSignForsRecovery.completed hash s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address 0 tree 4 leaf 0 0) (List.ofFn fun i : Fin 10 =>
          ShrincsBytes.unpack (ShrincsForsCompression.node (ShrincsSignForsRecovery.recovery hash s).state i)) := by
  rw [ShrincsSignForsRecovery.completed, returned_message]
  exact ShrincsSignForsCompressionQuery.value hash _ tree leaf ht hl
end ShrincsGolfCandidate.ShrincsSignForsCompressionMessage
#print axioms ShrincsGolfCandidate.ShrincsSignForsCompressionMessage.completed_value
