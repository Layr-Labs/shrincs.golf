import ShrincsGolfCandidate.ShrincsKeygenPairMemory

/-! Internal-node epilogues restore the caller from the preserved stack frame. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack)
open ShrincsKeygenLeafCaller (savedReg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem epilogue_register (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) (i : Fin 9) :
    (ShrincsKeygenLeafExecution.epilogue.res.toState s).getReg (savedReg i) =
      s.getMem (base + BitVec.ofNat 64 (648+8*i.val)) := by
  have hsp' : s.regs .x2 = base := hsp
  fin_cases i <;>
    simp [Result.toState, SymState.toState, ShrincsKeygenLeafExecution.epilogue.res,
      savedReg, RegFile.get, E.eval, BinOp.eval, memEval, hsp', MachineState.getReg]

theorem slot_address (height : Fin 9) (i : Fin 9) :
    BitVec.ofNat 64 (stack height) + BitVec.ofNat 64 (648+8*i.val) =
      BitVec.ofNat 64 (stack height+648+8*i.val) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem restored_register (hash : Hash) (height : Fin 9) (s : MachineState) (i : Fin 9) :
    (ShrincsKeygenPairExecution.result hash height s).getReg (savedReg i) =
      s.getMem (BitVec.ofNat 64 (stack height+648+8*i.val)) := by
  rw [ShrincsKeygenPairExecution.result,
    epilogue_register _ _ (ShrincsKeygenPairExecution.hashed_stack hash height s) i, slot_address]
  exact ShrincsKeygenPairMemory.hashed_saved hash height s _ (by fin_cases height <;> fin_cases i <;> decide)

theorem epilogue_pc (s : MachineState) (base : Word) (hsp : s.getReg .x2 = base) :
    (ShrincsKeygenLeafExecution.epilogue.res.toState s).pc =
      s.getMem (base+712) &&& 18446744073709551614#64 := by
  simp [Result.toState, SymState.toState, ShrincsKeygenLeafExecution.epilogue.res,
    E.eval, BinOp.eval, memEval, hsp]

theorem return_pc (hash : Hash) (height : Fin 9) (s : MachineState) :
    (ShrincsKeygenPairExecution.result hash height s).pc =
      s.getMem (BitVec.ofNat 64 (stack height+712)) &&& 18446744073709551614#64 := by
  rw [ShrincsKeygenPairExecution.result,
    epilogue_pc _ _ (ShrincsKeygenPairExecution.hashed_stack hash height s)]
  have ha : BitVec.ofNat 64 (stack height) + 712 = BitVec.ofNat 64 (stack height+712) := by
    rw [BitVec.ofNat_add]
    rfl
  rw [ha, ShrincsKeygenPairMemory.hashed_saved hash height s _ (by fin_cases height <;> decide)]

theorem return_stack (hash : Hash) (height : Fin 9) (s : MachineState) :
    (ShrincsKeygenPairExecution.result hash height s).getReg .x2 =
      BitVec.ofNat 64 (stack height+720) := by
  change (ShrincsKeygenPairExecution.hashed hash height s).getReg .x2 + 720#64 = _
  rw [ShrincsKeygenPairExecution.hashed_stack, BitVec.ofNat_add]

theorem descent_saved (s : MachineState) (height : Fin 9) (i : Fin 9) :
    ((ShrincsKeygenDescent.left height).toState s).getMem
      (BitVec.ofNat 64 (stack height+648+8*i.val)) = s.getReg (savedReg i) := by
  fin_cases height <;> fin_cases i <;> rfl

theorem descent_ancestor_memory (s : MachineState) (height : Fin 9) (addr : Word)
    (ha : stack height+720 ≤ addr.toNat) :
    ((ShrincsKeygenDescent.left height).toState s).getMem addr = s.getMem addr := by
  apply ShrincsKeygenMemoryFrames.preserves (stack height+720) _ _ s addr ha
  fin_cases height <;> shrincs_eval

end ShrincsGolfCandidate.ShrincsKeygenPairCaller
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairCaller.restored_register
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairCaller.return_pc
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairCaller.descent_saved
