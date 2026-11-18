import ShrincsGolfCandidate.ShrincsKeygenLeafMemory

/-! Restoration of the caller after a complete key-generation leaf. -/
namespace ShrincsGolfCandidate.ShrincsKeygenLeafCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def savedReg (i : Fin 9) : Reg :=
  match i.val with
  | 0 => .x23
  | 1 => .x22
  | 2 => .x21
  | 3 => .x20
  | 4 => .x19
  | 5 => .x18
  | 6 => .x9
  | 7 => .x8
  | _ => .x1

theorem setup_saved (s : MachineState) (i : Fin 9) :
    (ShrincsKeygenLeafExecution.setup.res.toState s).getMem
      (BitVec.ofNat 64 (16770648+8*i.val)) = s.getReg (savedReg i) := by
  fin_cases i <;> rfl

theorem compressed_saved (hash : Hash) (s : MachineState) (i : Fin 9) :
    (ShrincsKeygenLeafExecution.compressed hash s).getMem
      (BitVec.ofNat 64 (16770648+8*i.val)) = s.getReg (savedReg i) :=
  (ShrincsKeygenLeafMemory.compressed hash s _ (by fin_cases i <;> decide)).trans (setup_saved s i)

theorem epilogue_register (s : MachineState) (hsp : s.getReg .x2 = 16770000) (i : Fin 9) :
    (ShrincsKeygenLeafExecution.epilogue.res.toState s).getReg (savedReg i) =
      s.getMem (BitVec.ofNat 64 (16770648+8*i.val)) := by
  have hsp' : s.regs .x2 = 16770000 := hsp
  fin_cases i <;>
    simp [Result.toState, SymState.toState, ShrincsKeygenLeafExecution.epilogue.res,
      savedReg, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, memEval,
      hsp', MachineState.getReg]

theorem restored_register (hash : Hash) (s : MachineState) (i : Fin 9) :
    (ShrincsKeygenLeafExecution.result hash s).getReg (savedReg i) = s.getReg (savedReg i) :=
  (epilogue_register (ShrincsKeygenLeafExecution.compressed hash s) rfl i).trans
    (compressed_saved hash s i)

theorem epilogue_pc (s : MachineState) (hsp : s.getReg .x2 = 16770000) :
    (ShrincsKeygenLeafExecution.epilogue.res.toState s).pc =
      s.getMem 16770712#64 &&& 18446744073709551614#64 := by
  simp [Result.toState, SymState.toState, ShrincsKeygenLeafExecution.epilogue.res,
    E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, memEval, hsp]

theorem return_pc (hash : Hash) (s : MachineState) :
    (ShrincsKeygenLeafExecution.result hash s).pc = s.getReg .x1 &&& 18446744073709551614#64 := by
  rw [ShrincsKeygenLeafExecution.result, epilogue_pc _ rfl]
  have h := compressed_saved hash s ⟨8, by decide⟩
  change (ShrincsKeygenLeafExecution.compressed hash s).getMem 16770712#64 = s.getReg .x1 at h
  rw [h]

theorem epilogue_stack (s : MachineState) (hsp : s.getReg .x2 = 16770000) :
    (ShrincsKeygenLeafExecution.epilogue.res.toState s).getReg .x2 = 16770720 := by
  change s.getReg .x2 + 720#64 = _
  rw [hsp]
  rfl

theorem return_stack (hash : Hash) (s : MachineState) :
    (ShrincsKeygenLeafExecution.result hash s).getReg .x2 = 16770720 :=
  epilogue_stack (ShrincsKeygenLeafExecution.compressed hash s) rfl

end ShrincsGolfCandidate.ShrincsKeygenLeafCaller
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafCaller.restored_register
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafCaller.return_pc
#print axioms ShrincsGolfCandidate.ShrincsKeygenLeafCaller.return_stack
