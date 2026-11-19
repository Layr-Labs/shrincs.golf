import ShrincsGolfCandidate.ShrincsSignAuthCost

/-! Restoration of caller registers when the authentication loop returns. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthSaved
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def epilogueCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1513 |>.take 15
shrincs_block epilogue := symRun {} epilogueCode 10148 15

private theorem epilogue_code : CodeAt ShrincsMachine.signImage 10148 epilogueCode := by
  unfold CodeAt epilogueCode
  decide

theorem epilogue_steps (s : MachineState) (hp : s.pc = 10148)
    (hsp : s.getReg .x2 = 16775840) :
    Steps ShrincsMachine.signImage s 15 15 (epilogue.res.toState s) := by
  apply symRun_sound epilogue epilogue_code s hp
  simp [Result.obligs, Oblig.all_iff, epilogue.res, Oblig.holds, Addr.eval,
    E.eval, hsp, accessValid, rangeValid, MEMORY_BYTES]

def savedReg (i : Fin 13) : Reg :=
  match i.val with
  | 0 => .x27 | 1 => .x26 | 2 => .x25 | 3 => .x24 | 4 => .x23
  | 5 => .x22 | 6 => .x21 | 7 => .x20 | 8 => .x19 | 9 => .x18
  | 10 => .x9 | 11 => .x8 | _ => .x1

def registerSlot (i : Fin 13) : Word := slot ⟨i.val+5, by omega⟩

theorem restored_register (s : MachineState) (hsp : s.getReg .x2 = 16775840) (i : Fin 13) :
    (epilogue.res.toState s).getReg (savedReg i) = s.getMem (registerSlot i) := by
  fin_cases i <;> simp [savedReg, registerSlot, slot, Result.toState_getReg,
    epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp]

theorem returned_pc (s : MachineState) (hsp : s.getReg .x2 = 16775840) :
    (epilogue.res.toState s).pc = s.getMem 16776120#64 &&& (-2#64) := by
  simp [Result.toState, SymState.toState, epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp]

theorem restored_stack (s : MachineState) (hsp : s.getReg .x2 = 16775840) :
    (epilogue.res.toState s).getReg .x2 = 16776128 := by
  simp [Result.toState_getReg, epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp]

theorem preserved_node (s : MachineState) :
    (epilogue.res.toState s).getReg .x10 = s.getReg .x10 ∧
    (epilogue.res.toState s).getReg .x11 = s.getReg .x11 := ⟨rfl, rfl⟩

theorem execute_exit (s : MachineState) (hp : s.pc = 10148)
    (hsp : s.getReg .x2 = 16775840) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+15) s =
      (fun r : Execution => r.charge 15 0) <$>
        execute ShrincsMachine.signImage fuel (epilogue.res.toState s) :=
  (epilogue_steps s hp hsp).execute fuel

end ShrincsGolfCandidate.ShrincsSignAuthExit
#print axioms ShrincsGolfCandidate.ShrincsSignAuthExit.restored_register
#print axioms ShrincsGolfCandidate.ShrincsSignAuthExit.execute_exit
