import ShrincsGolfCandidate.ShrincsForsAuthCost

/-! Restoration of caller registers when the authentication loop returns. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSaved
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def epilogueCode : List (BitVec 32) := ShrincsMachine.verifyImage.code.drop 688 |>.take 15
shrincs_block epilogue := symRun {} epilogueCode 6848 15

private theorem epilogue_code : CodeAt ShrincsMachine.verifyImage 6848 epilogueCode := by
  unfold CodeAt epilogueCode
  decide

theorem epilogue_steps (s : MachineState) (hp : s.pc = 6848)
    (hsp : s.getReg .x2 = 16776000) :
    Steps ShrincsMachine.verifyImage s 15 15 (epilogue.res.toState s) := by
  apply symRun_sound epilogue epilogue_code s hp
  simp [Result.obligs, Oblig.all_iff, epilogue.res, Oblig.holds, Addr.eval,
    E.eval, hsp, accessValid, rangeValid, MEMORY_BYTES]

def savedReg (i : Fin 13) : Reg :=
  match i.val with
  | 0 => .x27 | 1 => .x26 | 2 => .x25 | 3 => .x24 | 4 => .x23
  | 5 => .x22 | 6 => .x21 | 7 => .x20 | 8 => .x19 | 9 => .x18
  | 10 => .x9 | 11 => .x8 | _ => .x1

def registerSlot (i : Fin 13) : Word := slot ⟨i.val+5, by omega⟩

theorem restored_register (s : MachineState) (hsp : s.getReg .x2 = 16776000) (i : Fin 13) :
    (epilogue.res.toState s).getReg (savedReg i) = s.getMem (registerSlot i) := by
  fin_cases i <;> simp [savedReg, registerSlot, slot, Result.toState_getReg,
    epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp]

theorem returned_pc (s : MachineState) (hsp : s.getReg .x2 = 16776000)
    (hret : s.getMem 16776280#64 = 5012) : (epilogue.res.toState s).pc = 5012 := by
  simp [Result.toState, SymState.toState, epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp, hret]

theorem restored_stack (s : MachineState) (hsp : s.getReg .x2 = 16776000) :
    (epilogue.res.toState s).getReg .x2 = 16776288 := by
  simp [Result.toState_getReg, epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp]

theorem preserved_node (s : MachineState) :
    (epilogue.res.toState s).getReg .x10 = s.getReg .x10 ∧
    (epilogue.res.toState s).getReg .x11 = s.getReg .x11 := ⟨rfl, rfl⟩

theorem execute_exit (s : MachineState) (hp : s.pc = 6848)
    (hsp : s.getReg .x2 = 16776000) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+15) s =
      (fun r : Execution => r.charge 15 0) <$>
        execute ShrincsMachine.verifyImage fuel (epilogue.res.toState s) :=
  (epilogue_steps s hp hsp).execute fuel

end ShrincsGolfCandidate.ShrincsForsAuthExit
#print axioms ShrincsGolfCandidate.ShrincsForsAuthExit.restored_register
#print axioms ShrincsGolfCandidate.ShrincsForsAuthExit.execute_exit
