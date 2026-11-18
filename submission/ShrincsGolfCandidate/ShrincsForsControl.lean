import ShrincsGolfCandidate.ShrincsForsAuthResult

/-! Counter updates and the ten-tree FORS recovery loop's exit decision. -/
namespace ShrincsGolfCandidate.ShrincsForsControl
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def controlCode : List (BitVec 32) := ShrincsMachine.verifyImage.code.drop 259 |>.take 5
shrincs_block advance := symRun {} controlCode 5132 5

private theorem control_code : CodeAt ShrincsMachine.verifyImage 5132 controlCode := by
  unfold CodeAt controlCode
  decide

theorem advance_steps (s : MachineState) (hp : s.pc = 5132) :
    Steps ShrincsMachine.verifyImage s 5 5 (advance.res.toState s) := by
  apply symRun_sound advance control_code s hp
  simp [Result.obligs, advance.res, Oblig.all]

theorem counters (s : MachineState) :
    (advance.res.toState s).getReg .x21 = s.getReg .x21 + 4 ∧
    (advance.res.toState s).getReg .x20 = s.getReg .x20 + s.getReg .x25 ∧
    (advance.res.toState s).getReg .x18 = s.getReg .x18 + 224 ∧
    (advance.res.toState s).getReg .x22 = s.getReg .x22 + 16 := ⟨rfl, rfl, rfl, rfl⟩

theorem next_pc (s : MachineState) :
    (advance.res.toState s).pc = if s.getReg .x21 + 4 = s.getReg .x26 then 5152 else 4920 := by
  simp [advance.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval]

theorem next_pc_tree (s : MachineState) (i : Fin 10)
    (hi : s.getReg .x21 = BitVec.ofNat 64 (4*i.val)) (hend : s.getReg .x26 = 40) :
    (advance.res.toState s).pc = if i.val = 9 then 5152 else 4920 := by
  rw [next_pc, hi, hend]
  fin_cases i <;> decide

theorem next_signature (s : MachineState) (i : Nat)
    (hi : s.getReg .x18 = BitVec.ofNat 64 (240+224*i)) :
    (advance.res.toState s).getReg .x18 = BitVec.ofNat 64 (240+224*(i+1)) := by
  rw [(counters s).2.2.1, hi]
  change BitVec.ofNat 64 (240+224*i) + BitVec.ofNat 64 224 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem next_tree (s : MachineState) (i : Nat)
    (hi : s.getReg .x21 = BitVec.ofNat 64 (4*i)) :
    (advance.res.toState s).getReg .x21 = BitVec.ofNat 64 (4*(i+1)) := by
  rw [(counters s).1, hi]
  change BitVec.ofNat 64 (4*i) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem next_root_pointer (s : MachineState) (i : Nat)
    (hi : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i)) :
    (advance.res.toState s).getReg .x22 = BitVec.ofNat 64 (16776431+16*(i+1)) := by
  rw [(counters s).2.2.2, hi]
  change BitVec.ofNat 64 (16776431+16*i) + BitVec.ofNat 64 16 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem execute_advance (s : MachineState) (hp : s.pc = 5132) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel+5) s =
      (fun r : Execution => r.charge 5 0) <$>
        execute ShrincsMachine.verifyImage fuel (advance.res.toState s) :=
  (advance_steps s hp).execute fuel

end ShrincsGolfCandidate.ShrincsForsControl
#print axioms ShrincsGolfCandidate.ShrincsForsControl.execute_advance
#print axioms ShrincsGolfCandidate.ShrincsForsControl.next_pc_tree
