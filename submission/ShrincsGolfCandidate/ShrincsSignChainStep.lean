import ShrincsGolfCandidate.ShrincsSignChainCall

/-! A full signing XMSS chain iteration: hash, store, increment, and branch. -/
namespace ShrincsGolfCandidate.ShrincsSignChainStep
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignChainHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def advanceCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1145 |>.take 4
shrincs_block advance := symRun {} advanceCode 8676 4

private theorem advance_code : CodeAt ShrincsMachine.signImage 8676 advanceCode := by
  unfold CodeAt advanceCode
  decide

theorem advance_steps (s : MachineState) (depth : Fin 10) (hp : s.pc = 8676)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    Steps ShrincsMachine.signImage s 4 4 (advance.res.toState s) := by
  apply symRun_sound advance advance_code s hp
  fin_cases depth <;>
    simp [Result.obligs, Oblig.all_iff, advance.res, Oblig.holds, Addr.eval,
      E.eval, hsp, stack, accessValid, rangeValid, MEMORY_BYTES]

def nextPc (i : Fin 15) : Word := if i.val = 14 then 8692 else 8628

theorem advance_counter (s : MachineState) (i : Fin 15)
    (hc : s.getReg .x24 = BitVec.ofNat 64 i.val) :
    (advance.res.toState s).getReg .x24 = BitVec.ofNat 64 (i.val+1) := by
  change ((s.getReg .x24).setWidth 32 + 1#32).signExtend 64 = _
  rw [hc]
  fin_cases i <;> rfl

theorem advance_pc (s : MachineState) (i : Fin 15)
    (hc : s.getReg .x24 = BitVec.ofNat 64 i.val) (hl : s.getReg .x21 = 15) :
    (advance.res.toState s).pc = nextPc i := by
  simp only [Result.toState, SymState.toState, advance.res, E.eval, BinOp.eval, CmpOp.eval, hc, hl]
  fin_cases i <;> rfl

def next (depth : Fin 10) (s : MachineState) (a : BitVec 256) : MachineState :=
  advance.res.toState (ShrincsSignChainCall.returned depth s a)

theorem execute_step (s : MachineState) (depth : Fin 10) (hp : s.pc = 8628)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+807) s = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput ((ShrincsSignChainHelper.frame depth).toState ((ShrincsSignChainCall.callHash depth).toState s)))
      (fun r : Execution => r.charge 1106 1) <$>
        execute ShrincsMachine.signImage fuel (next depth s answer)) := by
  have ha (a : BitVec 256) :=
    (advance_steps (ShrincsSignChainCall.returned depth s a) depth
      (ShrincsSignChainHelper.returned_pc depth _ a)
      (ShrincsSignChainHelper.returned_stack depth _ a)).execute fuel
  rw [show fuel+807 = (fuel+4)+803 by omega, ShrincsSignChainCall.execute_call s depth hp hsp]
  simp only [ha, Functor.map_map, charge_charge]
  rfl

theorem next_counter (depth : Fin 10) (s : MachineState) (a : BitVec 256) (i : Fin 15)
    (hc : s.getReg .x24 = BitVec.ofNat 64 i.val) :
    (next depth s a).getReg .x24 = BitVec.ofNat 64 (i.val+1) :=
  advance_counter _ i ((ShrincsSignChainCall.returned_counter depth s a).trans hc)

theorem next_pc (depth : Fin 10) (s : MachineState) (a : BitVec 256) (i : Fin 15)
    (hc : s.getReg .x24 = BitVec.ofNat 64 i.val) (hl : s.getReg .x21 = 15) :
    (next depth s a).pc = nextPc i :=
  advance_pc _ i ((ShrincsSignChainCall.returned_counter depth s a).trans hc)
    ((ShrincsSignChainCall.returned_limit depth s a).trans hl)

theorem next_stack (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (next depth s a).getReg .x2 = BitVec.ofNat 64 (stack depth) := by
  have h (t : MachineState) : (advance.res.toState t).getReg .x2 = t.getReg .x2 := rfl
  unfold next
  rw [h]
  unfold ShrincsSignChainCall.returned
  exact ShrincsSignChainHelper.returned_stack depth _ a

theorem next_limit (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (next depth s a).getReg .x21 = s.getReg .x21 := by
  have h (t : MachineState) : (advance.res.toState t).getReg .x21 = t.getReg .x21 := rfl
  unfold next
  rw [h]
  exact ShrincsSignChainCall.returned_limit depth s a

end ShrincsGolfCandidate.ShrincsSignChainStep
#print axioms ShrincsGolfCandidate.ShrincsSignChainStep.execute_step
