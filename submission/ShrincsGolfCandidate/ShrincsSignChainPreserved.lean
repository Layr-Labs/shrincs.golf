import ShrincsGolfCandidate.ShrincsSignChainLoop

/-! Outer XMSS leaf registers survive every chain hash and loop iteration. -/
namespace ShrincsGolfCandidate.ShrincsSignChainPreserved
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reg (i : Fin 8) : Reg :=
  match i.val with
  | 0 => .x8
  | 1 => .x9
  | 2 => .x18
  | 3 => .x19
  | 4 => .x20
  | 5 => .x21
  | 6 => .x22
  | _ => .x23

private theorem return_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignChainHelper.returnNode depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases depth <;> rfl

private theorem frame_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignChainHelper.frame depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases depth <;> rfl

private theorem hash_reg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := by
  simp [writeHash, MachineState.writeWords]
  rfl

theorem helper_preserved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 8) :
    (ShrincsSignChainHelper.returned depth s a).getReg (reg r) = s.getReg (reg r) := by
  rw [ShrincsSignChainHelper.returned, return_preserved depth _ r,
    ShrincsSignChainHelper.afterHash, hash_reg, frame_preserved depth s r]

theorem helper_x8 (depth : Fin 10) (s : MachineState) (a : BitVec 256) :
    (ShrincsSignChainHelper.returned depth s a).getReg .x8 = s.getReg .x8 :=
  helper_preserved depth s a 0

theorem call_preserved (depth : Fin 10) (s : MachineState) (r : Fin 8) :
    ((ShrincsSignChainCall.callHash depth).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases depth <;> fin_cases r <;> rfl

theorem advance_preserved (s : MachineState) (r : Fin 8) :
    (ShrincsSignChainStep.advance.res.toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem step_preserved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (r : Fin 8) :
    (ShrincsSignChainStep.next depth s a).getReg (reg r) = s.getReg (reg r) :=
  (advance_preserved _ r).trans ((helper_preserved depth _ a r).trans (call_preserved depth s r))

theorem loop_preserved (hash : Hash) (depth : Fin 10) (n i : Nat) (s : MachineState) (r : Fin 8) :
    (ShrincsSignChainLoop.run hash depth n i s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · rw [ShrincsSignChainLoop.run, if_pos hi]
      exact (ih (i+1) _).trans (step_preserved depth s _ r)
    · rw [ShrincsSignChainLoop.run, if_neg hi]

end ShrincsGolfCandidate.ShrincsSignChainPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignChainPreserved.loop_preserved
