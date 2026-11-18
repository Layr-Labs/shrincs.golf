import ShrincsGolfCandidate.ShrincsKeygenFirstChain

/-! Outer WOTS loop registers survive every key-generation chain iteration. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reg (i : Fin 5) : Reg :=
  match i.val with
  | 0 => .x9
  | 1 => .x18
  | 2 => .x19
  | 3 => .x21
  | _ => .x22

theorem helper_preserved (s : MachineState) (a : BitVec 256) (r : Fin 5) :
    (ShrincsKeygenChainHelper.returned s a).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem call_preserved (s : MachineState) (r : Fin 5) :
    (ShrincsKeygenChainStep.callHash.res.toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem advance_preserved (s : MachineState) (i : Fin 15) (r : Fin 5) :
    ((ShrincsKeygenChainStep.advance i).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases i <;> fin_cases r <;> rfl

theorem step_preserved (s : MachineState) (i : Fin 15) (a : BitVec 256) (r : Fin 5) :
    (ShrincsKeygenChainStep.next s i a).getReg (reg r) = s.getReg (reg r) :=
  (advance_preserved _ i r).trans ((helper_preserved _ a r).trans (call_preserved s r))

theorem loop_preserved (hash : Hash) (n i : Nat) (s : MachineState) (r : Fin 5) :
    (ShrincsKeygenChainLoop.run hash n i s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 15
    · rw [ShrincsKeygenChainLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (step_preserved s ⟨i, hi⟩ _ r)
    · rw [ShrincsKeygenChainLoop.run, dif_neg hi]

theorem first_endpoint_pointer (hash : Hash) (s : MachineState) :
    (ShrincsKeygenFirstChain.result hash s).getReg .x21 = 16770040 := by
  have h := loop_preserved hash 15 0 (ShrincsKeygenFirstChain.chainStart hash s) ⟨3, by decide⟩
  change (ShrincsKeygenFirstChain.result hash s).getReg .x21 =
    (ShrincsKeygenFirstChain.chainStart hash s).getReg .x21 at h
  exact h

end ShrincsGolfCandidate.ShrincsKeygenChainPreserved
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainPreserved.loop_preserved
