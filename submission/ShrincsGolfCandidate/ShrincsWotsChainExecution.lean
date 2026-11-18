import ShrincsGolfCandidate.ShrincsWotsChainBranch

/-! Execution from the digit branch through the completed WOTS chain. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainLoop
open ShrincsForsAuthCost (Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem loop_exit (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n = 15) (hn : n ≠ 0) : (run hash n i s).state.pc = 5456 := by
  induction n generalizing i s with
  | zero => contradiction
  | succ n ih =>
    have hi : i < 15 := by omega
    simp only [run, dif_pos hi]
    cases n with
    | zero =>
      change (nextState hash s ⟨i, hi⟩).pc = 5456
      rw [nextState, ShrincsWotsChainStep.next_pc]
      have hi14 : i = 14 := by omega
      simp [ShrincsWotsChainAdvance.nextPc, hi14]
    | succ n => exact ih (i+1) (nextState hash s ⟨i, hi⟩) (by omega) (by omega)

def branchState (s : MachineState) (d : Fin 16) : MachineState :=
  (ShrincsWotsChainBranch.result d).toState s

def body (hash : Hash) (s : MachineState) (d : Fin 16) : Trace :=
  run hash (15-d.val) d.val (branchState s d)

theorem body_bounds (hash : Hash) (s : MachineState) (d : Fin 16) :
    (body hash s d).steps ≤ 12105 ∧ (body hash s d).cycles ≤ 16590 := by
  have hd := d.isLt
  have h := bounds hash (15-d.val) d.val (branchState s d) (by omega)
  dsimp only [body]
  constructor <;> omega

theorem body_exit (hash : Hash) (s : MachineState) (d : Fin 16) :
    (body hash s d).state.pc = 5456 := by
  by_cases hd : d.val < 15
  · exact loop_exit hash (15-d.val) d.val (branchState s d) (by omega) (by omega)
  · have hd15 : d.val = 15 := by have h := d.isLt; omega
    simp only [body, hd15, Nat.sub_self, run]
    rw [branchState, ShrincsWotsChainBranch.next_pc]
    simp [ShrincsWotsChainBranch.nextPc, hd15]

theorem execute_body (hash : Hash) (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x24 = 15) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12105) (branchState s d)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+12105-(body hash s d).steps) (body hash s d).state)).charge
        (body hash s d).cycles (15-d.val) := by
  by_cases hd : d.val < 15
  · have hp : (branchState s d).pc = 5624 := by
      rw [branchState, ShrincsWotsChainBranch.next_pc]
      simp [ShrincsWotsChainBranch.nextPc, show d.val ≠ 15 by omega]
    exact execute_full_chain hash (branchState s d) ⟨d.val, hd⟩
      (ShrincsWotsChainBranch.next_invariant s d hsp hl) hp fuel
  · have hd15 : d.val = 15 := by have h := d.isLt; omega
    simp only [body, hd15, Nat.sub_self, run, Nat.sub_zero, charge_zero]

theorem execute_chain (hash : Hash) (s : MachineState) (d : Fin 16)
    (hp : s.pc = 5620) (hd : s.getReg .x20 = BitVec.ofNat 64 d.val)
    (h14 : s.getReg .x23 = 14) (hsp : s.getReg .x2 = 16776288)
    (h15 : s.getReg .x24 = 15) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12106) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+12105-(body hash s d).steps) (body hash s d).state)).charge
        (1+(body hash s d).cycles) (15-d.val) := by
  have he := (ShrincsWotsChainBranch.branch_steps s d).execute (fuel+12105)
  rw [ShrincsWotsChainBranch.entry_eq s d hp hd h14] at he
  rw [show fuel+12106 = (fuel+12105)+1 by omega, he]
  simp only [evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12105) (branchState s d))).charge 1 0 = _
  rw [execute_body hash s d hsp h15 fuel, charge_charge, Nat.zero_add]

end ShrincsGolfCandidate.ShrincsWotsChainExecution
#print axioms ShrincsGolfCandidate.ShrincsWotsChainExecution.execute_chain
#print axioms ShrincsGolfCandidate.ShrincsWotsChainExecution.body_exit
