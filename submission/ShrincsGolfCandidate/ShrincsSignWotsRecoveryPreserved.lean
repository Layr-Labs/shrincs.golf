import ShrincsGolfCandidate.ShrincsSignWotsRecoveryMemory

/-! Caller registers remain intact while completing a WOTS recovery chain. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def reg (i : Fin 11) : Reg :=
  match i.val with
  | 0 => .x8
  | 1 => .x9
  | 2 => .x18
  | 3 => .x19
  | 4 => .x20
  | 5 => .x21
  | 6 => .x22
  | 7 => .x23
  | 8 => .x24
  | 9 => .x26
  | _ => .x27

theorem step (s : MachineState) (a : BitVec 256) (r : Fin 11) :
    (ShrincsSignWotsRecoveryChainStep.next s a).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem loop (hash : Hash) (n : Nat) (s : MachineState) (r : Fin 11) :
    (ShrincsSignWotsRecoveryChainLoop.run hash n s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans (step s _ r)

theorem branch (s : MachineState) (d : Fin 16) (r : Fin 11) :
    ((ShrincsSignWotsRecoveryChainBody.branch d).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases d <;> rfl

theorem body (hash : Hash) (s : MachineState) (d : Fin 16) (r : Fin 11) :
    (ShrincsSignWotsRecoveryChainBody.result hash s d).getReg (reg r) = s.getReg (reg r) := by
  unfold ShrincsSignWotsRecoveryChainBody.result
  split
  · exact branch s d r
  · have h := (loop hash (15-d.val) ((ShrincsSignWotsRecoveryChainBody.branch d).toState s) r).trans
      (branch s d r)
    fin_cases r <;> exact h

theorem loaded (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (r : Fin 11) :
    (ShrincsSignWotsRecoveryLoaded.result hash s i hd).getReg (reg r) =
      (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg (reg r) := body hash _ _ r

theorem load_base (s : MachineState) (i : Fin 35) :
    (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x23 = s.getReg .x23 := by
  fin_cases i <;> rfl

theorem load_limit (s : MachineState) (i : Fin 35) :
    (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x26 = s.getReg .x26 := by
  fin_cases i <;> rfl

theorem loop_stack (hash : Hash) (n : Nat) (s : MachineState)
    (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsRecoveryChainLoop.run hash n s).getReg .x2 = 16776128 := by
  induction n generalizing s with
  | zero => exact hsp
  | succ n ih => exact ih _ (ShrincsSignWotsRecoveryChainStep.next_stack s _)

theorem branch_stack (s : MachineState) (d : Fin 16) :
    ((ShrincsSignWotsRecoveryChainBody.branch d).toState s).getReg .x2 = s.getReg .x2 := by
  fin_cases d <;> rfl

theorem body_stack (hash : Hash) (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsRecoveryChainBody.result hash s d).getReg .x2 = 16776128 := by
  unfold ShrincsSignWotsRecoveryChainBody.result
  split
  · exact (branch_stack s d).trans hsp
  · exact loop_stack hash (15-d.val) ((ShrincsSignWotsRecoveryChainBody.branch d).toState s)
      ((branch_stack s d).trans hsp)

theorem loaded_stack (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (ShrincsSignWotsRecoveryLoaded.result hash s i hd).getReg .x2 = 16776128 :=
  body_stack hash _ _ (ShrincsSignWotsRecoveryLoaded.loaded_stack s i)

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryPreserved.loaded
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryPreserved.loaded_stack
