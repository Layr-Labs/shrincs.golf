import ShrincsGolfCandidate.ShrincsKeygenTreeCaller

/-! Execution and exact resource counts of the recursive key-generation tree. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTreeExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenTreeCaller (nodeStack run restores)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def steps : Nat → Nat | 0 => 461076 | n+1 => 2*steps n+1061
def cycles : Nat → Nat | 0 => 631515 | n+1 => 2*cycles n+1360
def blocks : Nat → Nat | 0 => 570 | n+1 => 2*blocks n+1

theorem stack_eq (height : Fin 10) :
    16777200-720*(9-height.val) = nodeStack height.val := by
  fin_cases height <;> rfl

theorem entry_eq (s : MachineState) (height : Fin 10) (hp : s.pc = 4272)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack height.val))
    (hh : s.getReg .x10 = BitVec.ofNat 64 height.val) :
    (ShrincsKeygenEntry.nodeEntry height).toState s 4272 = s := by
  have hsp' : s.getReg .x2 = BitVec.ofNat 64 (16777200-720*(9-height.val)) := by
    rw [stack_eq ⟨height.val, by omega⟩]
    exact hsp
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hh.symm | exact hsp'.symm | rfl
  · exact hp.symm

theorem left_pc (height : Fin 9) (s : MachineState) :
    ((ShrincsKeygenDescent.left height).toState s).pc = 4272 := by
  fin_cases height <;> rfl

theorem left_saved_height (height : Fin 9) (s : MachineState) :
    ((ShrincsKeygenDescent.left height).toState s).getReg .x18 = BitVec.ofNat 64 height.val := by
  fin_cases height <;> rfl

theorem right_pc (height : Fin 9) (s : MachineState) :
    ((ShrincsKeygenRightCall.result height).toState s).pc = 4272 := by
  fin_cases height <;> rfl

theorem right_entry_eq (s : MachineState) (height : Fin 9) (hp : s.pc = 4348)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack height.val))
    (hh : s.getReg .x18 = BitVec.ofNat 64 height.val) :
    (ShrincsKeygenRightCall.entry height).toState s 4348 = s := by
  have hsp' : s.getReg .x2 = BitVec.ofNat 64 (16777200-720*(9-height.val)) := by
    rw [stack_eq ⟨height.val, by omega⟩]
    exact hsp
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hh.symm | exact hsp'.symm | rfl
  · exact hp.symm

theorem execute_tree (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState)
    (hp : s.pc = 4272) (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack n))
    (hh : s.getReg .x10 = BitVec.ofNat 64 n) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+steps n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (run hash n s))).charge (cycles n) (blocks n) := by
  induction n generalizing s fuel with
  | zero =>
    have h := ShrincsKeygenLeafExecution.execute_leaf hash s fuel
    rw [entry_eq s ⟨0,by decide⟩ hp hsp hh] at h
    exact h
  | succ n ih =>
    have hn' : n < 9 := by omega
    let height : Fin 9 := ⟨n,hn'⟩
    let startLeft := (ShrincsKeygenDescent.left height).toState s
    let left := run hash n startLeft
    let startRight := (ShrincsKeygenRightCall.result height).toState left
    let right := run hash n startRight
    have hl := restores hash n (by omega) startLeft
    have hr := restores hash n (by omega) startRight
    have lsp : startLeft.getReg .x2 = BitVec.ofNat 64 (nodeStack n) := by
      rw [ShrincsKeygenDescent.child_stack, stack_eq ⟨n,by omega⟩]
    have rsp : startRight.getReg .x2 = BitVec.ofNat 64 (nodeStack n) := by
      rw [(ShrincsKeygenRightCall.child_arguments left height).2.2.2, stack_eq ⟨n,by omega⟩]
    have lp : left.pc = 4348 := by
      rw [hl.pc, ShrincsKeygenDescent.child_return]; rfl
    have lh : left.getReg .x18 = BitVec.ofNat 64 n := by
      have h := hl.registers ⟨5,by decide⟩
      change left.getReg .x18 = startLeft.getReg .x18 at h
      rw [h, left_saved_height]
    have rp : right.pc = 4372 := by
      rw [hr.pc, (ShrincsKeygenRightCall.child_arguments left height).2.2.1]; rfl
    have hd := (ShrincsKeygenDescent.descent_steps s height).execute
      (fuel+1036+steps n+6+steps n)
    rw [entry_eq s ⟨n+1,by omega⟩ hp hsp hh] at hd
    have hc := (ShrincsKeygenRightCall.call_steps left height).execute (fuel+1036+steps n)
    rw [right_entry_eq left height lp hl.sp lh] at hc
    have hleft := ih (by omega) startLeft (left_pc height s) lsp
      (ShrincsKeygenDescent.child_height s height) (fuel+1036+steps n+6)
    have hright := ih (by omega) startRight (right_pc height left) rsp
      (ShrincsKeygenRightCall.child_arguments left height).1 (fuel+1036)
    have hpair := ShrincsKeygenPairExecution.execute_pair hash height right rp hr.sp fuel
    rw [show fuel+steps (n+1) = (fuel+1036+steps n+6+steps n)+19 by simp only [steps]; omega,
      hd, evalWithAnswerFn_map]
    change (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage
      (fuel+1036+steps n+6+steps n) startLeft)).charge 19 0 = _
    rw [hleft]
    change ((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage
      (fuel+1036+steps n+6) left)).charge (cycles n) (blocks n)).charge 19 0 = _
    rw [hc, evalWithAnswerFn_map]
    change (((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage
      (fuel+1036+steps n) startRight)).charge 6 0).charge (cycles n) (blocks n)).charge 19 0 = _
    rw [hright]
    change ((((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage
      (fuel+1036) right)).charge (cycles n) (blocks n)).charge 6 0).charge (cycles n) (blocks n)).charge 19 0 = _
    rw [hpair]
    simp only [charge_charge, run, dif_pos hn', cycles, blocks]
    congr 1 <;> omega

theorem root_costs : steps 9 = 236613083 ∧ cycles 9 = 324030640 ∧ blocks 9 = 292351 := by
  decide

end ShrincsGolfCandidate.ShrincsKeygenTreeExecution
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeExecution.execute_tree
