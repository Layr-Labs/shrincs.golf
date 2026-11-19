import ShrincsGolfCandidate.ShrincsSignForsTreeEntry

/-! Execution and exact resource counts for recursive signing FORS trees. -/
namespace ShrincsGolfCandidate.ShrincsSignForsTreeExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsTreeCaller (nodeStack childDepth run restores)
open ShrincsSignForsTreeEntry (entry_eq)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def steps : Nat → Nat | 0 => 1635 | n+1 => 2*steps n+1067
def cycles : Nat → Nat | 0 => 2233 | n+1 => 2*cycles n+1366
def blocks : Nat → Nat | 0 => 2 | n+1 => 2*blocks n+1

theorem execute_tree (hash : Hash) (n : Nat) (depth : Fin 13) (hn : depth.val+n ≤ 12)
    (s : MachineState) (hp : s.pc = 7268)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (nodeStack depth))
    (hh : s.getReg .x12 = BitVec.ofNat 64 n) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+steps n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash n depth s))).charge (cycles n) (blocks n) := by
  induction n generalizing depth s fuel with
  | zero =>
    have h := ShrincsSignForsLeaf.execute_leaf hash depth s fuel
    rw [ShrincsSignForsTreeEntry.leaf_entry_eq s depth hp hsp hh] at h
    exact h
  | succ n ih =>
    have h : n < 12 ∧ depth.val < 12 := by omega
    let height : Fin 12 := ⟨n,h.1⟩
    let child := childDepth depth h.2
    have hcBound : child.val+n ≤ 12 := by dsimp [child, childDepth]; omega
    let startLeft := (ShrincsSignForsDescent.left depth height).toState s
    let left := run hash n child startLeft
    let startRight := ShrincsSignForsRightCall.callRight.res.toState left
    let right := run hash n child startRight
    have hl := restores hash n child hcBound startLeft
    have hr := restores hash n child hcBound startRight
    have lsp : startLeft.getReg .x2 = BitVec.ofNat 64 (nodeStack child) :=
      ShrincsSignForsTreeEntry.left_stack depth height h.2 s
    have rsp : startRight.getReg .x2 = BitVec.ofNat 64 (nodeStack child) :=
      (ShrincsSignForsRightCall.child_arguments left).2.2.2.2.2.2.trans hl.sp
    have lp : left.pc = 7360 := by
      rw [hl.pc, (ShrincsSignForsDescent.child_arguments s depth height).2.2.2.2.2.2.1]
      rfl
    have lh : left.getReg .x20 = BitVec.ofNat 64 n := by
      have hr := hl.registers ⟨3,by decide⟩
      change left.getReg .x20 = startLeft.getReg .x20 at hr
      exact hr.trans (ShrincsSignForsTreeEntry.left_facts depth height s).2
    have rp : right.pc = 7392 := by
      rw [hr.pc, (ShrincsSignForsRightCall.child_arguments left).2.2.2.2.2.1]
      rfl
    have psp : right.getReg .x2 = BitVec.ofNat 64 (ShrincsSignForsLeaf.stack depth) := by
      rw [hr.sp, ShrincsSignForsTreeCaller.child_stack]
    have hd := (ShrincsSignForsDescent.descent_steps s depth height).execute
      (fuel+1036+steps n+8+steps n)
    rw [entry_eq s depth ⟨n+1,by omega⟩ hp hsp hh] at hd
    have hc := (ShrincsSignForsRightCall.call_steps left lp).execute (fuel+1036+steps n)
    have hleft := ih child hcBound startLeft (ShrincsSignForsTreeEntry.left_facts depth height s).1 lsp
      (ShrincsSignForsDescent.child_arguments s depth height).2.2.2.1 (fuel+1036+steps n+8)
    have hright := ih child hcBound startRight (ShrincsSignForsRightCall.child_arguments left).1 rsp
      ((ShrincsSignForsRightCall.child_arguments left).2.2.2.1.trans lh) (fuel+1036)
    have hpair := ShrincsSignForsPair.execute_pair hash depth right rp psp fuel
    rw [show fuel+steps (n+1) = (fuel+1036+steps n+8+steps n)+23 by simp only [steps]; omega,
      hd, evalWithAnswerFn_map]
    change (evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+1036+steps n+8+steps n) startLeft)).charge 23 0 = _
    rw [hleft]
    change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+1036+steps n+8) left)).charge (cycles n) (blocks n)).charge 23 0 = _
    rw [hc, evalWithAnswerFn_map]
    change (((evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+1036+steps n) startRight)).charge 8 0).charge (cycles n) (blocks n)).charge 23 0 = _
    rw [hright]
    change ((((evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+1036) right)).charge (cycles n) (blocks n)).charge 8 0).charge (cycles n) (blocks n)).charge 23 0 = _
    rw [hpair]
    simp only [charge_charge, run, dif_pos h, cycles, blocks]
    rw [show 23 + (cycles n + (8 + (cycles n + 1335))) = 2*cycles n+1366 by omega,
      show 0 + (blocks n + (0 + (blocks n + 1))) = 2*blocks n+1 by omega]

theorem root_costs : steps 12 = 11066325 ∧ cycles 12 = 14740138 ∧ blocks 12 = 12287 := by
  decide

end ShrincsGolfCandidate.ShrincsSignForsTreeExecution
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeExecution.execute_tree
