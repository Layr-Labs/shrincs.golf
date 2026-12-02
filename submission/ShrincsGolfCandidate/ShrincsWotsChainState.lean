import ShrincsGolfCandidate.ShrincsWotsChainPreserved

/-! Tree and leaf fields survive the verifier's WOTS chain helper. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainState
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The specialized helper never writes x8. Its shared epilogue entry
starts at the stack adjustment, after the generic helper's x8 reload. -/
theorem helper_tree (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsChainReturn.returned s a).getReg .x8 = s.getReg .x8 := rfl

theorem helper_leaf (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsChainReturn.returned s a).getReg .x9 = s.getReg .x9 := rfl

theorem next_tree (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsWotsChainStep.next s i a).getReg .x8 = s.getReg .x8 := by
  have ha (t : MachineState) : ((ShrincsWotsChainAdvance.result i).toState t).getReg .x8 =
      t.getReg .x8 := by fin_cases i <;> rfl
  have hc : (ShrincsWotsChainStep.called s i).getReg .x8 = s.getReg .x8 := rfl
  exact (ha _).trans ((helper_tree _ a).trans hc)

theorem next_leaf (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsWotsChainStep.next s i a).getReg .x9 = s.getReg .x9 := by
  have ha (t : MachineState) : ((ShrincsWotsChainAdvance.result i).toState t).getReg .x9 =
      t.getReg .x9 := by fin_cases i <;> rfl
  have hc : (ShrincsWotsChainStep.called s i).getReg .x9 = s.getReg .x9 := rfl
  exact (ha _).trans ((helper_leaf _ a).trans hc)

theorem next_node (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsWotsChainStep.next s i a).getReg .x11 ++
      (ShrincsWotsChainStep.next s i a).getReg .x10 = a.extractLsb' 0 128 := by
  have ha (t : MachineState) :
      ((ShrincsWotsChainAdvance.result i).toState t).getReg .x11 ++
        ((ShrincsWotsChainAdvance.result i).toState t).getReg .x10 = t.getReg .x11 ++ t.getReg .x10 := by
    fin_cases i <;> rfl
  exact (ha _).trans (ShrincsWotsChainReturn.returned_node (ShrincsWotsChainStep.called s i) a)

end ShrincsGolfCandidate.ShrincsWotsChainState
#print axioms ShrincsGolfCandidate.ShrincsWotsChainState.next_tree
#print axioms ShrincsGolfCandidate.ShrincsWotsChainState.next_node
