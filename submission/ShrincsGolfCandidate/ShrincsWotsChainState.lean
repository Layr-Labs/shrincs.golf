import ShrincsGolfCandidate.ShrincsWotsChainPreserved

/-! Tree and leaf fields survive the verifier's WOTS chain helper. -/
namespace ShrincsGolfCandidate.ShrincsWotsChainState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem return_tree (s : MachineState) :
    (ShrincsWotsChainReturn.returnNode.res.toState s).getReg .x8 = s.getMem 16776280#64 := rfl

private theorem hash_saved (s : MachineState) (a : BitVec 256) (hout : s.getReg .x12 = 16775608#64) :
    (writeHash s a).getMem 16776280#64 = s.getMem 16776280#64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  change ((((s.setMem 16775608#64 (a.extractLsb' 0 64)).setMem 16775616#64
    (a.extractLsb' 64 64)).setMem 16775624#64 (a.extractLsb' 128 64)).setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16776280#64 = _
  simp (disch := decide) only [MachineState.getMem_setMem_ne]

theorem helper_tree (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsChainReturn.returned s a).getReg .x8 = s.getReg .x8 := by
  have hr : readMem {} ⟨none, 16776280⟩ ShrincsWotsChainHelper.frame.res.st.mem =
      some (.reg .x8, []) := by rfl
  have hm := Result.toState_getMem_of_read ShrincsWotsChainHelper.frame.res s hr
    (by simp [Oblig.all])
  exact (return_tree (ShrincsWotsChainReturn.afterHash s a)).trans
    ((hash_saved (ShrincsWotsChainHelper.frame.res.toState s) a rfl).trans hm)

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
