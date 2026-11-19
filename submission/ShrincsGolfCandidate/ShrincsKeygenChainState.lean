import ShrincsGolfCandidate.ShrincsKeygenQueryContext
import ShrincsGolfCandidate.ShrincsKeygenHashReturn

/-! WOTS chain values and leaf addresses survive key-generation helper calls. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def value (s : MachineState) : Bytes 16 := s.getMem 16770608#64 ++ s.getMem 16770600#64

private theorem return_leaf (s : MachineState) :
    (ShrincsKeygenChainHelper.returnNode.res.toState s).getReg .x8 = s.getMem 16769992#64 := rfl

private theorem hash_saved (s : MachineState) (a : BitVec 256) (hout : s.getReg .x12 = 16769320#64) :
    (writeHash s a).getMem 16769992#64 = s.getMem 16769992#64 := by
  simp only [writeHash, hout, MachineState.getMem_setPC, MachineState.writeWords]
  change ((((s.setMem 16769320#64 (a.extractLsb' 0 64)).setMem 16769328#64
    (a.extractLsb' 64 64)).setMem 16769336#64 (a.extractLsb' 128 64)).setMem
    16769344#64 (a.extractLsb' 192 64)).getMem 16769992#64 = _
  simp (disch := decide) only [MachineState.getMem_setMem_ne]

theorem helper_leaf (s : MachineState) (a : BitVec 256) :
    (ShrincsKeygenChainHelper.returned s a).getReg .x8 = s.getReg .x8 := by
  have hr : readMem {} ⟨none, 16769992⟩ ShrincsKeygenChainHelper.frame.res.st.mem =
      some (.reg .x8, []) := by rfl
  have hm := Result.toState_getMem_of_read ShrincsKeygenChainHelper.frame.res s hr
    (by simp [Oblig.all])
  exact (return_leaf (ShrincsKeygenChainHelper.afterHash s a)).trans
    ((hash_saved (ShrincsKeygenChainHelper.frame.res.toState s) a rfl).trans hm)

theorem next_leaf (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    (ShrincsKeygenChainStep.next s i a).getReg .x8 = s.getReg .x8 := by
  have ha (t : MachineState) : ((ShrincsKeygenChainStep.advance i).toState t).getReg .x8 =
      t.getReg .x8 := by fin_cases i <;> rfl
  have hc : (ShrincsKeygenChainStep.callHash.res.toState s).getReg .x8 = s.getReg .x8 := rfl
  exact (ha _).trans ((helper_leaf _ a).trans hc)

private theorem advance_value (s : MachineState) (i : Fin 15) :
    value ((ShrincsKeygenChainStep.advance i).toState s) = s.getReg .x11 ++ s.getReg .x10 := by
  have h0 : readMem {} ⟨none, 16770600⟩ (ShrincsKeygenChainStep.advance i).st.mem =
      some (.reg .x10, []) := by fin_cases i <;> rfl
  have h1 : readMem {} ⟨none, 16770608⟩ (ShrincsKeygenChainStep.advance i).st.mem =
      some (.reg .x11, []) := by fin_cases i <;> rfl
  have hl := Result.toState_getMem_of_read (ShrincsKeygenChainStep.advance i) s h0
    (by simp [Oblig.all])
  have hh := Result.toState_getMem_of_read (ShrincsKeygenChainStep.advance i) s h1
    (by simp [Oblig.all])
  exact congrArg₂ BitVec.append hh hl

theorem next_value (s : MachineState) (i : Fin 15) (a : BitVec 256) :
    value (ShrincsKeygenChainStep.next s i a) = a.extractLsb' 0 128 :=
  (advance_value (ShrincsKeygenChainStep.returned s a) i).trans
    (ShrincsKeygenHashReturn.chain_node (ShrincsKeygenChainStep.callHash.res.toState s) a)

theorem setup_value (s : MachineState) :
    value (ShrincsKeygenFirstChain.setup.res.toState s) = s.getReg .x11 ++ s.getReg .x10 := rfl

theorem initial_value (hash : Hash) (s : MachineState) :
    value (ShrincsKeygenChainExecution.chainStart hash s) =
      (ShrincsKeygenChainExecution.secretAnswer hash s).extractLsb' 0 128 :=
  (setup_value (ShrincsKeygenChainExecution.secretResult hash s)).trans
    (ShrincsKeygenHashReturn.secret_node (ShrincsKeygenChainExecution.callSecret.res.toState s)
      (ShrincsKeygenChainExecution.secretAnswer hash s))

end ShrincsGolfCandidate.ShrincsKeygenChainState
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainState.next_leaf
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainState.next_value
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainState.initial_value
