import ShrincsGolfCandidate.ShrincsWotsOffset

/-! The saved signature offset survives every authentication-path iteration. -/
namespace ShrincsGolfCandidate.ShrincsXmssOffset
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSelect ShrincsForsAuthIteration ShrincsForsAuthHashReturn
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem even_read :
    readMem {} ⟨none, 16776296#64⟩ ShrincsForsAuthPayload.evenPayload.res.st.mem =
      some (.ld (.c 16776296#64), []) := by
  rfl

private theorem odd_read :
    readMem {} ⟨none, 16776296#64⟩ ShrincsForsAuthPayload.oddPayload.res.st.mem =
      some (.ld (.c 16776296#64), []) := by
  rfl

private theorem frame_read :
    readMem {} ⟨none, 16776296#64⟩ ShrincsForsAuthHashFrame.hashFrame.res.st.mem =
      some (.ld (.c 16776296#64), []) := by
  rfl

private theorem return_read :
    readMem {} ⟨none, 16776296#64⟩ returnNode.res.st.mem =
      some (.ld (.c 16776296#64), []) := by
  rfl

theorem selected_saved (s : MachineState) :
    (selected s).getMem 16776296#64 = s.getMem 16776296#64 := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    exact Result.toState_getMem_of_read ShrincsForsAuthPayload.evenPayload.res s
      even_read (by simp [Oblig.all])
  · rw [selected, if_neg hb]
    exact Result.toState_getMem_of_read ShrincsForsAuthPayload.oddPayload.res s
      odd_read (by simp [Oblig.all])

private theorem frame_saved (s : MachineState) :
    (ShrincsForsAuthHashFrame.hashFrame.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 :=
  Result.toState_getMem_of_read ShrincsForsAuthHashFrame.hashFrame.res s
    frame_read (by simp [Oblig.all])

private theorem return_saved (s : MachineState) :
    (returnNode.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 :=
  Result.toState_getMem_of_read returnNode.res s return_read (by simp [Oblig.all])

private theorem after_hash_saved (s : MachineState) (a : BitVec 256) :
    (afterHash s a).getMem 16776296#64 = s.getMem 16776296#64 := by
  have h := frame_saved s
  change ((((ShrincsForsAuthHashFrame.hashFrame.res.toState s).setMem 16775320#64
    (a.extractLsb' 0 64)).setMem 16775328#64 (a.extractLsb' 64 64)).setMem
    16775336#64 (a.extractLsb' 128 64) |>.setMem
    16775344#64 (a.extractLsb' 192 64)).getMem 16776296#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

private theorem advance_memory (s : MachineState) (addr : Word) :
    (ShrincsForsAuthControl.advance.res.toState s).getMem addr = s.getMem addr := rfl

theorem iteration_saved (s : MachineState) (a : BitVec 256) :
    (afterIteration s a).getMem 16776296#64 = s.getMem 16776296#64 := by
  unfold afterIteration
  rw [advance_memory]
  unfold returned
  rw [return_saved, after_hash_saved, selected_saved]

theorem walk_saved (hash : Hash) (n : Nat) (s : MachineState) :
    (evalWithAnswerFn hash (ShrincsForsAuthCost.walk n s)).state.getMem 16776296#64 = s.getMem 16776296#64 := by
  induction n generalizing s with
  | zero => simp [ShrincsForsAuthCost.walk, evalWithAnswerFn_pure]
  | succ n ih =>
    simp only [ShrincsForsAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact (ih _).trans (iteration_saved s _)

theorem setup_saved (s : MachineState) :
    (ShrincsXmssAuthSetup.setup.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := by
  have h : readMem {} ⟨none, 16776296⟩ ShrincsXmssAuthSetup.setup.res.st.mem =
      some (.ld (.c 16776296), []) := by rfl
  exact Result.toState_getMem_of_read ShrincsXmssAuthSetup.setup.res s h (by simp [Oblig.all])

theorem call_saved (s : MachineState) :
    (ShrincsXmssAuthExecution.called s).getMem 16776296#64 = s.getMem 16776296#64 := rfl

theorem epilogue_saved (s : MachineState) :
    (ShrincsForsAuthExit.epilogue.res.toState s).getMem 16776296#64 = s.getMem 16776296#64 := rfl

theorem auth_saved (hash : Hash) (s : MachineState) :
    (ShrincsXmssAuthExecution.returned hash s).getMem 16776296#64 = s.getMem 16776296#64 :=
  (epilogue_saved _).trans ((walk_saved hash 9 _).trans ((setup_saved _).trans (call_saved s)))

theorem layer_offset (hash : Hash) (s : MachineState) (i : Fin 5) :
    (ShrincsLayerExecution.returned hash s i).getMem 16776296#64 =
      BitVec.ofNat 64 (2256+704*i.val) :=
  (auth_saved hash _).trans (ShrincsWotsOffset.layer_compressed_offset hash s i)

end ShrincsGolfCandidate.ShrincsXmssOffset
#print axioms ShrincsGolfCandidate.ShrincsXmssOffset.layer_offset
