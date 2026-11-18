import ShrincsGolfCandidate.ShrincsHypertreeTerminal

/-! Preservation of the verifier's saved return address throughout FORS. -/
namespace ShrincsGolfCandidate.ShrincsForsReturnAddress
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem of_read (res : Result) (s : MachineState)
    (h : readMem {} ⟨none, 16777208⟩ res.st.mem = some (.ld (.c 16777208), [])) :
    (res.toState s).getMem 16777208#64 = s.getMem 16777208#64 :=
  Result.toState_getMem_of_read res s h (by simp [Oblig.all])

theorem leaf_frame_saved (s : MachineState) :
    (ShrincsForsLeafHelper.frame.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := by
  apply of_read
  rfl

theorem leaf_hash_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsForsLeafHelperReturn.afterHash s a).getMem 16777208#64 = s.getMem 16777208#64 := by
  change ((((ShrincsForsLeafHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16777208#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using leaf_frame_saved s

theorem leaf_return_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsForsLeafHelperReturn.returned s a).getMem 16777208#64 = s.getMem 16777208#64 := by
  have h := of_read ShrincsVerifyHashReturn.returnNode.res
    (ShrincsForsLeafHelperReturn.afterHash s a) (by rfl)
  exact h.trans (leaf_hash_saved s a)

theorem leaf_call_saved (s : MachineState) (i : Fin 10) :
    (ShrincsForsLeafExecution.called s i).getMem 16777208#64 = s.getMem 16777208#64 := by
  apply of_read
  fin_cases i <;> rfl

theorem auth_call_saved (s : MachineState) :
    (ShrincsForsAuthEntry.callAuth.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := rfl

theorem auth_setup_saved (s : MachineState) :
    (ShrincsForsAuthSetup.setup.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := by
  apply of_read
  rfl

theorem tree_saved (hash : Hash) (s : MachineState) (i : Fin 10) :
    (ShrincsForsTreeAdvance.returned hash s i).getMem 16777208#64 = s.getMem 16777208#64 := by
  exact (ShrincsXmssReturnAddress.epilogue_saved _).trans
    ((ShrincsXmssReturnAddress.walk_saved hash 13 _).trans
    ((auth_setup_saved _).trans ((auth_call_saved _).trans
    ((leaf_return_saved _ _).trans (leaf_call_saved s i)))))

private theorem advance_memory (s : MachineState) :
    (ShrincsForsStoreAdvance.advanced s).getMem 16777208#64 =
      (ShrincsForsStoreAdvance.stored s).getMem 16777208#64 := rfl

theorem next_saved (hash : Hash) (s : MachineState) (i : Fin 10)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) :
    (ShrincsForsTreeAdvance.next hash s i).getMem 16777208#64 = s.getMem 16777208#64 := by
  have hr := (ShrincsForsTreeAdvance.returned_pointer hash s i).trans hp
  have h := ShrincsForsStoreAdvance.stored_other (ShrincsForsTreeAdvance.returned hash s i)
    16777208#64 (by rw [hr]; fin_cases i <;> decide) (by rw [hr]; fin_cases i <;> decide)
  unfold ShrincsForsTreeAdvance.next
  rw [advance_memory]
  exact h.trans (tree_saved hash s i)

theorem loop_saved (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsForsLoopInvariant.Invariant i s) :
    (ShrincsForsLoopExecution.run hash n i s).state.getMem 16777208#64 = s.getMem 16777208#64 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 10
    · simp only [ShrincsForsLoopExecution.run, dif_pos hi]
      exact (ih (i+1) _ (ShrincsForsLoopInvariant.next_invariant hash s ⟨i, hi⟩ hs)).trans
        (next_saved hash s ⟨i, hi⟩ hs.rootPointer)
    · simp only [ShrincsForsLoopExecution.run, dif_neg hi]

theorem roots_frame_saved (s : MachineState) :
    (ShrincsForsRootsHelper.frame.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := by
  apply of_read
  rfl

theorem roots_hash_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsForsRootsReturn.afterHash s a).getMem 16777208#64 = s.getMem 16777208#64 := by
  change ((((ShrincsForsRootsHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem 16777208#64 = _
  simpa (disch := decide) only [MachineState.getMem_setMem_ne] using roots_frame_saved s

theorem roots_return_saved (s : MachineState) (a : BitVec 256) :
    (ShrincsForsRootsReturn.returned s a).getMem 16777208#64 = s.getMem 16777208#64 := by
  have h := of_read ShrincsForsRootsReturn.returnNode.res
    (ShrincsForsRootsReturn.afterHash s a) (by rfl)
  exact h.trans (roots_hash_saved s a)

theorem roots_call_saved (s : MachineState) :
    (ShrincsForsRootsCall.callRoots.res.toState s).getMem 16777208#64 = s.getMem 16777208#64 := by
  apply of_read
  rfl

theorem result_saved (hash : Hash) (s : MachineState)
    (hs : ShrincsForsLoopInvariant.Invariant 0 s) :
    (ShrincsForsExecution.result hash s).getMem 16777208#64 = s.getMem 16777208#64 :=
  (roots_return_saved _ _).trans ((roots_call_saved _).trans (loop_saved hash 10 0 s hs))

end ShrincsGolfCandidate.ShrincsForsReturnAddress
#print axioms ShrincsGolfCandidate.ShrincsForsReturnAddress.loop_saved

#print axioms ShrincsGolfCandidate.ShrincsForsReturnAddress.result_saved
