import ShrincsGolfCandidate.ShrincsSignAuthIteration

/-! Saved path parameters and caller registers survive every authentication-path iteration. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthSaved
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthSelect ShrincsSignAuthIteration ShrincsSignAuthHashReturn
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Five path parameters followed by thirteen saved caller registers. -/
def slot (i : Fin 18) : Word :=
  BitVec.ofNat 64 (if i.val = 0 then 16775848 else if i.val < 3 then 16775952 + 8*i.val
    else if i.val < 5 then 16775976 else 16776024 + 8*(i.val-5))

private theorem even_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ ShrincsSignAuthPayload.evenPayload.res.st.mem =
      some (.ld (.c (slot i)), []) := by
  fin_cases i <;> rfl

private theorem odd_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ ShrincsSignAuthPayload.oddPayload.res.st.mem =
      some (.ld (.c (slot i)), []) := by
  fin_cases i <;> rfl

private theorem frame_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ ShrincsSignAuthHashFrame.hashFrame.res.st.mem =
      some (.ld (.c (slot i)), []) := by
  fin_cases i <;> rfl

private theorem return_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ returnNode.res.st.mem =
      some (.ld (.c (slot i)), []) := by
  fin_cases i <;> rfl

theorem selected_saved (s : MachineState) (i : Fin 18) :
    (selected s).getMem (slot i) = s.getMem (slot i) := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    exact Result.toState_getMem_of_read ShrincsSignAuthPayload.evenPayload.res s
      (even_read i) (by simp [Oblig.all])
  · rw [selected, if_neg hb]
    exact Result.toState_getMem_of_read ShrincsSignAuthPayload.oddPayload.res s
      (odd_read i) (by simp [Oblig.all])

private theorem frame_saved (s : MachineState) (i : Fin 18) :
    (ShrincsSignAuthHashFrame.hashFrame.res.toState s).getMem (slot i) = s.getMem (slot i) :=
  Result.toState_getMem_of_read ShrincsSignAuthHashFrame.hashFrame.res s
    (frame_read i) (by simp [Oblig.all])

private theorem return_saved (s : MachineState) (i : Fin 18) :
    (returnNode.res.toState s).getMem (slot i) = s.getMem (slot i) :=
  Result.toState_getMem_of_read returnNode.res s (return_read i) (by simp [Oblig.all])

private theorem after_hash_saved (s : MachineState) (a : BitVec 256) (i : Fin 18) :
    (afterHash s a).getMem (slot i) = s.getMem (slot i) := by
  have h := frame_saved s i
  change ((((ShrincsSignAuthHashFrame.hashFrame.res.toState s).setMem 16775160#64
    (a.extractLsb' 0 64)).setMem 16775168#64 (a.extractLsb' 64 64)).setMem
    16775176#64 (a.extractLsb' 128 64) |>.setMem
    16775184#64 (a.extractLsb' 192 64)).getMem (slot i) = _
  fin_cases i <;> simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

private theorem advance_memory (s : MachineState) (addr : Word) :
    (ShrincsSignAuthControl.advance.res.toState s).getMem addr = s.getMem addr := rfl

theorem iteration_saved (s : MachineState) (a : BitVec 256) (i : Fin 18) :
    (afterIteration s a).getMem (slot i) = s.getMem (slot i) := by
  unfold afterIteration
  rw [advance_memory]
  unfold returned
  rw [return_saved, after_hash_saved, selected_saved]

end ShrincsGolfCandidate.ShrincsSignAuthSaved
#print axioms ShrincsGolfCandidate.ShrincsSignAuthSaved.iteration_saved
