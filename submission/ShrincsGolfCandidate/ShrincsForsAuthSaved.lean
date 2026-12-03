import ShrincsGolfCandidate.ShrincsForsAuthIteration

/-! Saved path parameters and caller registers survive every authentication-path iteration. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthSaved
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSelect ShrincsForsAuthIteration ShrincsForsAuthHashReturn
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Five path parameters followed by thirteen saved caller registers. -/
def slot (i : Fin 18) : Word :=
  BitVec.ofNat 64 (if i.val = 0 then 16776008 else if i.val < 4 then 16776112 + 8*i.val else
    if i.val = 4 then 16776040 else 16776184 + 8*(i.val-5))

private theorem even_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ ShrincsForsAuthPayload.evenPayload.res.st.mem =
      some (.ld (.c (slot i)), []) := by
  fin_cases i <;> rfl

private theorem odd_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ ShrincsForsAuthPayload.oddPayload.res.st.mem =
      some (.ld (.c (slot i)), []) := by
  fin_cases i <;> rfl

private theorem frame_read (i : Fin 18) :
    readMem {} ⟨none, slot i⟩ ShrincsForsAuthHashFrame.hashFrame.res.st.mem =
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
    exact Result.toState_getMem_of_read ShrincsForsAuthPayload.evenPayload.res s
      (even_read i) (by simp [Oblig.all])
  · rw [selected, if_neg hb]
    exact Result.toState_getMem_of_read ShrincsForsAuthPayload.oddPayload.res s
      (odd_read i) (by simp [Oblig.all])

private theorem frame_saved (s : MachineState) (i : Fin 18) :
    (ShrincsForsAuthHashFrame.hashFrame.res.toState s).getMem (slot i) = s.getMem (slot i) :=
  Result.toState_getMem_of_read ShrincsForsAuthHashFrame.hashFrame.res s
    (frame_read i) (by simp [Oblig.all])

private theorem return_saved (s : MachineState) (i : Fin 18) :
    (returnNode.res.toState s).getMem (slot i) = s.getMem (slot i) :=
  Result.toState_getMem_of_read returnNode.res s (return_read i) (by simp [Oblig.all])

private theorem after_hash_saved (s : MachineState) (a : BitVec 256) (i : Fin 18) :
    (afterHash s a).getMem (slot i) = s.getMem (slot i) := by
  have h := frame_saved s i
  change ((((ShrincsForsAuthHashFrame.hashFrame.res.toState s).setMem 16775320#64
    (a.extractLsb' 0 64)).setMem 16775328#64 (a.extractLsb' 64 64)).setMem
    16775336#64 (a.extractLsb' 128 64) |>.setMem
    16775344#64 (a.extractLsb' 192 64)).getMem (slot i) = _
  fin_cases i <;> simpa (disch := decide) only [MachineState.getMem_setMem_ne] using h

private theorem advance_memory (s : MachineState) (addr : Word) :
    (ShrincsForsAuthControl.advance.res.toState s).getMem addr = s.getMem addr := rfl

theorem iteration_saved (s : MachineState) (a : BitVec 256) (i : Fin 18) :
    (afterIteration s a).getMem (slot i) = s.getMem (slot i) := by
  unfold afterIteration
  rw [advance_memory]
  unfold returned
  rw [return_saved, after_hash_saved, selected_saved]

end ShrincsGolfCandidate.ShrincsForsAuthSaved
#print axioms ShrincsGolfCandidate.ShrincsForsAuthSaved.iteration_saved
