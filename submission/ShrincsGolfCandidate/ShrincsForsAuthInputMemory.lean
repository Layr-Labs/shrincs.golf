import ShrincsGolfCandidate.ShrincsForsAuthParameters

/-! Authentication iterations preserve the input buffer containing sibling nodes. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthInputMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSelect ShrincsForsAuthHashReturn ShrincsForsAuthIteration
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def stackWrites (ws : SymMem) : Bool := ws.all fun p =>
  match p.1.base with
  | none => decide (6000 ≤ p.1.off.toNat)
  | some _ => false

theorem preserves_input (r : Result) (hw : stackWrites r.st.mem = true)
    (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (r.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have h := List.all_eq_true.mp hw p hp
  cases hb : p.1.base with
  | none =>
    simp only [hb, decide_eq_true_eq] at h
    have he : addr = p.1.off := by simpa only [Addr.eval, hb] using heq
    rw [he] at ha
    omega
  | some b => simp [hb] at h

private theorem even_writes : stackWrites ShrincsForsAuthPayload.evenPayload.res.st.mem = true := by
  shrincs_eval
private theorem odd_writes : stackWrites ShrincsForsAuthPayload.oddPayload.res.st.mem = true := by
  shrincs_eval
private theorem frame_writes : stackWrites ShrincsForsAuthHashFrame.hashFrame.res.st.mem = true := by
  shrincs_eval
private theorem return_writes : stackWrites returnNode.res.st.mem = true := by
  shrincs_eval

theorem selected_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    (selected s).getMem addr = s.getMem addr := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]
    exact preserves_input _ even_writes s addr ha
  · rw [selected, if_neg hb]
    exact preserves_input _ odd_writes s addr ha

theorem hash_input (s : MachineState) (answer : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) : (afterHash s answer).getMem addr = s.getMem addr := by
  have h := preserves_input _ frame_writes s addr ha
  have ne (v : Word) (hv : 6000 ≤ v.toNat) : addr ≠ v := by
    intro he
    rw [he] at ha
    omega
  change ((((ShrincsForsAuthHashFrame.hashFrame.res.toState s).setMem 16775320#64
    (answer.extractLsb' 0 64)).setMem 16775328#64 (answer.extractLsb' 64 64)).setMem
    16775336#64 (answer.extractLsb' 128 64) |>.setMem
    16775344#64 (answer.extractLsb' 192 64)).getMem addr = _
  simpa only [MachineState.getMem_setMem_ne (ne 16775344#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775336#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775328#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775320#64 (by decide))] using h

theorem iteration_input (s : MachineState) (answer : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) : (afterIteration s answer).getMem addr = s.getMem addr := by
  have hc (t : MachineState) :
      (ShrincsForsAuthControl.advance.res.toState t).getMem addr = t.getMem addr := rfl
  unfold afterIteration
  rw [hc]
  unfold returned
  rw [preserves_input _ return_writes _ addr ha, hash_input _ answer addr ha,
    selected_input s addr ha]

theorem walk_input (hash : Hash) (n : Nat) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (evalWithAnswerFn hash (ShrincsForsAuthCost.walk n s)).state.getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [ShrincsForsAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [ih, iteration_input _ _ addr ha]

end ShrincsGolfCandidate.ShrincsForsAuthInputMemory
#print axioms ShrincsGolfCandidate.ShrincsForsAuthInputMemory.selected_input

#print axioms ShrincsGolfCandidate.ShrincsForsAuthInputMemory.walk_input
