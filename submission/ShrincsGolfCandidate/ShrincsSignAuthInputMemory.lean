import ShrincsGolfCandidate.ShrincsForsAuthInputMemory
import ShrincsGolfCandidate.ShrincsSignAuthRoutine

/-! Authentication iterations preserve the input buffer containing sibling nodes. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthInputMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthSelect ShrincsSignAuthHashReturn ShrincsSignAuthIteration
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open ShrincsForsAuthInputMemory (stackWrites preserves_input)

private theorem even_writes : stackWrites ShrincsSignAuthPayload.evenPayload.res.st.mem = true := by
  shrincs_eval
private theorem odd_writes : stackWrites ShrincsSignAuthPayload.oddPayload.res.st.mem = true := by
  shrincs_eval
private theorem frame_writes : stackWrites ShrincsSignAuthHashFrame.hashFrame.res.st.mem = true := by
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
  change ((((ShrincsSignAuthHashFrame.hashFrame.res.toState s).setMem 16775160#64
    (answer.extractLsb' 0 64)).setMem 16775168#64 (answer.extractLsb' 64 64)).setMem
    16775176#64 (answer.extractLsb' 128 64) |>.setMem
    16775184#64 (answer.extractLsb' 192 64)).getMem addr = _
  simpa only [MachineState.getMem_setMem_ne (ne 16775184#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775176#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775168#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775160#64 (by decide))] using h

theorem iteration_input (s : MachineState) (answer : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) : (afterIteration s answer).getMem addr = s.getMem addr := by
  have hc (t : MachineState) :
      (ShrincsSignAuthControl.advance.res.toState t).getMem addr = t.getMem addr := rfl
  unfold afterIteration
  rw [hc]
  unfold returned
  rw [preserves_input _ return_writes _ addr ha, hash_input _ answer addr ha,
    selected_input s addr ha]

theorem walk_input (hash : Hash) (n : Nat) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    (evalWithAnswerFn hash (ShrincsSignAuthCost.walk n s)).state.getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [ShrincsSignAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [ih, iteration_input _ _ addr ha]

end ShrincsGolfCandidate.ShrincsSignAuthInputMemory
#print axioms ShrincsGolfCandidate.ShrincsSignAuthInputMemory.selected_input

#print axioms ShrincsGolfCandidate.ShrincsSignAuthInputMemory.walk_input
