import ShrincsGolfCandidate.ShrincsSignXmssAuthCaller
import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames

/-! Authentication walks preserve memory in the signing caller's stack frame. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthHighMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenMemoryFrames (preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem selected (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthSelect.selected s).getMem addr = s.getMem addr := by
  unfold ShrincsSignAuthSelect.selected
  split
  · exact preserves 16776128 _ (by shrincs_eval) s addr ha
  · exact preserves 16776128 _ (by shrincs_eval) s addr ha

theorem frame (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthHashFrame.hashFrame.res.toState s).getMem addr = s.getMem addr :=
  preserves 16776128 _ (by shrincs_eval) s addr ha

theorem return_memory (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthHashReturn.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves 16776128 _ (by shrincs_eval) s addr ha

theorem hash_memory (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : 16776128 ≤ addr.toNat) (hout : s.getReg .x12 = 16775160) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : w.toNat < 16776128) : addr ≠ w := by
    intro he; subst addr; omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ (16775160 : Word) := ne _ (by decide)
  have h1 : addr ≠ (16775160 : Word)+8 := ne _ (by decide)
  have h2 : addr ≠ (16775160 : Word)+8+8 := ne _ (by decide)
  have h3 : addr ≠ (16775160 : Word)+8+8+8 := ne _ (by decide)
  simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, h0,h1,h2,h3,if_false]

theorem after_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthHashReturn.afterHash s a).getMem addr = s.getMem addr :=
  (hash_memory (ShrincsSignAuthHashFrame.hashFrame.res.toState s) a addr ha rfl).trans (frame s addr ha)

theorem returned (s : MachineState) (a : BitVec 256) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthHashReturn.returned s a).getMem addr = s.getMem addr :=
  (return_memory (ShrincsSignAuthHashReturn.afterHash s a) addr ha).trans (after_hash s a addr ha)

theorem advance (s : MachineState) (addr : Word) :
    (ShrincsSignAuthControl.advance.res.toState s).getMem addr = s.getMem addr := rfl

theorem iteration (s : MachineState) (a : BitVec 256) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthIteration.afterIteration s a).getMem addr = s.getMem addr := by
  unfold ShrincsSignAuthIteration.afterIteration
  rw [advance, returned, selected] <;> exact ha

theorem walk (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (evalWithAnswerFn hash (ShrincsSignAuthCost.walk n s)).state.getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => simp only [ShrincsSignAuthCost.walk, evalWithAnswerFn_pure]
  | succ n ih =>
    simp only [ShrincsSignAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact (ih _).trans (iteration s _ addr ha)

theorem setup (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignXmssAuthSetup.setup.res.toState s).getMem addr = s.getMem addr :=
  preserves 16776128 _ (by shrincs_eval) s addr ha

theorem epilogue (s : MachineState) (addr : Word) :
    (ShrincsSignAuthExit.epilogue.res.toState s).getMem addr = s.getMem addr := rfl

theorem caller (hash : Hash) (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignAuthExit.epilogue.res.toState (ShrincsSignXmssAuthCaller.completed hash s)).getMem addr =
      s.getMem addr := by
  rw [epilogue]
  exact (walk hash 9 (ShrincsSignXmssAuthSetup.setup.res.toState s) addr ha).trans (setup s addr ha)

end ShrincsGolfCandidate.ShrincsSignAuthHighMemory
#print axioms ShrincsGolfCandidate.ShrincsSignAuthHighMemory.caller
