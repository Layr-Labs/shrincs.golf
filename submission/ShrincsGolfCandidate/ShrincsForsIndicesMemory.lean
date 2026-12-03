import ShrincsGolfCandidate.ShrincsForsInputMemory
import ShrincsGolfCandidate.ShrincsForsParsing

/-! The eight decoded FORS indices survive every tree-recovery iteration. -/
namespace ShrincsGolfCandidate.ShrincsForsIndicesMemory
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def addr (j : Fin 5) : Word := BitVec.ofNat 64 (16776304+8*j.val)
def Preserved (s t : MachineState) : Prop := ∀ j : Fin 5, t.getMem (addr j) = s.getMem (addr j)

private theorem of_read (res : Result) (s : MachineState)
    (h : ∀ j : Fin 5, readMem {} ⟨none, addr j⟩ res.st.mem = some (.ld (.c (addr j)), [])) :
    Preserved s (res.toState s) := by
  intro j
  exact Result.toState_getMem_of_read res s (h j) (by simp [Oblig.all])

theorem leaf_call (s : MachineState) (i : Fin 8) :
    Preserved s (ShrincsForsLeafExecution.called s i) := by
  apply of_read
  intro j
  fin_cases i <;> fin_cases j <;> rfl

theorem leaf_frame (s : MachineState) :
    Preserved s (ShrincsForsLeafHelper.frame.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem leaf_return (s : MachineState) :
    Preserved s (ShrincsVerifyHashReturn.returnNode.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem leaf_hash (s : MachineState) (a : BitVec 256) :
    Preserved s (ShrincsForsLeafHelperReturn.afterHash s a) := by
  intro j
  have h := leaf_frame s j
  change ((((ShrincsForsLeafHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem (addr j) = _
  fin_cases j <;>
    simpa (disch := decide) only [addr, MachineState.getMem_setMem_ne] using h

theorem auth_call (s : MachineState) :
    Preserved s (ShrincsForsAuthEntry.callAuth.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem auth_setup (s : MachineState) :
    Preserved s (ShrincsForsAuthSetup.setup.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem even_payload (s : MachineState) :
    Preserved s (ShrincsForsAuthPayload.evenPayload.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem odd_payload (s : MachineState) :
    Preserved s (ShrincsForsAuthPayload.oddPayload.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem selected (s : MachineState) :
    Preserved s (ShrincsForsAuthSelect.selected s) := by
  unfold ShrincsForsAuthSelect.selected
  split
  · exact even_payload s
  · exact odd_payload s

theorem auth_frame (s : MachineState) :
    Preserved s (ShrincsForsAuthHashFrame.hashFrame.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem auth_return (s : MachineState) :
    Preserved s (ShrincsForsAuthHashReturn.returnNode.res.toState s) := by
  apply of_read
  intro j
  fin_cases j <;> rfl

theorem auth_hash (s : MachineState) (a : BitVec 256) :
    Preserved s (ShrincsForsAuthHashReturn.afterHash s a) := by
  intro j
  have h := auth_frame s j
  change ((((ShrincsForsAuthHashFrame.hashFrame.res.toState s).setMem 16775320#64
    (a.extractLsb' 0 64)).setMem 16775328#64 (a.extractLsb' 64 64)).setMem
    16775336#64 (a.extractLsb' 128 64) |>.setMem
    16775344#64 (a.extractLsb' 192 64)).getMem (addr j) = _
  fin_cases j <;>
    simpa (disch := decide) only [addr, MachineState.getMem_setMem_ne] using h

theorem auth_iteration (s : MachineState) (a : BitVec 256) :
    Preserved s (ShrincsForsAuthIteration.afterIteration s a) := by
  intro j
  have ha (t : MachineState) :
      (ShrincsForsAuthControl.advance.res.toState t).getMem (addr j) = t.getMem (addr j) := rfl
  rw [ShrincsForsAuthIteration.afterIteration, ha]
  exact (auth_return _ j).trans ((auth_hash _ a j).trans (selected s j))

theorem walk (hash : Hash) (n : Nat) (s : MachineState) :
    Preserved s (evalWithAnswerFn hash (ShrincsForsAuthCost.walk n s)).state := by
  induction n generalizing s with
  | zero => intro j; rfl
  | succ n ih =>
      simp only [ShrincsForsAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      intro j
      exact (ih _ j).trans (auth_iteration s _ j)

theorem epilogue (s : MachineState) :
    Preserved s (ShrincsForsAuthExit.epilogue.res.toState s) := by
  intro j
  rfl

theorem tree (hash : Hash) (s : MachineState) (i : Fin 8) :
    Preserved s (ShrincsForsTreeAdvance.returned hash s i) := by
  intro j
  exact (epilogue _ j).trans ((walk hash 16 _ j).trans
    ((auth_setup _ j).trans ((auth_call _ j).trans
      ((leaf_return _ j).trans ((leaf_hash _ _ j).trans (leaf_call s i j))))))

theorem next (hash : Hash) (s : MachineState) (i : Fin 8)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val)) :
    Preserved s (ShrincsForsTreeAdvance.next hash s i) := by
  intro j
  have hr := (ShrincsForsTreeAdvance.returned_pointer hash s i).trans hp
  have hs := ShrincsForsStoreAdvance.stored_other (ShrincsForsTreeAdvance.returned hash s i)
    (addr j) (by rw [hr]; fin_cases i <;> fin_cases j <;> decide)
      (by rw [hr]; fin_cases i <;> fin_cases j <;> decide)
  have ht := tree hash s i j
  have ha : ∀ t : MachineState, (ShrincsForsStoreAdvance.advanced t).getMem (addr j) =
      (ShrincsForsStoreAdvance.stored t).getMem (addr j) := fun _ => rfl
  rw [show ShrincsForsTreeAdvance.next hash s i =
    ShrincsForsStoreAdvance.advanced (ShrincsForsTreeAdvance.returned hash s i) from rfl, ha]
  exact hs.trans ht

theorem loop (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsForsLoopInvariant.Invariant i s) :
    Preserved s (ShrincsForsLoopExecution.run hash n i s).state := by
  induction n generalizing i s with
  | zero => intro j; rfl
  | succ n ih =>
      by_cases hi : i < 8
      · simp only [ShrincsForsLoopExecution.run, dif_pos hi]
        intro j
        exact (ih (i+1) _ (ShrincsForsLoopInvariant.next_invariant hash s ⟨i, hi⟩ hs) j).trans
          (next hash s ⟨i, hi⟩ hs.rootPointer j)
      · simp only [ShrincsForsLoopExecution.run, dif_neg hi]
        intro j
        rfl

theorem setup (s : MachineState) :
    Preserved s (ShrincsForsLoopSetup.setup.res.toState s) := by
  intro j
  rfl

theorem word32_at (s : MachineState) (i : Fin 8) :
    s.getWord32 (BitVec.ofNat 64 (16776304+4*i.val)) =
      (s.getMem (addr ⟨i.val/2, by have := i.isLt; omega⟩)).extractLsb' (32*(i.val%2)) 32 := by
  fin_cases i <;> rfl

theorem word32_preserved (s t : MachineState) (h : Preserved s t) (i : Fin 8) :
    t.getWord32 (BitVec.ofNat 64 (16776304+4*i.val)) =
      s.getWord32 (BitVec.ofNat 64 (16776304+4*i.val)) := by
  rw [word32_at, word32_at, h]

theorem globalIndex_preserved (s t : MachineState) (h : Preserved s t) (i : Fin 8) :
    ShrincsForsLeafCall.globalIndex t i = ShrincsForsLeafCall.globalIndex s i := by
  unfold ShrincsForsLeafCall.globalIndex
  rw [word32_preserved s t h]

end ShrincsGolfCandidate.ShrincsForsIndicesMemory
#print axioms ShrincsGolfCandidate.ShrincsForsIndicesMemory.loop
#print axioms ShrincsGolfCandidate.ShrincsForsIndicesMemory.globalIndex_preserved
