import ShrincsGolfCandidate.ShrincsForsInputMemory

/-! Completed FORS roots survive subsequent leaf and authentication computations. -/
namespace ShrincsGolfCandidate.ShrincsForsRootMemory
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def writesBelow (ws : SymMem) : Bool := ws.all fun p =>
  match p.1.base with
  | none => decide (p.1.off.toNat < 16776424)
  | some _ => false

theorem preserves (r : Result) (hw : writesBelow r.st.mem = true)
    (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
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

private theorem leaf_frame_writes : writesBelow ShrincsForsLeafHelper.frame.res.st.mem = true := by
  shrincs_eval

theorem leaf_frame (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsLeafHelper.frame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ leaf_frame_writes s addr ha

private theorem leaf_return_writes : writesBelow ShrincsVerifyHashReturn.returnNode.res.st.mem = true := by
  shrincs_eval

theorem leaf_return (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsVerifyHashReturn.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ leaf_return_writes s addr ha

private theorem auth_call_writes : writesBelow ShrincsForsAuthEntry.callAuth.res.st.mem = true := by
  shrincs_eval

theorem auth_call (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthEntry.callAuth.res.toState s).getMem addr = s.getMem addr :=
  preserves _ auth_call_writes s addr ha

private theorem auth_setup_writes : writesBelow ShrincsForsAuthSetup.setup.res.st.mem = true := by
  shrincs_eval

theorem auth_setup (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthSetup.setup.res.toState s).getMem addr = s.getMem addr :=
  preserves _ auth_setup_writes s addr ha

private theorem even_payload_writes : writesBelow ShrincsForsAuthPayload.evenPayload.res.st.mem = true := by
  shrincs_eval

theorem even_payload (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthPayload.evenPayload.res.toState s).getMem addr = s.getMem addr :=
  preserves _ even_payload_writes s addr ha

private theorem odd_payload_writes : writesBelow ShrincsForsAuthPayload.oddPayload.res.st.mem = true := by
  shrincs_eval

theorem odd_payload (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthPayload.oddPayload.res.toState s).getMem addr = s.getMem addr :=
  preserves _ odd_payload_writes s addr ha

private theorem auth_frame_writes : writesBelow ShrincsForsAuthHashFrame.hashFrame.res.st.mem = true := by
  shrincs_eval

theorem auth_frame (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthHashFrame.hashFrame.res.toState s).getMem addr = s.getMem addr :=
  preserves _ auth_frame_writes s addr ha

private theorem auth_return_writes : writesBelow ShrincsForsAuthHashReturn.returnNode.res.st.mem = true := by
  shrincs_eval

theorem auth_return (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthHashReturn.returnNode.res.toState s).getMem addr = s.getMem addr :=
  preserves _ auth_return_writes s addr ha

private theorem epilogue_writes : writesBelow ShrincsForsAuthExit.epilogue.res.st.mem = true := by
  shrincs_eval

theorem epilogue (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthExit.epilogue.res.toState s).getMem addr = s.getMem addr :=
  preserves _ epilogue_writes s addr ha

private theorem leaf_call_writes (i : Fin 8) :
    writesBelow (ShrincsForsLeafCall.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem leaf_call (s : MachineState) (i : Fin 8) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsLeafExecution.called s i).getMem addr = s.getMem addr :=
  preserves _ (leaf_call_writes i) s addr ha

private theorem ne_lower (addr value : Word) (ha : 16776424 ≤ addr.toNat)
    (hv : value.toNat < 16776424) : addr ≠ value := by
  intro he
  rw [he] at ha
  omega

theorem leaf_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsLeafHelperReturn.afterHash s a).getMem addr = s.getMem addr := by
  change ((((ShrincsForsLeafHelper.frame.res.toState s).setMem 16775608#64
    (a.extractLsb' 0 64)).setMem 16775616#64 (a.extractLsb' 64 64)).setMem
    16775624#64 (a.extractLsb' 128 64) |>.setMem
    16775632#64 (a.extractLsb' 192 64)).getMem addr = _
  simp only [MachineState.getMem_setMem_ne (ne_lower addr 16775632#64 ha (by decide)),
    MachineState.getMem_setMem_ne (ne_lower addr 16775624#64 ha (by decide)),
    MachineState.getMem_setMem_ne (ne_lower addr 16775616#64 ha (by decide)),
    MachineState.getMem_setMem_ne (ne_lower addr 16775608#64 ha (by decide))]
  exact leaf_frame s addr ha

theorem auth_hash (s : MachineState) (a : BitVec 256) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthHashReturn.afterHash s a).getMem addr = s.getMem addr := by
  change ((((ShrincsForsAuthHashFrame.hashFrame.res.toState s).setMem 16775320#64
    (a.extractLsb' 0 64)).setMem 16775328#64 (a.extractLsb' 64 64)).setMem
    16775336#64 (a.extractLsb' 128 64) |>.setMem
    16775344#64 (a.extractLsb' 192 64)).getMem addr = _
  simp only [MachineState.getMem_setMem_ne (ne_lower addr 16775344#64 ha (by decide)),
    MachineState.getMem_setMem_ne (ne_lower addr 16775336#64 ha (by decide)),
    MachineState.getMem_setMem_ne (ne_lower addr 16775328#64 ha (by decide)),
    MachineState.getMem_setMem_ne (ne_lower addr 16775320#64 ha (by decide))]
  exact auth_frame s addr ha

theorem selected (s : MachineState) (addr : Word) (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthSelect.selected s).getMem addr = s.getMem addr := by
  unfold ShrincsForsAuthSelect.selected
  split
  · exact even_payload s addr ha
  · exact odd_payload s addr ha

theorem iteration (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsAuthIteration.afterIteration s a).getMem addr = s.getMem addr := by
  have hc (t : MachineState) :
      (ShrincsForsAuthControl.advance.res.toState t).getMem addr = t.getMem addr := rfl
  rw [ShrincsForsAuthIteration.afterIteration, hc]
  exact (auth_return _ addr ha).trans ((auth_hash _ a addr ha).trans (selected s addr ha))

theorem walk (hash : Hash) (n : Nat) (s : MachineState) (addr : Word)
    (ha : 16776424 ≤ addr.toNat) :
    (evalWithAnswerFn hash (ShrincsForsAuthCost.walk n s)).state.getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [ShrincsForsAuthCost.walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact (ih _).trans (iteration s _ addr ha)

theorem tree (hash : Hash) (s : MachineState) (i : Fin 8) (addr : Word)
    (ha : 16776424 ≤ addr.toNat) :
    (ShrincsForsTreeAdvance.returned hash s i).getMem addr = s.getMem addr :=
  (epilogue _ addr ha).trans ((walk hash 16 _ addr ha).trans
    ((auth_setup _ addr ha).trans ((auth_call _ addr ha).trans
      ((leaf_return _ addr ha).trans ((leaf_hash _ _ addr ha).trans (leaf_call s i addr ha))))))

theorem next_other (hash : Hash) (s : MachineState) (i : Fin 8) (addr : Word)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val))
    (ha : 16776424 ≤ addr.toNat)
    (h0 : addr ≠ BitVec.ofNat 64 (16776424+16*i.val))
    (h1 : addr ≠ BitVec.ofNat 64 (16776432+16*i.val)) :
    (ShrincsForsTreeAdvance.next hash s i).getMem addr = s.getMem addr := by
  have hr := (ShrincsForsTreeAdvance.returned_pointer hash s i).trans hp
  have hsub : BitVec.ofNat 64 (16776431+16*i.val)-7 = BitVec.ofNat 64 (16776424+16*i.val) := by
    fin_cases i <;> rfl
  have hadd : BitVec.ofNat 64 (16776431+16*i.val)-7+8 = BitVec.ofNat 64 (16776432+16*i.val) := by
    fin_cases i <;> rfl
  have hs := ShrincsForsStoreAdvance.stored_other (ShrincsForsTreeAdvance.returned hash s i)
    addr (by rw [hr, hsub]; exact h0) (by rw [hr, hadd]; exact h1)
  have ht := tree hash s i addr ha
  have hadv : ∀ t : MachineState, (ShrincsForsStoreAdvance.advanced t).getMem addr =
      (ShrincsForsStoreAdvance.stored t).getMem addr := fun _ => rfl
  rw [show ShrincsForsTreeAdvance.next hash s i =
    ShrincsForsStoreAdvance.advanced (ShrincsForsTreeAdvance.returned hash s i) from rfl, hadv]
  exact hs.trans ht

end ShrincsGolfCandidate.ShrincsForsRootMemory
#print axioms ShrincsGolfCandidate.ShrincsForsRootMemory.next_other
