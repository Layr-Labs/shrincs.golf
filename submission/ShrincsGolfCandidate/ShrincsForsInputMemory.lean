import ShrincsGolfCandidate.ShrincsForsReturnAddress
import ShrincsGolfCandidate.ShrincsForsAuthInputMemory

/-! FORS recovery preserves every loaded verifier input word. -/
namespace ShrincsGolfCandidate.ShrincsForsInputMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthInputMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem leaf_frame_writes : stackWrites (ShrincsForsLeafHelper.frame.res).st.mem = true := by
  shrincs_eval

theorem leaf_frame_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsLeafHelper.frame.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (leaf_frame_writes) s addr ha

private theorem leaf_return_writes : stackWrites (ShrincsVerifyHashReturn.returnNode.res).st.mem = true := by
  shrincs_eval

theorem leaf_return_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsVerifyHashReturn.returnNode.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (leaf_return_writes) s addr ha

private theorem leaf_call_writes (i : Fin 10) : stackWrites (ShrincsForsLeafCall.result i).st.mem = true := by
  fin_cases i <;> shrincs_eval

theorem leaf_call_input (s : MachineState) (i : Fin 10) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsLeafCall.result i).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (leaf_call_writes i) s addr ha

private theorem auth_call_writes : stackWrites (ShrincsForsAuthEntry.callAuth.res).st.mem = true := by
  shrincs_eval

theorem auth_call_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsAuthEntry.callAuth.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (auth_call_writes) s addr ha

private theorem auth_setup_writes : stackWrites (ShrincsForsAuthSetup.setup.res).st.mem = true := by
  shrincs_eval

theorem auth_setup_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsAuthSetup.setup.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (auth_setup_writes) s addr ha

private theorem epilogue_writes : stackWrites (ShrincsForsAuthExit.epilogue.res).st.mem = true := by
  shrincs_eval

theorem epilogue_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsAuthExit.epilogue.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (epilogue_writes) s addr ha

private theorem roots_frame_writes : stackWrites (ShrincsForsRootsHelper.frame.res).st.mem = true := by
  shrincs_eval

theorem roots_frame_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsRootsHelper.frame.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (roots_frame_writes) s addr ha

private theorem roots_return_writes : stackWrites (ShrincsForsRootsReturn.returnNode.res).st.mem = true := by
  shrincs_eval

theorem roots_return_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsRootsReturn.returnNode.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (roots_return_writes) s addr ha

private theorem roots_call_writes : stackWrites (ShrincsForsRootsCall.callRoots.res).st.mem = true := by
  shrincs_eval

theorem roots_call_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsRootsCall.callRoots.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (roots_call_writes) s addr ha

private theorem prepare_writes : stackWrites (ShrincsVerifyEntry.prepare.res).st.mem = true := by
  shrincs_eval

theorem prepare_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsVerifyEntry.prepare.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (prepare_writes) s addr ha

private theorem decode_writes : stackWrites (ShrincsVerifyDigest.decodeDigest.res).st.mem = true := by
  shrincs_eval

theorem decode_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsVerifyDigest.decodeDigest.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (decode_writes) s addr ha

private theorem setup_writes : stackWrites (ShrincsForsLoopSetup.setup.res).st.mem = true := by
  shrincs_eval

theorem setup_input (s : MachineState) (addr : Word) (ha : addr.toNat < 6000) :
    ((ShrincsForsLoopSetup.setup.res).toState s).getMem addr = s.getMem addr :=
  preserves_input _ (setup_writes) s addr ha

private theorem write_answer (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((((s.setMem 16775608#64 (a.extractLsb' 0 64)).setMem 16775616#64
      (a.extractLsb' 64 64)).setMem 16775624#64 (a.extractLsb' 128 64)).setMem
      16775632#64 (a.extractLsb' 192 64)).getMem addr = s.getMem addr := by
  have ne (v : Word) (hv : 6000 ≤ v.toNat) : addr ≠ v := by
    intro he
    rw [he] at ha
    omega
  simp only [MachineState.getMem_setMem_ne (ne 16775632#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775624#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775616#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16775608#64 (by decide))]

theorem leaf_returned_input (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsForsLeafHelperReturn.returned s a).getMem addr = s.getMem addr :=
  (leaf_return_input _ addr ha).trans ((write_answer _ a addr ha).trans (leaf_frame_input s addr ha))

theorem tree_input (hash : Hash) (s : MachineState) (i : Fin 10) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsForsTreeAdvance.returned hash s i).getMem addr = s.getMem addr :=
  (epilogue_input _ addr ha).trans ((walk_input hash 13 _ addr ha).trans
    ((auth_setup_input _ addr ha).trans ((auth_call_input _ addr ha).trans
    ((leaf_returned_input _ _ addr ha).trans (leaf_call_input s i addr ha)))))

private theorem advance_memory (s : MachineState) (addr : Word) :
    (ShrincsForsStoreAdvance.advanced s).getMem addr =
      (ShrincsForsStoreAdvance.stored s).getMem addr := rfl

theorem next_input (hash : Hash) (s : MachineState) (i : Fin 10)
    (hp : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*i.val))
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsForsTreeAdvance.next hash s i).getMem addr = s.getMem addr := by
  have hr := (ShrincsForsTreeAdvance.returned_pointer hash s i).trans hp
  have ne (v : Word) (hv : 6000 ≤ v.toNat) : addr ≠ v := by
    intro he
    rw [he] at ha
    omega
  have h := ShrincsForsStoreAdvance.stored_other (ShrincsForsTreeAdvance.returned hash s i)
    addr (by rw [hr]; apply ne; fin_cases i <;> decide)
      (by rw [hr]; apply ne; fin_cases i <;> decide)
  unfold ShrincsForsTreeAdvance.next
  rw [advance_memory]
  exact h.trans (tree_input hash s i addr ha)

theorem loop_input (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : ShrincsForsLoopInvariant.Invariant i s) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsForsLoopExecution.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 10
    · simp only [ShrincsForsLoopExecution.run, dif_pos hi]
      exact (ih (i+1) _ (ShrincsForsLoopInvariant.next_invariant hash s ⟨i, hi⟩ hs)).trans
        (next_input hash s ⟨i, hi⟩ hs.rootPointer addr ha)
    · simp only [ShrincsForsLoopExecution.run, dif_neg hi]

theorem roots_returned_input (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsForsRootsReturn.returned s a).getMem addr = s.getMem addr :=
  (roots_return_input _ addr ha).trans ((write_answer _ a addr ha).trans (roots_frame_input s addr ha))

theorem result_input (hash : Hash) (s : MachineState)
    (hs : ShrincsForsLoopInvariant.Invariant 0 s) (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsForsExecution.result hash s).getMem addr = s.getMem addr :=
  (roots_returned_input _ _ addr ha).trans ((roots_call_input _ addr ha).trans
    (loop_input hash 10 0 s hs addr ha))

theorem digest_input (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000) :
    (ShrincsVerifyDigest.afterDigest s a).getMem addr = s.getMem addr := by
  have ne (v : Word) (hv : 6000 ≤ v.toNat) : addr ≠ v := by
    intro he
    rw [he] at ha
    omega
  change ((((ShrincsVerifyEntry.prepare.res.toState s).setMem 16776304#64
    (a.extractLsb' 0 64)).setMem 16776312#64 (a.extractLsb' 64 64)).setMem
    16776320#64 (a.extractLsb' 128 64) |>.setMem
    16776328#64 (a.extractLsb' 192 64)).getMem addr = _
  simpa only [MachineState.getMem_setMem_ne (ne 16776328#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16776320#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16776312#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 16776304#64 (by decide))] using prepare_input s addr ha

theorem loop_start_input (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsForsLoopSetup.loopStart hash message pk sig).getMem addr =
      (ShrincsLoadedInputs.loaded message pk sig).getMem addr :=
  (setup_input _ addr ha).trans ((decode_input _ addr ha).trans (digest_input _ _ addr ha))

theorem result_loaded_input (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776)
    (addr : Word) (ha : addr.toNat < 6000) :
    (ShrincsForsExecution.result hash (ShrincsVerifyBody.forsStart hash message pk sig)).getMem addr =
      (ShrincsLoadedInputs.loaded message pk sig).getMem addr :=
  (result_input hash _ (ShrincsForsLoopSetup.setup_invariant _) addr ha).trans
    (loop_start_input hash message pk sig addr ha)

end ShrincsGolfCandidate.ShrincsForsInputMemory
#print axioms ShrincsGolfCandidate.ShrincsForsInputMemory.result_loaded_input
