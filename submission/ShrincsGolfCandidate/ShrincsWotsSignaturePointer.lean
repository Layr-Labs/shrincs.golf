import ShrincsGolfCandidate.ShrincsXmssAuthExecution

/-! The signature pointer survives WOTS recovery and endpoint compression. -/
namespace ShrincsGolfCandidate.ShrincsWotsSignaturePointer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsOuterInvariant ShrincsWotsOuterLoop
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem endpoint_pointer (s : MachineState) (i : Fin 35) :
    ((ShrincsWotsEndpoint.result i).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases i <;> rfl

private theorem branch_pointer (s : MachineState) (d : Fin 16) :
    (ShrincsWotsChainExecution.branchState s d).getReg .x27 = s.getReg .x27 := by
  fin_cases d <;> rfl

theorem iteration_pointer (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (ShrincsWotsIteration.next hash s i hd).getReg .x27 = s.getReg .x27 := by
  rw [ShrincsWotsIteration.next, endpoint_pointer]
  rw [ShrincsWotsIteration.trace,
    ShrincsWotsChainPreserved.body_preserved hash _ _ .x27 (by decide), branch_pointer]
  exact (ShrincsWotsChainLoad.parameters s i).2.2.2.2

theorem loop_pointer (hash : Hash) (n i : Nat) (s : MachineState) (hs : Invariant i s) :
    (run hash n i s hs).state.getReg .x27 = s.getReg .x27 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 35
    · simp only [run, dif_pos hi]
      exact (ih (i+1) _ (next_invariant hash s ⟨i, hi⟩ hs)).trans
        (iteration_pointer hash s ⟨i, hi⟩ (hs.digits ⟨i, hi⟩))
    · simp only [run, dif_neg hi]

theorem compressed_pointer (s : MachineState) (a : BitVec 256) :
    (ShrincsWotsCompressExecution.returned s a).getReg .x27 = s.getReg .x27 := rfl

theorem first_pointer (hash : Hash) (s : MachineState) :
    (ShrincsWotsCompressExecution.firstResult hash s).getReg .x27 = 2480 := by
  rw [ShrincsWotsCompressExecution.firstResult, compressed_pointer]
  rw [ShrincsWotsFirstLayerChains.trace, loop_pointer]
  rfl

theorem first_stack (hash : Hash) (s : MachineState) :
    (ShrincsWotsCompressExecution.firstResult hash s).getReg .x2 = 16776288 :=
  ShrincsWotsCompressReturn.return_stack _ _

end ShrincsGolfCandidate.ShrincsWotsSignaturePointer
#print axioms ShrincsGolfCandidate.ShrincsWotsSignaturePointer.first_pointer
