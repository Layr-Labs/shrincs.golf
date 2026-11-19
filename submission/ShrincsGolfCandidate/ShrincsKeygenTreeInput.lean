import ShrincsGolfCandidate.ShrincsKeygenTreeCaller
import ShrincsGolfCandidate.ShrincsKeygenProtectedMemory

/-! The full key-generation tree preserves the input seed. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTreeInput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack)
open ShrincsKeygenMemoryRegions (preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem frame_input (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 1024) :
    ((ShrincsKeygenPairHelper.frame height).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 1024) _ _ s addr ha
  fin_cases height <;> shrincs_eval

theorem return_input (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 1024) :
    ((ShrincsKeygenPairHelper.returnNode height).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 1024) _ _ s addr ha
  fin_cases height <;> shrincs_eval

theorem call_input (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 1024) :
    ((ShrincsKeygenPairCall.result height).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 1024) _ _ s addr ha
  fin_cases height <;> shrincs_eval

private theorem hash_input (height : Fin 9) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 1024)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack height-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : 1024 ≤ w.toNat) : addr ≠ w := by
    intro he
    subst addr
    omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ BitVec.ofNat 64 (stack height-680) := ne _ (by fin_cases height <;> decide)
  have h1 : addr ≠ BitVec.ofNat 64 (stack height-680) + 8 := ne _ (by fin_cases height <;> decide)
  have h2 : addr ≠ BitVec.ofNat 64 (stack height-680) + 8 + 8 := ne _ (by fin_cases height <;> decide)
  have h3 : addr ≠ BitVec.ofNat 64 (stack height-680) + 8 + 8 + 8 := ne _ (by fin_cases height <;> decide)
  simp only [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem helper_input (height : Fin 9) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 1024) :
    (ShrincsKeygenPairHelper.returned height s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsKeygenPairHelper.frame height).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack height-680) := by fin_cases height <;> rfl
  exact (return_input height _ addr ha).trans
    ((hash_input height _ a addr ha hout).trans (frame_input height s addr ha))

theorem hashed_input (hash : Hash) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 1024) :
    (ShrincsKeygenPairExecution.hashed hash height s).getMem addr = s.getMem addr :=
  (helper_input height _ _ addr ha).trans (call_input height s addr ha)

theorem result_input (hash : Hash) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 1024) :
    (ShrincsKeygenPairExecution.result hash height s).getMem addr = s.getMem addr :=
  (ShrincsKeygenLeafMemory.epilogue _ addr).trans (hashed_input hash height s addr ha)

theorem descent_input (height : Fin 9) (s : MachineState) (addr : Word) (ha : addr.toNat < 1024) :
    ((ShrincsKeygenDescent.left height).toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 1024) _ _ s addr ha
  fin_cases height <;> shrincs_eval

theorem tree_input (hash : Hash) (n : Nat) (s : MachineState) (addr : Word) (ha : addr.toNat < 1024) :
    (ShrincsKeygenTreeCaller.run hash n s).getMem addr = s.getMem addr := by
  induction n generalizing s with
  | zero => exact ShrincsKeygenProtectedMemory.input_memory hash s addr ha
  | succ n ih =>
    by_cases hn : n < 9
    · rw [ShrincsKeygenTreeCaller.run, dif_pos hn]
      exact (result_input hash ⟨n, hn⟩ _ addr ha).trans
        ((ih _).trans ((ShrincsKeygenRightCall.memory_preserved _ ⟨n, hn⟩ addr).trans
          ((ih _).trans (descent_input ⟨n, hn⟩ s addr ha))))
    · rw [ShrincsKeygenTreeCaller.run, dif_neg hn]

theorem entry_input (s : MachineState) (addr : Word) (ha : addr.toNat < 1024) :
    (ShrincsKeygenEntry.setup.res.toState s).getMem addr = s.getMem addr := by
  apply preserves (fun n => n < 1024) _ _ s addr ha
  shrincs_eval

end ShrincsGolfCandidate.ShrincsKeygenTreeInput
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeInput.tree_input
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeInput.entry_input
