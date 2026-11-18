import ShrincsGolfCandidate.ShrincsKeygenPairExecution

/-! Internal-node hashing preserves its saved registers and ancestor frames. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenPairHelper (stack)
open ShrincsKeygenMemoryFrames (writesBelow preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem frame_saved (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat) :
    ((ShrincsKeygenPairHelper.frame height).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack height+648) _ _ s addr ha
  fin_cases height <;> shrincs_eval

theorem return_saved (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat) :
    ((ShrincsKeygenPairHelper.returnNode height).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack height+648) _ _ s addr ha
  fin_cases height <;> shrincs_eval

theorem call_saved (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat) :
    ((ShrincsKeygenPairCall.result height).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack height+648) _ _ s addr ha
  fin_cases height <;> shrincs_eval

private theorem hash_saved (height : Fin 9) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack height-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : w.toNat < stack height+648) : addr ≠ w := by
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

theorem helper_saved (height : Fin 9) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat) :
    (ShrincsKeygenPairHelper.returned height s a).getMem addr = s.getMem addr := by
  have hout : ((ShrincsKeygenPairHelper.frame height).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack height-680) := by fin_cases height <;> rfl
  exact (return_saved height _ addr ha).trans
    ((hash_saved height _ a addr ha hout).trans (frame_saved height s addr ha))

theorem hashed_saved (hash : Hash) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat) :
    (ShrincsKeygenPairExecution.hashed hash height s).getMem addr = s.getMem addr :=
  (helper_saved height _ _ addr ha).trans (call_saved height s addr ha)

theorem result_saved (hash : Hash) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : stack height+648 ≤ addr.toNat) :
    (ShrincsKeygenPairExecution.result hash height s).getMem addr = s.getMem addr :=
  (ShrincsKeygenLeafMemory.epilogue _ addr).trans (hashed_saved hash height s addr ha)

end ShrincsGolfCandidate.ShrincsKeygenPairMemory
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairMemory.result_saved
