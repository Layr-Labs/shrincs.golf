import ShrincsGolfCandidate.ShrincsSignLeafExecution
import ShrincsGolfCandidate.ShrincsSignPairExecution
import ShrincsGolfCandidate.ShrincsKeygenMemoryFrames
import ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds

/-! Signing XMSS working buffers remain below the saved caller registers. -/
namespace ShrincsGolfCandidate.ShrincsSignMemoryFrames
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsKeygenMemoryFrames (writesBelow preserves)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem secret_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignSecretHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem secret_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignSecretHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem secret_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignSecretCall.callHash depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignChainHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignChainHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignChainCall.callHash depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignCompressHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignCompressHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignLeafExecution.callCompress depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignPairHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignPairHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat) :
    ((ShrincsSignPairCall.result depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+640) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem hash_saved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : stack depth+640 ≤ addr.toNat)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : w.toNat < stack depth+640) : addr ≠ w := by
    intro he
    subst addr
    omega
  simp only [writeHash, MachineState.writeWords, MachineState.getMem_setPC, hout]
  have h0 : addr ≠ BitVec.ofNat 64 (stack depth-680) := ne _ (by fin_cases depth <;> decide)
  have h1 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 := ne _ (by fin_cases depth <;> decide)
  have h2 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 + 8 := ne _ (by fin_cases depth <;> decide)
  have h3 : addr ≠ BitVec.ofNat 64 (stack depth-680) + 8 + 8 + 8 := ne _ (by fin_cases depth <;> decide)
  simp only [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem epilogue (s : MachineState) (addr : Word) :
    (ShrincsSignXmssEpilogue.epilogue.res.toState s).getMem addr = s.getMem addr := rfl

theorem leaf_setup (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : stack depth+720 ≤ addr.toNat) :
    ((ShrincsSignLeafEntry.setup depth).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+720) _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem descent (depth : Fin 10) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : stack depth+720 ≤ addr.toNat) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getMem addr = s.getMem addr := by
  apply preserves (stack depth+720) _ _ s addr ha
  fin_cases depth <;> fin_cases height <;> shrincs_eval

end ShrincsGolfCandidate.ShrincsSignMemoryFrames
#print axioms ShrincsGolfCandidate.ShrincsSignMemoryFrames.compress_frame
#print axioms ShrincsGolfCandidate.ShrincsSignMemoryFrames.hash_saved
