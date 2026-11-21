import ShrincsGolfCandidate.ShrincsSignMemoryFrames
import ShrincsGolfCandidate.ShrincsForsAuthInputMemory

/-! Signing XMSS frames preserve the original input buffers below address 6000. -/
namespace ShrincsGolfCandidate.ShrincsSignInputFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignSecretHelper (stack)
open ShrincsForsAuthInputMemory (preserves_input)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem secret_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignSecretHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem secret_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignSecretHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem secret_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignSecretCall.callHash depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignChainHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignChainHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem chain_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignChainCall.callHash depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignCompressHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignCompressHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem compress_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignLeafExecution.callCompress depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_frame (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignPairHelper.frame depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_return (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignPairHelper.returnNode depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem pair_call (depth : Fin 10) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignPairCall.result depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem hash_saved (depth : Fin 10) (s : MachineState) (a : BitVec 256) (addr : Word)
    (ha : addr.toNat < 6000)
    (hout : s.getReg .x12 = BitVec.ofNat 64 (stack depth-680)) :
    (writeHash s a).getMem addr = s.getMem addr := by
  have ne (w : Word) (hw : 6000 ≤ w.toNat) : addr ≠ w := by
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
    (ha : addr.toNat < 6000) :
    ((ShrincsSignLeafEntry.setup depth).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> shrincs_eval

theorem descent (depth : Fin 10) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : addr.toNat < 6000) :
    ((ShrincsSignXmssDescent.left depth height).toState s).getMem addr = s.getMem addr := by
  apply preserves_input _ _ s addr ha
  fin_cases depth <;> fin_cases height <;> shrincs_eval

end ShrincsGolfCandidate.ShrincsSignInputFrames
#print axioms ShrincsGolfCandidate.ShrincsSignInputFrames.secret_frame
#print axioms ShrincsGolfCandidate.ShrincsSignInputFrames.compress_frame
#print axioms ShrincsGolfCandidate.ShrincsSignInputFrames.descent
