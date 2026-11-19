import ShrincsGolfCandidate.ShrincsSignWotsRootCompression
import ShrincsGolfCandidate.ShrincsSignAuthHighMemory
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryMemory

/-! Compress WOTS endpoints and recover the current hypertree root. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRecovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def answer (hash : Hash) (s : MachineState) : BitVec 256 :=
  hash (hashInput (ShrincsSignWotsRootCompression.frame.res.toState s))
def called (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignWotsRootCompression.returned s (answer hash s)
def trace (hash : Hash) (s : MachineState) : ShrincsSignAuthCost.Trace :=
  evalWithAnswerFn hash (ShrincsSignAuthCost.walk 9 (ShrincsSignXmssAuthSetup.setup.res.toState (called hash s)))
def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignAuthExit.epilogue.res.toState (trace hash s).state

theorem called_pointer (hash : Hash) (s : MachineState) (layer : Fin 5)
    (hp : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) :
    (called hash s).getReg .x12 = BitVec.ofNat 64 (3040+704*layer.val) := by
  change s.getReg .x21+560 = _
  rw [hp]
  fin_cases layer <;> rfl

private theorem entry_eq (s : MachineState) (hp : s.pc = 6152) (hsp : s.getReg .x2 = 16776128) :
    ShrincsSignWotsRootCompression.entry.toState s 6152 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem combine_charge (r : Execution) (c : Nat) :
    (r.charge (c+42) 9).charge 10979 10 = r.charge (c+11021) 19 := by
  simp only [charge_charge]
  congr 1
  omega

theorem execute_recovery (hash : Hash) (s : MachineState) (layer : Fin 5)
    (hp : s.pc = 6152) (hsp : s.getReg .x2 = 16776128)
    (hptr : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+17895) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+9873-(trace hash s).steps)
        (result hash s))).charge ((trace hash s).cycles+11021) 19 := by
  have hc := ShrincsSignWotsRootCompression.execute_compression s (fuel+9915)
  rw [entry_eq s hp hsp] at hc
  rw [show fuel+17895 = (fuel+9915)+7980 by omega, hc]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+9915) (called hash s))).charge 10979 10 = _
  have hs := ShrincsSignXmssAuthRoutine.execute_routine hash fuel (3040+704*layer.val) (called hash s)
    rfl rfl rfl (called_pointer hash s layer hptr)
    (by fin_cases layer <;> decide) (by fin_cases layer <;> decide)
  change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+9873-(trace hash s).steps) (result hash s))).charge ((trace hash s).cycles+42) 9 at hs
  exact (congrArg (fun r : Execution => r.charge 10979 10) hs).trans (combine_charge _ _)

theorem result_pc (hash : Hash) (s : MachineState) (layer : Fin 5)
    (hptr : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) :
    (result hash s).pc = 6236 := by
  have h := ShrincsSignXmssAuthCaller.caller_pc hash (called hash s) (3040+704*layer.val)
    (called_pointer hash s layer hptr)
  have hr : (called hash s).getReg .x1 = 6236#64 := rfl
  rw [hr] at h
  change (result hash s).pc = 6236#64 &&& (-2#64) at h
  exact h.trans (by decide)

theorem result_stack (hash : Hash) (s : MachineState) (layer : Fin 5)
    (hptr : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) :
    (result hash s).getReg .x2 = 16776128 :=
  ShrincsSignAuthExit.restored_stack _
    (ShrincsSignXmssAuthCaller.completed_invariant hash (called hash s) _ (called_pointer hash s layer hptr)).stack

theorem result_register (hash : Hash) (s : MachineState) (layer : Fin 5)
    (hptr : s.getReg .x21 = BitVec.ofNat 64 (2480+704*layer.val)) (i : Fin 12) :
    (result hash s).getReg (ShrincsSignAuthExit.savedReg ⟨i.val,by omega⟩) =
      s.getReg (ShrincsSignAuthExit.savedReg ⟨i.val,by omega⟩) := by
  have h := ShrincsSignXmssAuthCaller.caller_registers hash (called hash s) (3040+704*layer.val)
    (called_pointer hash s layer hptr) ⟨i.val,by omega⟩
  have hc : (called hash s).getReg (ShrincsSignAuthExit.savedReg ⟨i.val,by omega⟩) =
      s.getReg (ShrincsSignAuthExit.savedReg ⟨i.val,by omega⟩) := by
    fin_cases i <;> rfl
  exact h.trans hc

theorem called_memory (hash : Hash) (s : MachineState) (addr : Word)
    (ha : ShrincsSignWotsRecoveryMemory.Protected addr.toNat) :
    (called hash s).getMem addr = s.getMem addr := by
  have hr (t : MachineState) := ShrincsSignWotsRecoveryMemory.preserves
    ShrincsSignWotsRootCompression.returnFrame.res (by shrincs_eval) t addr ha
  have hf := ShrincsSignWotsRecoveryMemory.preserves
    ShrincsSignWotsRootCompression.frame.res (by shrincs_eval) s addr ha
  exact (hr _).trans ((ShrincsSignWotsRecoveryMemory.hash_memory _ _ addr ha rfl).trans hf)

theorem result_memory (hash : Hash) (s : MachineState) (addr : Word)
    (ha : ShrincsSignWotsRecoveryMemory.Protected addr.toNat) :
    (result hash s).getMem addr = s.getMem addr := by
  have hb : 16776128 ≤ addr.toNat := by rcases ha with h|h <;> omega
  exact (ShrincsSignAuthHighMemory.caller hash (called hash s) addr hb).trans (called_memory hash s addr ha)

end ShrincsGolfCandidate.ShrincsSignXmssRecovery
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRecovery.execute_recovery
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRecovery.result_memory
