import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainBody
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoad

/-! Recover one WOTS chain directly from its loaded signature element and digit. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def loaded (s : MachineState) (i : Fin 35) : MachineState :=
  (ShrincsSignWotsRecoveryLoad.result i).toState s

def digit (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : Fin 16 :=
  ⟨(s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat, by omega⟩

def result (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : MachineState :=
  ShrincsSignWotsRecoveryChainBody.result hash (loaded s i) (digit s i hd)

theorem loaded_digit (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (loaded s i).getReg .x25 = BitVec.ofNat 64 (digit s i hd).val := by
  rw [loaded, ShrincsSignWotsRecoveryLoad.loaded_digit]
  apply BitVec.eq_of_toNat_eq
  simp [digit, BitVec.toNat_setWidth]

theorem loaded_stack (s : MachineState) (i : Fin 35) :
    (loaded s i).getReg .x2 = 16776128 := by fin_cases i <;> rfl

theorem loaded_limit (s : MachineState) (i : Fin 35) :
    (loaded s i).getReg .x27 = s.getReg .x27 := by fin_cases i <;> rfl

theorem execute_loaded (hash : Hash) (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x21).toNat+560 ≤ 6000) (ha : (s.getReg .x21).toNat % 8 = 0)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (hl : s.getReg .x27 = 15) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+ShrincsSignWotsRecoveryChainBody.steps (digit s i hd)+10)
      ((ShrincsSignWotsRecoveryLoad.entry i).toState s 7092)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s i hd))).charge
        (10+ShrincsSignWotsRecoveryChainBody.cycles (digit s i hd)) (15-(digit s i hd).val) := by
  rw [(ShrincsSignWotsRecoveryLoad.load_steps s i hb ha).execute]
  simp only [evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+ShrincsSignWotsRecoveryChainBody.steps (digit s i hd)) (loaded s i))).charge 10 0 = _
  rw [ShrincsSignWotsRecoveryChainBody.execute_body hash (loaded s i) (digit s i hd)
    (ShrincsSignWotsRecoveryLoad.parameters s i).1 (loaded_digit s i hd)
    (ShrincsSignWotsRecoveryLoad.parameters s i).2.2.2.1 (loaded_stack s i)
    ((loaded_limit s i).trans hl)]
  simp only [charge_charge, Nat.zero_add]
  rfl

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoaded
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoaded.execute_loaded
