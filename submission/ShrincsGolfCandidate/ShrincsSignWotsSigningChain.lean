import ShrincsGolfCandidate.ShrincsSignWotsMemory
import ShrincsGolfCandidate.ShrincsSignWotsChainBody

/-! Generate one WOTS secret and execute exactly its message-selected chain. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsSigningChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def secretAnswer (hash : Hash) (s : MachineState) : BitVec 256 :=
  hash (hashInput (ShrincsSignWotsSecret.frame.res.toState s))
def secret (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignWotsSecret.returned s (secretAnswer hash s)
def selected (hash : Hash) (s : MachineState) (i : Fin 35) : MachineState :=
  (ShrincsSignWotsSelect.frame i).toState (secret hash s)
def digit (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : Fin 16 :=
  ⟨(s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat, by omega⟩
def result (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : MachineState :=
  ShrincsSignWotsChainBody.result hash (selected hash s i) (digit s i hd)

theorem selected_digit (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    (selected hash s i).getReg .x20 = BitVec.ofNat 64 (digit s i hd).val := by
  rw [selected, ShrincsSignWotsSelect.loaded_digit]
  change ((ShrincsSignWotsSecret.returned s _).getByte _).setWidth 64 = _
  rw [ShrincsSignWotsMemory.secret_digit]
  apply BitVec.eq_of_toNat_eq
  simp [digit, BitVec.toNat_setWidth]

theorem selected_pc (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    (selected hash s i).pc = if (digit s i hd).val = 0 then 6564 else 6768 := by
  have h := ShrincsSignWotsSelect.pc (secret hash s) i
  rw [← ShrincsSignWotsSelect.loaded_digit] at h
  change (selected hash s i).pc = if (selected hash s i).getReg .x20 = 0 then 6564 else 6768 at h
  rw [selected_digit hash s i hd] at h
  have he : (BitVec.ofNat 64 (digit s i hd).val = (0 : Word)) ↔ (digit s i hd).val = 0 := by
    have := (digit s i hd).isLt
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change ((digit s i hd).val % 2^64 = 0) ↔ (digit s i hd).val = 0
    omega
  simpa only [he] using h

theorem selected_stack (hash : Hash) (s : MachineState) (i : Fin 35) :
    (selected hash s i).getReg .x2 = 16776128 := by
  fin_cases i <;> rfl

private theorem secret_entry (s : MachineState) (hp : s.pc = 6700)
    (hsp : s.getReg .x2 = 16776128) : ShrincsSignWotsSecret.entry.toState s 6700 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem secret_counter (hash : Hash) (s : MachineState) :
    (secret hash s).getReg .x19 = s.getReg .x19 := rfl
private theorem secret_base (hash : Hash) (s : MachineState) :
    (secret hash s).getReg .x23 = s.getReg .x23 := rfl

theorem execute_chain (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hp : s.pc = 6700) (hsp : s.getReg .x2 = 16776128)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424)
    (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+ShrincsSignWotsChainBody.steps (digit s i hd)+808) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s i hd))).charge
        (1107+ShrincsSignWotsChainBody.cycles (digit s i hd)) (1+(digit s i hd).val) := by
  have he := ShrincsSignWotsSecret.execute_secret s
    (fuel+ShrincsSignWotsChainBody.steps (digit s i hd)+5)
  rw [secret_entry s hp hsp] at he
  rw [show fuel+ShrincsSignWotsChainBody.steps (digit s i hd)+808 =
    (fuel+ShrincsSignWotsChainBody.steps (digit s i hd)+5)+803 by omega, he]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+ShrincsSignWotsChainBody.steps (digit s i hd)+5) (secret hash s))).charge 1102 1 = _
  have hs := (ShrincsSignWotsSelect.steps (secret hash s) i).execute
    (fuel+ShrincsSignWotsChainBody.steps (digit s i hd))
  rw [ShrincsSignWotsSelect.entry_eq (secret hash s) i rfl rfl ((secret_counter hash s).trans hc)
    ((secret_base hash s).trans hb)] at hs
  rw [hs]
  simp only [evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+ShrincsSignWotsChainBody.steps (digit s i hd)) (selected hash s i))).charge 5 0).charge 1102 1 = _
  rw [ShrincsSignWotsChainBody.execute_body hash _ (digit s i hd)
    (selected_pc hash s i hd) (selected_stack hash s i) (selected_digit hash s i hd)]
  simp only [charge_charge, Nat.zero_add, ← Nat.add_assoc, Nat.reduceAdd]
  rfl

theorem result_pc (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    (result hash s i hd).pc = 6564 :=
  ShrincsSignWotsChainBody.result_pc hash _ _ (selected_pc hash s i hd)

end ShrincsGolfCandidate.ShrincsSignWotsSigningChain
#print axioms ShrincsGolfCandidate.ShrincsSignWotsSigningChain.execute_chain
