import ShrincsGolfCandidate.ShrincsSignWotsLoop
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryLoop

/-! Caller data preserved by complete WOTS signing and recovery loops. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def reg (i : Fin 9) : Reg :=
  match i.val with
  | 0 => .x8
  | 1 => .x9
  | 2 => .x18
  | 3 => .x21
  | 4 => .x22
  | 5 => .x23
  | 6 => .x24
  | 7 => .x26
  | _ => .x27

def signingIndex (r : Fin 9) : Fin 10 := ⟨if r.val < 3 then r.val else r.val+1,by split <;> omega⟩
def recoveryIndex (r : Fin 9) : Fin 11 := ⟨if r.val < 3 then r.val else r.val+2,by split <;> omega⟩

theorem signing_reg (r : Fin 9) : ShrincsSignWotsPreserved.reg (signingIndex r) = reg r := by
  fin_cases r <;> rfl

theorem recovery_reg (r : Fin 9) : ShrincsSignWotsRecoveryPreserved.reg (recoveryIndex r) = reg r := by
  fin_cases r <;> rfl

theorem signing_store (s : MachineState) (i : Fin 35) (r : Fin 9)
    (hl : s.getReg .x26 = 35) :
    ((ShrincsSignWotsStore.frame i).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases i <;> first | exact hl.symm | rfl

theorem recovery_store (s : MachineState) (i : Fin 35) (r : Fin 9)
    (hb : s.getReg .x23 = 16776424) (hl : s.getReg .x26 = 35) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases i <;> first | exact hb.symm | exact hl.symm | rfl

theorem recovery_load (s : MachineState) (i : Fin 35) (r : Fin 9) :
    (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases i <;> rfl

theorem signing_iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : ShrincsSignWotsInvariant.Invariant i.val s) (r : Fin 9) :
    (ShrincsSignWotsIteration.result hash s i hd).getReg (reg r) = s.getReg (reg r) := by
  have hc : (ShrincsSignWotsIteration.chain hash s i hd).getReg (reg r) = s.getReg (reg r) := by
    simpa only [signing_reg] using ShrincsSignWotsIteration.chain_register hash s i hd (signingIndex r) hs.counter hs.base
  have hl : (ShrincsSignWotsIteration.chain hash s i hd).getReg .x26 = 35 := by
    have h : (ShrincsSignWotsIteration.chain hash s i hd).getReg .x26 = s.getReg .x26 := by
      simpa only [ShrincsSignWotsPreserved.reg] using
        ShrincsSignWotsIteration.chain_register hash s i hd (⟨8,by decide⟩ : Fin 10) hs.counter hs.base
    exact h.trans hs.limit
  exact (signing_store _ i r hl).trans hc

theorem recovery_iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (hs : ShrincsSignWotsRecoveryInvariant.Invariant i.val s) (r : Fin 9) :
    (ShrincsSignWotsRecoveryIteration.result hash s i hd).getReg (reg r) = s.getReg (reg r) := by
  have hc : (ShrincsSignWotsRecoveryIteration.chain hash s i hd).getReg (reg r) =
      (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg (reg r) := by
    simpa only [recovery_reg] using ShrincsSignWotsRecoveryIteration.chain_register hash s i hd (recoveryIndex r)
  have hp := ShrincsSignWotsRecoveryIteration.chain_parameters hash s i hd hs.base hs.limit
  exact (recovery_store _ i r hp.2.2.1 hp.2.2.2).trans (hc.trans (recovery_load s i r))

theorem signing (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : ShrincsSignWotsInvariant.Invariant i s) (r : Fin 9) :
    (ShrincsSignWotsLoop.run hash n i s).state.getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 35 := by omega
    have hd := hs.digits ⟨i,hi⟩
    simp only [ShrincsSignWotsLoop.run, dif_pos hi, dif_pos hd]
    exact (ih (i+1) _ (by omega) (ShrincsSignWotsInvariant.next hash s ⟨i,hi⟩ hd hs)).trans
      (signing_iteration hash s ⟨i,hi⟩ hd hs r)

theorem signing_memory (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : ShrincsSignWotsInvariant.Invariant i s) (addr : Word)
    (ha : ShrincsSignWotsMemory.Protected addr.toNat) :
    (ShrincsSignWotsLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 35 := by omega
    have hd := hs.digits ⟨i,hi⟩
    simp only [ShrincsSignWotsLoop.run, dif_pos hi, dif_pos hd]
    exact (ih (i+1) _ (by omega) (ShrincsSignWotsInvariant.next hash s ⟨i,hi⟩ hd hs)).trans
      (ShrincsSignWotsIteration.result_memory hash s ⟨i,hi⟩ hd hs.counter hs.base hs.pointer addr ha)

theorem recovery (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : ShrincsSignWotsRecoveryInvariant.Invariant i s) (r : Fin 9) :
    (ShrincsSignWotsRecoveryLoop.run hash n i s).state.getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 35 := by omega
    have hd := hs.digits ⟨i,hi⟩
    simp only [ShrincsSignWotsRecoveryLoop.run, dif_pos hi, dif_pos hd]
    exact (ih (i+1) _ (by omega) (ShrincsSignWotsRecoveryInvariant.next hash s ⟨i,hi⟩ hd hs)).trans
      (recovery_iteration hash s ⟨i,hi⟩ hd hs r)

theorem recovery_memory (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 35) (hs : ShrincsSignWotsRecoveryInvariant.Invariant i s) (addr : Word)
    (ha : ShrincsSignWotsRecoveryMemory.Protected addr.toNat) :
    (ShrincsSignWotsRecoveryLoop.run hash n i s).state.getMem addr = s.getMem addr := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    have hi : i < 35 := by omega
    have hd := hs.digits ⟨i,hi⟩
    simp only [ShrincsSignWotsRecoveryLoop.run, dif_pos hi, dif_pos hd]
    exact (ih (i+1) _ (by omega) (ShrincsSignWotsRecoveryInvariant.next hash s ⟨i,hi⟩ hd hs)).trans
      (ShrincsSignWotsRecoveryIteration.result_memory hash s ⟨i,hi⟩ hd addr ha)

end ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved.signing
#print axioms ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved.recovery
#print axioms ShrincsGolfCandidate.ShrincsSignWotsLoopPreserved.recovery_memory
