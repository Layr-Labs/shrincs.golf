import ShrincsGolfCandidate.ShrincsSignWotsPreserved

/-! One complete WOTS signing element: secret, selected chain, and signature store. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsSigningChain (digit)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def chain (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : MachineState :=
  ShrincsSignWotsSigningChain.result hash s i hd

def result (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : MachineState :=
  (ShrincsSignWotsStore.frame i).toState (chain hash s i hd)

def steps (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : Nat :=
  ShrincsSignWotsChainBody.steps (digit s i hd)+842

def cycles (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : Nat :=
  1141+ShrincsSignWotsChainBody.cycles (digit s i hd)

def blocks (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) : Nat := 1+(digit s i hd).val

theorem bounds (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    steps s i hd ≤ 12949 ∧ cycles s i hd ≤ 17733 ∧ blocks s i hd ≤ 16 := by
  have h := ShrincsSignWotsChainBody.bounds (digit s i hd)
  have hh := (digit s i hd).isLt
  dsimp only [steps, cycles, blocks]
  exact ⟨by omega, by omega, by omega⟩

theorem chain_register (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) (r : Fin 10)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424) :
    (chain hash s i hd).getReg (ShrincsSignWotsPreserved.reg r) =
      s.getReg (ShrincsSignWotsPreserved.reg r) :=
  ShrincsSignWotsPreserved.signing_register hash s i hd r hc hb

theorem chain_pointer (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424) :
    (chain hash s i hd).getReg .x21 = s.getReg .x21 := by
  simpa only [ShrincsSignWotsPreserved.reg] using chain_register hash s i hd (⟨4,by decide⟩ : Fin 10) hc hb

theorem execute_iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hp : s.pc = 6700) (hsp : s.getReg .x2 = 16776128)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424)
    (hl : s.getReg .x26 = 35) (hptr : (s.getReg .x21).toNat+560 ≤ 6000)
    (halign : (s.getReg .x21).toNat % 8 = 0) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+steps s i hd) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s i hd))).charge
        (cycles s i hd) (blocks s i hd) := by
  have he := ShrincsSignWotsSigningChain.execute_chain hash s i hd hp hsp hc hb (fuel+34)
  rw [show fuel+steps s i hd = (fuel+34)+ShrincsSignWotsChainBody.steps (digit s i hd)+808 by
    dsimp only [steps]; omega, he]
  have hc' : (chain hash s i hd).getReg .x19 = BitVec.ofNat 64 i.val := by
    have h : (chain hash s i hd).getReg .x19 = s.getReg .x19 := by
      simpa only [ShrincsSignWotsPreserved.reg] using chain_register hash s i hd (⟨3,by decide⟩ : Fin 10) hc hb
    exact h.trans hc
  have hl' : (chain hash s i hd).getReg .x26 = 35 := by
    have h : (chain hash s i hd).getReg .x26 = s.getReg .x26 := by
      simpa only [ShrincsSignWotsPreserved.reg] using chain_register hash s i hd (⟨8,by decide⟩ : Fin 10) hc hb
    exact h.trans hl
  have hp' := chain_pointer hash s i hd hc hb
  have hs := (ShrincsSignWotsStore.steps (chain hash s i hd) i
    (by rw [hp']; exact hptr) (by rw [hp']; exact halign)).execute fuel
  rw [ShrincsSignWotsStore.entry_eq (chain hash s i hd) i (ShrincsSignWotsSigningChain.result_pc hash s i hd) hc' hl'] at hs
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+34) (chain hash s i hd))).charge
    (1107+ShrincsSignWotsChainBody.cycles (digit s i hd)) (1+(digit s i hd).val) = _
  rw [hs]
  simp only [evalWithAnswerFn_map, charge_charge, Nat.add_zero]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s i hd))).charge
    (1107+ShrincsSignWotsChainBody.cycles (digit s i hd)+34) (blocks s i hd) = _
  congr 1
  dsimp only [cycles]
  omega

theorem result_pc (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    (result hash s i hd).pc = ShrincsSignWotsStore.stop i := ShrincsSignWotsStore.pc _ i

theorem result_counter (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    (result hash s i hd).getReg .x19 = BitVec.ofNat 64 (i.val+1) := ShrincsSignWotsStore.counter _ i

theorem result_memory (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424)
    (hptr : (s.getReg .x21).toNat+560 ≤ 6000) (addr : Word)
    (ha : ShrincsSignWotsMemory.Protected addr.toNat) :
    (result hash s i hd).getMem addr = s.getMem addr := by
  have ha' : 6000 ≤ addr.toNat := by rcases ha with h|h|h <;> omega
  exact (ShrincsSignWotsPreserved.store_memory _ i addr ha'
    (by rw [chain_pointer hash s i hd hc hb]; exact hptr)).trans
    (ShrincsSignWotsPreserved.signing_memory hash s i hd addr ha)

end ShrincsGolfCandidate.ShrincsSignWotsIteration
#print axioms ShrincsGolfCandidate.ShrincsSignWotsIteration.execute_iteration
