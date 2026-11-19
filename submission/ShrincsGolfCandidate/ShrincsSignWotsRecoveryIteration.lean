import ShrincsGolfCandidate.ShrincsSignWotsRecoveryPreserved

/-! One complete WOTS recovery element, including its endpoint store. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryLoaded (digit)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def chain (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : MachineState :=
  ShrincsSignWotsRecoveryLoaded.result hash s i hd

def result (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : MachineState :=
  (ShrincsSignWotsRecoveryStore.result i).toState (chain hash s i hd)

def steps (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : Nat :=
  ShrincsSignWotsRecoveryChainBody.steps (digit s i hd)+43

def cycles (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : Nat :=
  43+ShrincsSignWotsRecoveryChainBody.cycles (digit s i hd)

def blocks (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : Nat := 15-(digit s i hd).val

theorem bounds (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    steps s i hd ≤ 12150 ∧ cycles s i hd ≤ 16635 ∧ blocks s i hd ≤ 15 := by
  have h := ShrincsSignWotsRecoveryChainBody.bounds (digit s i hd)
  dsimp only [steps, cycles, blocks]
  exact ⟨by omega,by omega,by omega⟩

theorem chain_register (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (r : Fin 11) :
    (chain hash s i hd).getReg (ShrincsSignWotsRecoveryPreserved.reg r) =
      (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg (ShrincsSignWotsRecoveryPreserved.reg r) :=
  ShrincsSignWotsRecoveryPreserved.loaded hash s i hd r

theorem chain_pointer (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (chain hash s i hd).getReg .x21 = s.getReg .x21 := by
  have h : (chain hash s i hd).getReg .x21 =
      (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x21 := by
    simpa only [ShrincsSignWotsRecoveryPreserved.reg] using chain_register hash s i hd (⟨5,by decide⟩ : Fin 11)
  exact h.trans (ShrincsSignWotsRecoveryLoad.parameters s i).2.2.2.2

theorem chain_parameters (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (hb : s.getReg .x23 = 16776424) (hl : s.getReg .x26 = 35) :
    (chain hash s i hd).getReg .x19 = BitVec.ofNat 64 i.val ∧
    (chain hash s i hd).getReg .x20 = BitVec.ofNat 64 (16*i.val) ∧
    (chain hash s i hd).getReg .x23 = 16776424 ∧ (chain hash s i hd).getReg .x26 = 35 := by
  have h19 : (chain hash s i hd).getReg .x19 = (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x19 := by
    simpa only [ShrincsSignWotsRecoveryPreserved.reg] using chain_register hash s i hd (⟨3,by decide⟩ : Fin 11)
  have h20 : (chain hash s i hd).getReg .x20 = (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x20 := by
    simpa only [ShrincsSignWotsRecoveryPreserved.reg] using chain_register hash s i hd (⟨4,by decide⟩ : Fin 11)
  have h23 : (chain hash s i hd).getReg .x23 = (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x23 := by
    simpa only [ShrincsSignWotsRecoveryPreserved.reg] using chain_register hash s i hd (⟨7,by decide⟩ : Fin 11)
  have h26 : (chain hash s i hd).getReg .x26 = (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x26 := by
    simpa only [ShrincsSignWotsRecoveryPreserved.reg] using chain_register hash s i hd (⟨9,by decide⟩ : Fin 11)
  exact ⟨h19.trans (ShrincsSignWotsRecoveryLoad.parameters s i).2.1,
    h20.trans (ShrincsSignWotsRecoveryLoad.parameters s i).2.2.1,
    h23.trans ((ShrincsSignWotsRecoveryPreserved.load_base s i).trans hb),
    h26.trans ((ShrincsSignWotsRecoveryPreserved.load_limit s i).trans hl)⟩

private theorem load_entry (s : MachineState) (i : Fin 35) (hp : s.pc = 7092)
    (hsp : s.getReg .x2 = 16776128) (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) :
    (ShrincsSignWotsRecoveryLoad.entry i).toState s 7092 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hc.symm | rfl
  · exact hp.symm

private theorem store_entry (s : MachineState) (i : Fin 35) (hp : s.pc = 6960)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (ho : s.getReg .x20 = BitVec.ofNat 64 (16*i.val))
    (hb : s.getReg .x23 = 16776424) (hl : s.getReg .x26 = 35) :
    (ShrincsSignWotsRecoveryStore.entry i).toState s 6960 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hc.symm | exact ho.symm | exact hb.symm | exact hl.symm | rfl
  · exact hp.symm

theorem execute_iteration (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (hp : s.pc = 7092) (hsp : s.getReg .x2 = 16776128)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424)
    (hl : s.getReg .x26 = 35) (h15 : s.getReg .x27 = 15)
    (hptr : (s.getReg .x21).toNat+560 ≤ 6000) (halign : (s.getReg .x21).toNat % 8 = 0)
    (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+steps s i hd) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s i hd))).charge
        (cycles s i hd) (blocks s i hd) := by
  have he := ShrincsSignWotsRecoveryLoaded.execute_loaded hash s i hptr halign hd h15 (fuel+33)
  rw [load_entry s i hp hsp hc] at he
  rw [show fuel+steps s i hd = (fuel+33)+ShrincsSignWotsRecoveryChainBody.steps (digit s i hd)+10 by
    dsimp only [steps]; omega, he]
  have h := chain_parameters hash s i hd hb hl
  have hs := (ShrincsSignWotsRecoveryStore.store_steps (chain hash s i hd) i).execute fuel
  rw [store_entry (chain hash s i hd) i (ShrincsSignWotsRecoveryChainBody.result_pc hash _ _)
    h.1 h.2.1 h.2.2.1 h.2.2.2] at hs
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+33) (chain hash s i hd))).charge
    (10+ShrincsSignWotsRecoveryChainBody.cycles (digit s i hd)) (15-(digit s i hd).val) = _
  rw [hs]
  simp only [evalWithAnswerFn_map, charge_charge, Nat.add_zero]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s i hd))).charge
    (10+ShrincsSignWotsRecoveryChainBody.cycles (digit s i hd)+33) (blocks s i hd) = _
  congr 1
  dsimp only [cycles]
  omega

theorem result_pc (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (result hash s i hd).pc = ShrincsSignWotsRecoveryStore.nextPc i := ShrincsSignWotsRecoveryStore.next_pc _ i

theorem result_counter (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (result hash s i hd).getReg .x19 = BitVec.ofNat 64 (i.val+1) := ShrincsSignWotsRecoveryStore.next_counter _ i

theorem result_memory (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (addr : Word)
    (ha : ShrincsSignWotsRecoveryMemory.Protected addr.toNat) :
    (result hash s i hd).getMem addr = s.getMem addr :=
  (ShrincsSignWotsRecoveryMemory.store _ i addr ha).trans (ShrincsSignWotsRecoveryMemory.loaded hash s i hd addr ha)

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryIteration
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryIteration.execute_iteration
