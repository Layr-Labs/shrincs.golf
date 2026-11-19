import ShrincsGolfCandidate.ShrincsSignForsLoopPreserved

/-! Generate one complete FORS signing tree: authentication path and selected secret. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSigningIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Ready (tree : Fin 10) (s : MachineState) : Prop where
  path : ShrincsSignForsSiblingIteration.Invariant tree 0 s
  counter : s.getReg .x19 = BitVec.ofNat 64 tree.val
  base : s.getReg .x21 = BitVec.ofNat 64 (263+224*tree.val)
  stride : s.getReg .x22 = 224
  kind : s.getReg .x24 = 6
  total : s.getReg .x25 = 10
  secretPointer : s.getReg .x26 = BitVec.ofNat 64 (224*tree.val)

def path (hash : Hash) (tree : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignForsSiblingLoop.run hash tree 13 0 s

def answer (hash : Hash) (tree : Fin 10) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsSignForsSecret.frame.res.toState (path hash tree s))))

def hashed (hash : Hash) (tree : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignForsSecret.returned (path hash tree s) (answer hash tree s)

def result (hash : Hash) (tree : Fin 10) (s : MachineState) : MachineState :=
  (ShrincsSignForsSecretStore.frame tree).toState (hashed hash tree s)

theorem path_invariant (hash : Hash) (tree : Fin 10) (s : MachineState) (hs : Ready tree s) :
    ShrincsSignForsSiblingIteration.Invariant tree 13 (path hash tree s) :=
  ShrincsSignForsSiblingLoop.end_invariant hash tree 13 0 s (by decide) hs.path

theorem path_carry (hash : Hash) (tree : Fin 10) (s : MachineState) (i : Fin 9) :
    (path hash tree s).getReg (ShrincsSignForsLoopRegisters.reg i) =
      s.getReg (ShrincsSignForsLoopRegisters.reg i) :=
  ShrincsSignForsLoopPreserved.loop hash tree 13 0 s i

theorem path_kind (hash : Hash) (tree : Fin 10) (s : MachineState) (hs : Ready tree s) :
    (path hash tree s).getReg .x24 = 6 := by
  have h : (path hash tree s).getReg .x24 = s.getReg .x24 := by
    simpa only [ShrincsSignForsLoopRegisters.reg] using path_carry hash tree s (⟨5,by decide⟩ : Fin 9)
  exact h.trans hs.kind

private theorem hash_entry_eq (s : MachineState) (hp : s.pc = 5600)
    (hsp : s.getReg .x2 = 16776128) (hk : s.getReg .x24 = 6) :
    ShrincsSignForsSecret.entry.toState s 5600 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hk.symm | rfl
  · exact hp.symm

theorem execute_hash (hash : Hash) (tree : Fin 10) (s : MachineState) (hs : Ready tree s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+803) (path hash tree s)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (hashed hash tree s))).charge 1102 1 := by
  have hp : (path hash tree s).pc = 5600 := ShrincsSignForsSiblingLoop.exit_pc hash tree s hs.path
  have hh := ShrincsSignForsSecret.execute_secret (path hash tree s) fuel
  rw [hash_entry_eq _ hp (path_invariant hash tree s hs).stack (path_kind hash tree s hs)] at hh
  rw [hh, evalWithAnswerFn_bind, evalWithAnswerFn_map]
  rfl

theorem hashed_carry (hash : Hash) (tree : Fin 10) (s : MachineState) (hs : Ready tree s) (i : Fin 9) :
    (hashed hash tree s).getReg (ShrincsSignForsLoopRegisters.reg i) =
      s.getReg (ShrincsSignForsLoopRegisters.reg i) :=
  (ShrincsSignForsLoopRegisters.secret _ _ i (path_kind hash tree s hs)).trans (path_carry hash tree s i)

private theorem store_entry_eq (tree : Fin 10) (s : MachineState) (hp : s.pc = 5648)
    (hsp : s.getReg .x2 = 16776128)
    (hc : s.getReg .x19 = BitVec.ofNat 64 tree.val)
    (hb : s.getReg .x21 = BitVec.ofNat 64 (263+224*tree.val))
    (hst : s.getReg .x22 = 224) (hl : s.getReg .x23 = 13)
    (hk : s.getReg .x24 = 6) (ht : s.getReg .x25 = 10)
    (hi : s.getReg .x26 = BitVec.ofNat 64 (224*tree.val)) :
    (ShrincsSignForsSecretStore.entry tree).toState s 5648 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first
      | exact hsp.symm
      | exact hc.symm
      | exact hb.symm
      | exact hst.symm
      | exact hl.symm
      | exact hk.symm
      | exact ht.symm
      | exact hi.symm
      | rfl
  · exact hp.symm

private theorem secret_limit (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsSecret.returned s a).getReg .x23 = s.getReg .x23 := rfl

theorem store_steps (hash : Hash) (tree : Fin 10) (s : MachineState) (hs : Ready tree s) :
    Steps ShrincsMachine.signImage (hashed hash tree s)
      (ShrincsSignForsSecretStore.steps tree) (ShrincsSignForsSecretStore.cycles tree)
      (result hash tree s) := by
  have h19 : (hashed hash tree s).getReg .x19 = BitVec.ofNat 64 tree.val := by
    have h : (hashed hash tree s).getReg .x19 = s.getReg .x19 := by
      simpa only [ShrincsSignForsLoopRegisters.reg] using hashed_carry hash tree s hs (⟨2,by decide⟩ : Fin 9)
    exact h.trans hs.counter
  have h21 : (hashed hash tree s).getReg .x21 = BitVec.ofNat 64 (263+224*tree.val) := by
    have h : (hashed hash tree s).getReg .x21 = s.getReg .x21 := by
      simpa only [ShrincsSignForsLoopRegisters.reg] using hashed_carry hash tree s hs (⟨3,by decide⟩ : Fin 9)
    exact h.trans hs.base
  have h22 : (hashed hash tree s).getReg .x22 = 224 := by
    have h : (hashed hash tree s).getReg .x22 = s.getReg .x22 := by
      simpa only [ShrincsSignForsLoopRegisters.reg] using hashed_carry hash tree s hs (⟨4,by decide⟩ : Fin 9)
    exact h.trans hs.stride
  have h24 : (hashed hash tree s).getReg .x24 = 6 := by
    have h : (hashed hash tree s).getReg .x24 = s.getReg .x24 := by
      simpa only [ShrincsSignForsLoopRegisters.reg] using hashed_carry hash tree s hs (⟨5,by decide⟩ : Fin 9)
    exact h.trans hs.kind
  have h25 : (hashed hash tree s).getReg .x25 = 10 := by
    have h : (hashed hash tree s).getReg .x25 = s.getReg .x25 := by
      simpa only [ShrincsSignForsLoopRegisters.reg] using hashed_carry hash tree s hs (⟨6,by decide⟩ : Fin 9)
    exact h.trans hs.total
  have h26 : (hashed hash tree s).getReg .x26 = BitVec.ofNat 64 (224*tree.val) := by
    have h : (hashed hash tree s).getReg .x26 = s.getReg .x26 := by
      simpa only [ShrincsSignForsLoopRegisters.reg] using hashed_carry hash tree s hs (⟨7,by decide⟩ : Fin 9)
    exact h.trans hs.secretPointer
  have h23 : (hashed hash tree s).getReg .x23 = 13 := by
    have h : (hashed hash tree s).getReg .x23 = (path hash tree s).getReg .x23 :=
      secret_limit (path hash tree s) (answer hash tree s)
    exact h.trans (path_invariant hash tree s hs).limit
  have hp : (hashed hash tree s).pc = 5648 := ShrincsSignForsSecret.returned_pc _ _
  have hsp : (hashed hash tree s).getReg .x2 = 16776128 := ShrincsSignForsSecret.returned_stack _ _
  have h := ShrincsSignForsSecretStore.frame_steps tree (hashed hash tree s)
  rw [store_entry_eq tree _ hp hsp h19 h21 h22 h23 h24 h25 h26] at h
  exact h

theorem execute_iteration (hash : Hash) (tree : Fin 10) (s : MachineState) (hs : Ready tree s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+22118724+803+ShrincsSignForsSecretStore.steps tree) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash tree s))).charge
        (29462164+(1102+ShrincsSignForsSecretStore.cycles tree)) 24561 := by
  have hp := ShrincsSignForsSiblingLoop.execute_thirteen hash tree s hs.path
    ((fuel+ShrincsSignForsSecretStore.steps tree)+803)
  have hh := execute_hash hash tree s hs (fuel+ShrincsSignForsSecretStore.steps tree)
  unfold path at hh
  rw [show fuel+22118724+803+ShrincsSignForsSecretStore.steps tree =
      ((fuel+ShrincsSignForsSecretStore.steps tree)+803)+22118724 by omega,
    hp, hh, (store_steps hash tree s hs).execute, evalWithAnswerFn_map, charge_charge, charge_charge]
  simp only [Nat.add_assoc]

theorem next_ready (hash : Hash) (tree : Fin 9) (s : MachineState) :
    Ready ⟨tree.val+1,by omega⟩ (result hash ⟨tree.val,by omega⟩ s) := by
  let t : Fin 10 := ⟨tree.val,by omega⟩
  have hc := ShrincsSignForsSecretStore.constants t (hashed hash t s)
  have hn := ShrincsSignForsSecretStore.next_arguments tree (hashed hash t s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hc.1, hn.1, hn.2.1, hc.2.2.1, hn.2.2.2.2, ?_, ?_⟩
    · intro _; exact hn.2.2.2.1
    · change (result hash t s).pc = 7268
      rw [result, ShrincsSignForsSecretStore.pc, ShrincsSignForsSecretStore.stop, if_pos tree.isLt]
  · exact ShrincsSignForsSecretStore.next_counter t _
  · exact ShrincsSignForsSecretStore.next_pointer t _
  · exact hc.2.1
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2
  · exact hn.2.2.1

theorem result_pc (hash : Hash) (tree : Fin 10) (s : MachineState) :
    (result hash tree s).pc = ShrincsSignForsSecretStore.stop tree :=
  ShrincsSignForsSecretStore.pc tree _

end ShrincsGolfCandidate.ShrincsSignForsSigningIteration
#print axioms ShrincsGolfCandidate.ShrincsSignForsSigningIteration.execute_iteration
