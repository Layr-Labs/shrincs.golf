import ShrincsGolfCandidate.ShrincsSignForsRecoveryLeaf
import ShrincsGolfCandidate.ShrincsSignForsRecoveryStore
import ShrincsGolfCandidate.ShrincsSignAuthRoutine

/-! Recover one complete FORS root and store it in the root array. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthCost (Trace walk)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Invariant (n : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  signature : s.getReg .x18 = BitVec.ofNat 64 (240+224*n)
  indexBase : s.getReg .x20 = BitVec.ofNat 64 (8192*n)
  counter : s.getReg .x21 = BitVec.ofNat 64 (4*n)
  rootPointer : s.getReg .x22 = BitVec.ofNat 64 (16776431+16*n)
  indices : s.getReg .x23 = 16776208
  kind : s.getReg .x24 = 3
  stride : s.getReg .x25 = 8192
  limit : s.getReg .x26 = 40

def answer (hash : Hash) (s : MachineState) (tree : Fin 10) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((ShrincsSignForsRecoveryLeaf.frame tree).toState s)))

def start (hash : Hash) (s : MachineState) (tree : Fin 10) : MachineState :=
  ShrincsSignForsRecoveryLeaf.returned tree s (answer hash s tree)

def trace (hash : Hash) (s : MachineState) (tree : Fin 10) : Trace :=
  evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState (start hash s tree)))

def root (hash : Hash) (s : MachineState) (tree : Fin 10) : MachineState :=
  ShrincsSignAuthExit.epilogue.res.toState (trace hash s tree).state

def next (hash : Hash) (s : MachineState) (tree : Fin 10) : MachineState :=
  (ShrincsSignForsRecoveryStore.frame tree).toState (root hash s tree)

theorem start_arguments (hash : Hash) (s : MachineState) (tree : Fin 10) :
    (start hash s tree).pc = 9296 ∧
    (start hash s tree).getReg .x2 = 16776128 ∧
    (start hash s tree).getReg .x1 = 5908 ∧
    (start hash s tree).getReg .x13 = 13 ∧
    (start hash s tree).getReg .x12 = BitVec.ofNat 64 (256+224*tree.val) :=
  ShrincsSignForsRecoveryLeaf.returned_arguments tree s _

private theorem leaf_fields (tree : Fin 10) (s : MachineState) (a : BitVec 256) :
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x18 = BitVec.ofNat 64 (240+224*tree.val) ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x20 = s.getReg .x20 ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x21 = BitVec.ofNat 64 (4*tree.val) ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x22 = s.getReg .x22 ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x23 = 16776208 ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x24 = 3 ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x25 = s.getReg .x25 ∧
    (ShrincsSignForsRecoveryLeaf.returned tree s a).getReg .x26 = s.getReg .x26 := by
  fin_cases tree <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem root_register (hash : Hash) (s : MachineState) (tree : Fin 10) (r : Fin 13) :
    (root hash s tree).getReg (ShrincsSignAuthExit.savedReg r) =
      (start hash s tree).getReg (ShrincsSignAuthExit.savedReg r) :=
  ShrincsSignAuthCaller.caller_registers hash (start hash s tree) (256+224*tree.val)
    (start_arguments hash s tree).2.2.2.2 r

theorem root_pc (hash : Hash) (s : MachineState) (tree : Fin 10) :
    (root hash s tree).pc = 5908 := by
  have h := ShrincsSignAuthCaller.caller_pc hash (start hash s tree) (256+224*tree.val)
    (start_arguments hash s tree).2.2.2.2
  rw [(start_arguments hash s tree).2.2.1] at h
  exact h

theorem root_invariant (hash : Hash) (s : MachineState) (tree : Fin 10)
    (h : Invariant tree.val s) : Invariant tree.val (root hash s tree) := by
  have hf := leaf_fields tree s (answer hash s tree)
  change (start hash s tree).getReg .x18 = _ ∧ _ at hf
  constructor
  · exact ShrincsSignAuthExit.restored_stack _
      (ShrincsSignAuthCaller.completed_invariant hash (start hash s tree) (256+224*tree.val)
        (start_arguments hash s tree).2.2.2.2).stack
  · have hr : (root hash s tree).getReg .x18 = (start hash s tree).getReg .x18 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨9,by decide⟩ : Fin 13)
    exact hr.trans (hf.1)
  · have hr : (root hash s tree).getReg .x20 = (start hash s tree).getReg .x20 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨7,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.1.trans h.indexBase)
  · have hr : (root hash s tree).getReg .x21 = (start hash s tree).getReg .x21 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨6,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.2.1)
  · have hr : (root hash s tree).getReg .x22 = (start hash s tree).getReg .x22 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨5,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.2.2.1.trans h.rootPointer)
  · have hr : (root hash s tree).getReg .x23 = (start hash s tree).getReg .x23 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨4,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.2.2.2.1)
  · have hr : (root hash s tree).getReg .x24 = (start hash s tree).getReg .x24 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨3,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.2.2.2.2.1)
  · have hr : (root hash s tree).getReg .x25 = (start hash s tree).getReg .x25 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨2,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.2.2.2.2.2.1.trans h.stride)
  · have hr : (root hash s tree).getReg .x26 = (start hash s tree).getReg .x26 := by
      simpa only [ShrincsSignAuthExit.savedReg] using root_register hash s tree (⟨1,by decide⟩ : Fin 13)
    exact hr.trans (hf.2.2.2.2.2.2.2.trans h.limit)

private theorem entry_eq (tree : Fin 10) (s : MachineState) (h : Invariant tree.val s)
    (hp : s.pc = 5812) : (ShrincsSignForsRecoveryLeaf.entry tree).toState s 5812 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first
      | exact h.stack.symm
      | exact h.signature.symm
      | exact h.counter.symm
      | exact h.indices.symm
      | exact h.kind.symm
      | rfl
  · exact hp.symm

private theorem store_entry_eq (tree : Fin 10) (s : MachineState) (h : Invariant tree.val s)
    (hp : s.pc = 5908) : (ShrincsSignForsRecoveryStore.entry tree).toState s 5908 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first
      | exact h.stack.symm
      | exact h.signature.symm
      | exact h.indexBase.symm
      | exact h.counter.symm
      | exact h.rootPointer.symm
      | exact h.indices.symm
      | exact h.kind.symm
      | exact h.stride.symm
      | exact h.limit.symm
      | rfl
  · exact hp.symm

theorem store_steps (hash : Hash) (s : MachineState) (tree : Fin 10) (h : Invariant tree.val s) :
    Steps ShrincsMachine.signImage (root hash s tree) 35 35 (next hash s tree) := by
  have hs := ShrincsSignForsRecoveryStore.frame_steps tree (root hash s tree)
  rw [store_entry_eq tree _ (root_invariant hash s tree h) (root_pc hash s tree)] at hs
  exact hs

theorem iteration_bounds (hash : Hash) (s : MachineState) (tree : Fin 10) :
    (trace hash s tree).steps+892 ≤ 15153 ∧ (trace hash s tree).cycles+1191 ≤ 19339 := by
  have h := ShrincsSignAuthCost.thirteen_bounds hash
    (ShrincsSignAuthSetup.setup.res.toState (start hash s tree))
  change (trace hash s tree).steps ≤ 14261 ∧ (trace hash s tree).cycles ≤ 18148 at h
  exact ⟨by omega, by omega⟩

theorem execute_from_invariant (hash : Hash) (s : MachineState) (tree : Fin 10)
    (h : Invariant tree.val s) (hp : s.pc = 5812) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+15153) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+14261-(trace hash s tree).steps) (next hash s tree))).charge
        ((trace hash s tree).cycles+1191) 14 := by
  have hl := ShrincsSignForsRecoveryLeaf.execute_leaf tree s ((fuel+35)+14303)
  rw [entry_eq tree s h hp] at hl
  rw [show fuel+15153 = ((fuel+35)+14303)+815 by omega, hl,
    evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage ((fuel+35)+14303)
    (start hash s tree))).charge 1114 1 = _
  have ha := start_arguments hash s tree
  have hb : 256+224*tree.val+208 ≤ 6000 := by have hi := tree.isLt; omega
  have halign : (256+224*tree.val) % 8 = 0 := by fin_cases tree <;> decide
  rw [ShrincsSignAuthRoutine.execute_routine hash (fuel+35) (256+224*tree.val)
    (start hash s tree) ha.1 ha.2.1 ha.2.2.2.1 ha.2.2.2.2 hb halign]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+35+14261-(trace hash s tree).steps) (root hash s tree))).charge
    ((trace hash s tree).cycles+42) 13).charge 1114 1 = _
  have ht := (iteration_bounds hash s tree).1
  rw [show fuel+35+14261-(trace hash s tree).steps =
    (fuel+14261-(trace hash s tree).steps)+35 by omega,
    (store_steps hash s tree h).execute, evalWithAnswerFn_map, charge_charge, charge_charge]
  rw [show 1114 + ((trace hash s tree).cycles+42)+35 =
    (trace hash s tree).cycles+1191 by omega]

theorem next_invariant (hash : Hash) (s : MachineState) (tree : Fin 10) :
    Invariant (tree.val+1) (next hash s tree) := by
  have hc := ShrincsSignForsRecoveryStore.constants tree (root hash s tree)
  have hn := ShrincsSignForsRecoveryStore.next_counters tree (root hash s tree)
  exact ⟨hc.1,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2⟩

theorem next_pc (hash : Hash) (s : MachineState) (tree : Fin 10) :
    (next hash s tree).pc = if tree.val = 9 then 6048 else 5812 := by
  rw [next, ShrincsSignForsRecoveryStore.pc, ShrincsSignForsRecoveryStore.stop]
  have ht := tree.isLt
  split <;> split <;> first | rfl | omega

end ShrincsGolfCandidate.ShrincsSignForsRecoveryIteration
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryIteration.execute_from_invariant
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryIteration.next_invariant
