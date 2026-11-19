import ShrincsGolfCandidate.ShrincsSignForsTreeExecution
import ShrincsGolfCandidate.ShrincsSignForsSiblingStore

/-! Generate and store one signing FORS authentication node. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure Invariant (tree : Fin 10) (height : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  counter : s.getReg .x18 = BitVec.ofNat 64 height
  pointer : s.getReg .x20 = BitVec.ofNat 64 (263+224*tree.val+16*height)
  limit : s.getReg .x23 = 13
  returnAddress : s.getReg .x1 = 5468
  argument : height < 13 → s.getReg .x12 = BitVec.ofNat 64 height
  pc : s.pc = if height < 13 then 7268 else 5600

def called (hash : Hash) (height : Fin 13) (s : MachineState) : MachineState :=
  ShrincsSignForsTreeCaller.run hash height.val 0 s

def result (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState) : MachineState :=
  (ShrincsSignForsSiblingStore.frame tree height).toState (called hash height s)

theorem called_restores (hash : Hash) (height : Fin 13) (s : MachineState) :
    ShrincsSignForsTreeCaller.Restores 0 s (called hash height s) :=
  ShrincsSignForsTreeCaller.restores hash height.val 0 (by have := height.isLt; dsimp; omega) s

theorem called_pc (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hs : Invariant tree height.val s) : (called hash height s).pc = 5468 := by
  rw [(called_restores hash height s).pc, hs.returnAddress]
  rfl

theorem called_counter (hash : Hash) (height : Fin 13) (s : MachineState) :
    (called hash height s).getReg .x18 = s.getReg .x18 := by
  simpa only [ShrincsSignForsLeaf.savedReg] using
    (called_restores hash height s).registers (⟨5,by decide⟩ : Fin 9)

theorem called_pointer (hash : Hash) (height : Fin 13) (s : MachineState) :
    (called hash height s).getReg .x20 = s.getReg .x20 := by
  simpa only [ShrincsSignForsLeaf.savedReg] using
    (called_restores hash height s).registers (⟨3,by decide⟩ : Fin 9)

theorem called_limit (hash : Hash) (height : Fin 13) (s : MachineState) :
    (called hash height s).getReg .x23 = s.getReg .x23 := by
  simpa only [ShrincsSignForsLeaf.savedReg] using
    (called_restores hash height s).registers (⟨0,by decide⟩ : Fin 9)

theorem store_steps (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hs : Invariant tree height.val s) :
    Steps ShrincsMachine.signImage (called hash height s)
      (ShrincsSignForsSiblingStore.count height) (ShrincsSignForsSiblingStore.count height)
      (result hash tree height s) := by
  have h := ShrincsSignForsSiblingStore.steps tree height (called hash height s)
  rw [ShrincsSignForsSiblingStore.entry_eq tree height _ (called_pc hash tree height s hs)
    ((called_counter hash height s).trans hs.counter)
    ((called_pointer hash height s).trans hs.pointer)
    ((called_limit hash height s).trans hs.limit)] at h
  exact h

theorem execute_iteration (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hs : Invariant tree height.val s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+ShrincsSignForsTreeExecution.steps height.val+ShrincsSignForsSiblingStore.count height) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash tree height s))).charge
        (ShrincsSignForsTreeExecution.cycles height.val+ShrincsSignForsSiblingStore.count height)
        (ShrincsSignForsTreeExecution.blocks height.val) := by
  have hp : s.pc = 7268 := by simpa only [if_pos height.isLt] using hs.pc
  have ht := ShrincsSignForsTreeExecution.execute_tree hash height.val 0
    (by have := height.isLt; dsimp; omega) s hp hs.stack (hs.argument height.isLt)
    (fuel+ShrincsSignForsSiblingStore.count height)
  have he := (store_steps hash tree height s hs).execute fuel
  unfold called at he
  rw [show fuel+ShrincsSignForsTreeExecution.steps height.val+ShrincsSignForsSiblingStore.count height =
      (fuel+ShrincsSignForsSiblingStore.count height)+ShrincsSignForsTreeExecution.steps height.val by omega,
    ht, he, evalWithAnswerFn_map, charge_charge, Nat.add_zero]

theorem next_invariant (hash : Hash) (tree : Fin 10) (height : Fin 13) (s : MachineState)
    (hs : Invariant tree height.val s) : Invariant tree (height.val+1) (result hash tree height s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ShrincsSignForsSiblingStore.stack tree height _).trans (called_restores hash height s).sp
  · exact ShrincsSignForsSiblingStore.next_height tree height _
  · rw [result, ShrincsSignForsSiblingStore.next_pointer, ShrincsSignForsSiblingStore.pointer]
    congr 1
  · exact ShrincsSignForsSiblingStore.limit tree height _
  · apply ShrincsSignForsSiblingStore.return_address
    exact ((called_restores hash height s).registers ⟨8,by decide⟩).trans hs.returnAddress
  · intro hn
    have hh : height.val < 12 := by omega
    exact (ShrincsSignForsSiblingStore.next_arguments tree ⟨height.val,hh⟩ _).1
  · rw [result, ShrincsSignForsSiblingStore.pc, ShrincsSignForsSiblingStore.stop]
    by_cases h : height.val < 12
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

end ShrincsGolfCandidate.ShrincsSignForsSiblingIteration
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingIteration.execute_iteration
