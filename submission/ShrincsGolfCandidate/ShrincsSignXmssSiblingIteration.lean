import ShrincsGolfCandidate.ShrincsSignTreeExecution
import ShrincsGolfCandidate.ShrincsSignXmssSiblingStore

/-! Generate and store one signing XMSS authentication node. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingIteration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure Invariant (tree : Fin 5) (height : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  counter : s.getReg .x21 = BitVec.ofNat 64 height
  pointer : s.getReg .x19 = BitVec.ofNat 64 (3047+704*tree.val+16*height)
  limit : s.getReg .x24 = 9
  returnAddress : s.getReg .x1 = 6316
  argument : height < 9 → s.getReg .x12 = BitVec.ofNat 64 height
  pc : s.pc = if height < 9 then 8512 else 6448

def called (hash : Hash) (height : Fin 9) (s : MachineState) : MachineState :=
  ShrincsSignTreeCaller.run hash height.val 0 s

def result (hash : Hash) (tree : Fin 5) (height : Fin 9) (s : MachineState) : MachineState :=
  (ShrincsSignXmssSiblingStore.frame tree height).toState (called hash height s)

theorem called_restores (hash : Hash) (height : Fin 9) (s : MachineState) :
    ShrincsSignTreeCaller.Restores 0 s (called hash height s) :=
  ShrincsSignTreeCaller.restores hash height.val 0 (by have := height.isLt; dsimp; omega) s

theorem called_pc (hash : Hash) (tree : Fin 5) (height : Fin 9) (s : MachineState)
    (hs : Invariant tree height.val s) : (called hash height s).pc = 6316 := by
  rw [(called_restores hash height s).pc, hs.returnAddress]
  rfl

theorem called_counter (hash : Hash) (height : Fin 9) (s : MachineState) :
    (called hash height s).getReg .x21 = s.getReg .x21 := by
  simpa only [ShrincsSignXmssEpilogue.savedReg] using
    (called_restores hash height s).registers (⟨3,by decide⟩ : Fin 10)

theorem called_pointer (hash : Hash) (height : Fin 9) (s : MachineState) :
    (called hash height s).getReg .x19 = s.getReg .x19 := by
  simpa only [ShrincsSignXmssEpilogue.savedReg] using
    (called_restores hash height s).registers (⟨5,by decide⟩ : Fin 10)

theorem called_limit (hash : Hash) (height : Fin 9) (s : MachineState) :
    (called hash height s).getReg .x24 = s.getReg .x24 := by
  simpa only [ShrincsSignXmssEpilogue.savedReg] using
    (called_restores hash height s).registers (⟨0,by decide⟩ : Fin 10)

theorem store_steps (hash : Hash) (tree : Fin 5) (height : Fin 9) (s : MachineState)
    (hs : Invariant tree height.val s) :
    Steps ShrincsMachine.signImage (called hash height s)
      (ShrincsSignXmssSiblingStore.count height) (ShrincsSignXmssSiblingStore.count height)
      (result hash tree height s) := by
  have h := ShrincsSignXmssSiblingStore.steps tree height (called hash height s)
  rw [ShrincsSignXmssSiblingStore.entry_eq tree height _ (called_pc hash tree height s hs)
    ((called_counter hash height s).trans hs.counter)
    ((called_pointer hash height s).trans hs.pointer)
    ((called_limit hash height s).trans hs.limit)] at h
  exact h

theorem execute_iteration (hash : Hash) (tree : Fin 5) (height : Fin 9) (s : MachineState)
    (hs : Invariant tree height.val s) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage
      (fuel+ShrincsSignTreeExecution.steps height.val+ShrincsSignXmssSiblingStore.count height) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash tree height s))).charge
        (ShrincsSignTreeExecution.cycles height.val+ShrincsSignXmssSiblingStore.count height)
        (ShrincsSignTreeExecution.blocks height.val) := by
  have hp : s.pc = 8512 := by simpa only [if_pos height.isLt] using hs.pc
  have ht := ShrincsSignTreeExecution.execute_tree hash height.val 0
    (by have := height.isLt; dsimp; omega) s hp hs.stack (hs.argument height.isLt)
    (fuel+ShrincsSignXmssSiblingStore.count height)
  have he := (store_steps hash tree height s hs).execute fuel
  unfold called at he
  rw [show fuel+ShrincsSignTreeExecution.steps height.val+ShrincsSignXmssSiblingStore.count height =
      (fuel+ShrincsSignXmssSiblingStore.count height)+ShrincsSignTreeExecution.steps height.val by omega,
    ht, he, evalWithAnswerFn_map, charge_charge, Nat.add_zero]

theorem next_invariant (hash : Hash) (tree : Fin 5) (height : Fin 9) (s : MachineState)
    (hs : Invariant tree height.val s) : Invariant tree (height.val+1) (result hash tree height s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ShrincsSignXmssSiblingStore.stack tree height _).trans (called_restores hash height s).sp
  · exact ShrincsSignXmssSiblingStore.next_height tree height _
  · rw [result, ShrincsSignXmssSiblingStore.next_pointer, ShrincsSignXmssSiblingStore.pointer]
    congr 1
  · exact ShrincsSignXmssSiblingStore.limit tree height _
  · apply ShrincsSignXmssSiblingStore.return_address
    exact ((called_restores hash height s).registers ⟨9,by decide⟩).trans hs.returnAddress
  · intro hn
    have hh : height.val < 8 := by omega
    exact (ShrincsSignXmssSiblingStore.next_arguments tree ⟨height.val,hh⟩ _).1
  · rw [result, ShrincsSignXmssSiblingStore.pc, ShrincsSignXmssSiblingStore.stop]
    by_cases h : height.val < 8
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

end ShrincsGolfCandidate.ShrincsSignXmssSiblingIteration
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingIteration.execute_iteration
