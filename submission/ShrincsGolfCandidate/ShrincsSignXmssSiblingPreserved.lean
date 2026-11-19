import ShrincsGolfCandidate.ShrincsSignXmssSiblingLoop
import ShrincsGolfCandidate.ShrincsSignTreeUntouched

/-! Preserve hypertree signing registers and caller memory while generating siblings. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def reg (i : Fin 9) : Reg :=
  match i.val with
  | 0 => .x8
  | 1 => .x9
  | 2 => .x18
  | 3 => .x20
  | 4 => .x22
  | 5 => .x23
  | 6 => .x25
  | 7 => .x26
  | _ => .x27

private theorem store_x8 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x8 = s.getReg .x8 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x9 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x9 = s.getReg .x9 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x18 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x18 = s.getReg .x18 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x20 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x20 = s.getReg .x20 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x22 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x22 = s.getReg .x22 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x23 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x23 = s.getReg .x23 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x25 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x25 = s.getReg .x25 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x26 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x26 = s.getReg .x26 := by
  fin_cases layer <;> fin_cases height <;> rfl

private theorem store_x27 (layer : Fin 5) (height : Fin 9) (s : MachineState) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases layer <;> fin_cases height <;> rfl

theorem store (layer : Fin 5) (height : Fin 9) (s : MachineState) (i : Fin 9) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getReg (reg i) = s.getReg (reg i) := by
  fin_cases i
  · exact store_x8 layer height s
  · exact store_x9 layer height s
  · exact store_x18 layer height s
  · exact store_x20 layer height s
  · exact store_x22 layer height s
  · exact store_x23 layer height s
  · exact store_x25 layer height s
  · exact store_x26 layer height s
  · exact store_x27 layer height s

theorem tree (hash : Hash) (height : Fin 9) (s : MachineState) (i : Fin 9) :
    (ShrincsSignXmssSiblingIteration.called hash height s).getReg (reg i) = s.getReg (reg i) := by
  have h := ShrincsSignXmssSiblingIteration.called_restores hash height s
  fin_cases i
  · simpa only [reg, ShrincsSignXmssEpilogue.savedReg] using h.registers (⟨8,by decide⟩ : Fin 10)
  · simpa only [reg, ShrincsSignXmssEpilogue.savedReg] using h.registers (⟨7,by decide⟩ : Fin 10)
  · simpa only [reg, ShrincsSignXmssEpilogue.savedReg] using h.registers (⟨6,by decide⟩ : Fin 10)
  · simpa only [reg, ShrincsSignXmssEpilogue.savedReg] using h.registers (⟨4,by decide⟩ : Fin 10)
  · simpa only [reg, ShrincsSignXmssEpilogue.savedReg] using h.registers (⟨2,by decide⟩ : Fin 10)
  · simpa only [reg, ShrincsSignXmssEpilogue.savedReg] using h.registers (⟨1,by decide⟩ : Fin 10)
  · simpa only [reg, ShrincsSignTreeUntouched.reg, ShrincsSignXmssSiblingIteration.called] using
      ShrincsSignTreeUntouched.tree hash height.val 0 s (⟨0,by decide⟩ : Fin 3)
  · simpa only [reg, ShrincsSignTreeUntouched.reg, ShrincsSignXmssSiblingIteration.called] using
      ShrincsSignTreeUntouched.tree hash height.val 0 s (⟨1,by decide⟩ : Fin 3)
  · simpa only [reg, ShrincsSignTreeUntouched.reg, ShrincsSignXmssSiblingIteration.called] using
      ShrincsSignTreeUntouched.tree hash height.val 0 s (⟨2,by decide⟩ : Fin 3)

theorem iteration (hash : Hash) (layer : Fin 5) (height : Fin 9) (s : MachineState) (i : Fin 9) :
    (ShrincsSignXmssSiblingIteration.result hash layer height s).getReg (reg i) = s.getReg (reg i) :=
  (store layer height _ i).trans (tree hash height s i)

theorem loop (hash : Hash) (layer : Fin 5) (n h : Nat) (s : MachineState) (i : Fin 9) :
    (ShrincsSignXmssSiblingLoop.run hash layer n h s).getReg (reg i) = s.getReg (reg i) := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignXmssSiblingLoop.run]
    split
    · rename_i hh
      exact (ih (h+1) _).trans (iteration hash layer ⟨h,hh⟩ s i)
    · rfl

theorem store_memory (layer : Fin 5) (height : Fin 9) (s : MachineState) (addr : Word)
    (ha : 6000 ≤ addr.toNat) :
    ((ShrincsSignXmssSiblingStore.frame layer height).toState s).getMem addr = s.getMem addr := by
  apply ShrincsSignStoreMemory.preserves_keys (ShrincsSignXmssSiblingStore.frame layer height) s
    [⟨none, BitVec.ofNat 64 (3048+704*layer.val+16*height.val)⟩,
     ⟨none, BitVec.ofNat 64 (3040+704*layer.val+16*height.val)⟩]
    (by fin_cases layer <;> fin_cases height <;> rfl) 6000 _ addr ha
  intro key hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  all_goals simp only [Addr.eval]
  all_goals fin_cases layer <;> fin_cases height <;> decide

theorem iteration_memory (hash : Hash) (layer : Fin 5) (height : Fin 9)
    (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignXmssSiblingIteration.result hash layer height s).getMem addr = s.getMem addr :=
  (store_memory layer height _ addr (by omega)).trans
    ((ShrincsSignXmssSiblingIteration.called_restores hash height s).memory addr ha)

theorem loop_memory (hash : Hash) (layer : Fin 5) (n h : Nat)
    (s : MachineState) (addr : Word) (ha : 16776128 ≤ addr.toNat) :
    (ShrincsSignXmssSiblingLoop.run hash layer n h s).getMem addr = s.getMem addr := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignXmssSiblingLoop.run]
    split
    · rename_i hh
      exact (ih (h+1) _).trans (iteration_memory hash layer ⟨h,hh⟩ s addr ha)
    · rfl

end ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved.loop
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved.loop_memory
