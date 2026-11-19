import ShrincsGolfCandidate.ShrincsSignForsSiblingLoop
import ShrincsGolfCandidate.ShrincsSignForsLoopRegisters

/-! Preserve the outer FORS signing context through every authentication-path iteration. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLoopPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLoopRegisters (reg)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem tree (hash : Hash) (height : Fin 13) (s : MachineState) (i : Fin 9) :
    (ShrincsSignForsSiblingIteration.called hash height s).getReg (reg i) = s.getReg (reg i) := by
  have h := ShrincsSignForsSiblingIteration.called_restores hash height s
  fin_cases i
  · simpa only [reg, ShrincsSignForsLeaf.savedReg] using h.registers (⟨7,by decide⟩ : Fin 9)
  · simpa only [reg, ShrincsSignForsLeaf.savedReg] using h.registers (⟨6,by decide⟩ : Fin 9)
  · simpa only [reg, ShrincsSignForsLeaf.savedReg] using h.registers (⟨4,by decide⟩ : Fin 9)
  · simpa only [reg, ShrincsSignForsLeaf.savedReg] using h.registers (⟨2,by decide⟩ : Fin 9)
  · simpa only [reg, ShrincsSignForsLeaf.savedReg] using h.registers (⟨1,by decide⟩ : Fin 9)
  · simpa only [reg, ShrincsSignForsPairCaller.passthroughReg] using h.untouched (⟨0,by decide⟩ : Fin 4)
  · simpa only [reg, ShrincsSignForsPairCaller.passthroughReg] using h.untouched (⟨1,by decide⟩ : Fin 4)
  · simpa only [reg, ShrincsSignForsPairCaller.passthroughReg] using h.untouched (⟨2,by decide⟩ : Fin 4)
  · simpa only [reg, ShrincsSignForsPairCaller.passthroughReg] using h.untouched (⟨3,by decide⟩ : Fin 4)

theorem iteration (hash : Hash) (j : Fin 10) (height : Fin 13) (s : MachineState) (i : Fin 9) :
    (ShrincsSignForsSiblingIteration.result hash j height s).getReg (reg i) = s.getReg (reg i) :=
  (ShrincsSignForsLoopRegisters.store j height _ i).trans (tree hash height s i)

theorem loop (hash : Hash) (j : Fin 10) (n h : Nat) (s : MachineState) (i : Fin 9) :
    (ShrincsSignForsSiblingLoop.run hash j n h s).getReg (reg i) = s.getReg (reg i) := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignForsSiblingLoop.run]
    split
    · rename_i hh
      exact (ih (h+1) _).trans (iteration hash j ⟨h,hh⟩ s i)
    · rfl

end ShrincsGolfCandidate.ShrincsSignForsLoopPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignForsLoopPreserved.loop
