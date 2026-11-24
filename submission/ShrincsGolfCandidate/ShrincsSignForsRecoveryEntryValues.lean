import ShrincsGolfCandidate.ShrincsSignForsGenerationContext
import ShrincsGolfCandidate.ShrincsSignForsDecodeEntry
import ShrincsGolfCandidate.ShrincsSignForsGeneration
/-! The machine starts its FORS recovery pass with the digest coordinates used in generation. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryEntryValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignForsSigningLoop (run)
open ShrincsSignForsGenerationContext (IndexTable registers after_store)
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem carried (hash : Hash) (n j : Nat) (s : MachineState) (a : BitVec 256) (ht : IndexTable a s) :
    (run hash n j s).getReg .x8 = s.getReg .x8 ∧ (run hash n j s).getReg .x9 = s.getReg .x9 ∧
    IndexTable a (run hash n j s) := by
  induction n generalizing j s with
  | zero => exact ⟨rfl,rfl,ht⟩
  | succ n ih =>
    rw [run]
    split
    · rename_i hj
      let i : Fin 10 := ⟨j,hj⟩
      have h := ih (j+1) (ShrincsSignForsSigningIteration.result hash i s) (after_store hash i s a ht)
      have hr := registers hash i s
      exact ⟨h.1.trans hr.1,h.2.1.trans hr.2,h.2.2⟩
    · exact ⟨rfl,rfl,ht⟩

theorem entry (hash : Hash) (s : MachineState) :
    let a := ShrincsSignForsDecodeEntry.digestAnswer hash s
    let t := ShrincsSignForsGeneration.result hash s
    t.getReg .x8 = (ShrincsForsLoaded.treeBits a).setWidth 64 ∧
    t.getReg .x9 = (ShrincsForsLoaded.leafBits a).setWidth 64 ∧ IndexTable a t := by
  have h := carried hash 10 0 (ShrincsSignForsEntry.result hash s) _ (ShrincsSignForsDecodeEntry.table hash s)
  have p := ShrincsSignForsDecodeEntry.positions hash s
  exact ⟨h.1.trans p.1,h.2.1.trans p.2,h.2.2⟩
end ShrincsGolfCandidate.ShrincsSignForsRecoveryEntryValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryEntryValues.entry
