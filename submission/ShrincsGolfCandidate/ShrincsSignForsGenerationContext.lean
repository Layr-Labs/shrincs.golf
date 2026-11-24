import ShrincsGolfCandidate.ShrincsSignForsDecodeSelection
import ShrincsGolfCandidate.ShrincsSignForsGenerationTable
/-! The outer signing loop carries the tree address and the complete decoded index table. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGenerationContext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignForsSigningIteration (result hashed path path_carry)
open ShrincsSignForsDecodeSelection (localIndex local_word address)
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def IndexTable (a : BitVec 256) (s : MachineState) : Prop :=
  ∀ j : Fin 10, localIndex s j = ShrincsForsIndices.indexBits a j

private theorem address_bound (i : Fin 5) : 16776208 ≤ (address i).toNat := by
  have hi := i.isLt
  unfold address
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem before_store (hash : Hash) (j : Fin 10) (s : MachineState) (a : BitVec 256) (ht : IndexTable a s) :
    IndexTable a (hashed hash j s) := by
  intro k
  refine Eq.trans ?_ (ht k)
  rw [local_word, local_word s]
  exact congrArg (fun w : Word => w.extractLsb' (32*(k.val%2)) 32)
    ((ShrincsSignForsGenerationTable.prf _ _ _ (address_bound _)).trans
      (ShrincsSignForsGenerationTable.path hash j 13 0 s _ (address_bound _)))

theorem after_store (hash : Hash) (j : Fin 10) (s : MachineState) (a : BitVec 256) (ht : IndexTable a s) :
    IndexTable a (result hash j s) := by
  intro k
  refine Eq.trans ?_ (ht k)
  rw [local_word, local_word s]
  exact congrArg (fun w : Word => w.extractLsb' (32*(k.val%2)) 32)
    (ShrincsSignForsGenerationTable.iteration hash j s _ (address_bound _))

theorem registers (hash : Hash) (j : Fin 10) (s : MachineState) :
    (result hash j s).getReg .x8 = s.getReg .x8 ∧
    (result hash j s).getReg .x9 = s.getReg .x9 := by
  have frame (t : MachineState) (answer : BitVec 256) :
      (ShrincsSignForsSecret.returned t answer).getReg .x8 = t.getReg .x8 ∧
      (ShrincsSignForsSecret.returned t answer).getReg .x9 = t.getReg .x9 := ⟨rfl,rfl⟩
  have h := ShrincsSignForsLoopRegisters.secret_store_context j (hashed hash j s)
  obtain ⟨h8,h9⟩ := frame (path hash j s) (ShrincsSignForsSigningIteration.answer hash j s)
  exact ⟨h.1.trans (h8.trans (path_carry hash j s 0)), h.2.trans (h9.trans (path_carry hash j s 1))⟩

theorem outer_registers (hash : Hash) (i : Fin 9) (s : MachineState) :
    let j : Fin 10 := ⟨i.val,by omega⟩
    (result hash j s).getReg .x8 = s.getReg .x8 ∧
    (result hash j s).getReg .x9 = s.getReg .x9 := registers hash _ s

theorem next_selected (hash : Hash) (i : Fin 9) (s : MachineState) (a : BitVec 256) (ht : IndexTable a s) :
    (result hash ⟨i.val,by omega⟩ s).getReg .x27 =
      (ShrincsForsDecodedIndices.globalBits a ⟨i.val+1,by omega⟩).setWidth 64 :=
  ShrincsSignForsDecodeSelection.next_selected _ a i (before_store hash _ s a ht _)

end ShrincsGolfCandidate.ShrincsSignForsGenerationContext
#print axioms ShrincsGolfCandidate.ShrincsSignForsGenerationContext.next_selected
