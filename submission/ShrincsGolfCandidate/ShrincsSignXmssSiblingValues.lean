import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsSignForsSignatureValues
import ShrincsGolfCandidate.ShrincsSignXmssSiblingPreserved
import ShrincsGolfCandidate.ShrincsSignTreeRefinement
import ShrincsGolfCandidate.ShrincsSignInputTree
/-! The signer stores each XMSS subtree root at its signature slot and preserves the other words. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssSiblingValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSignatureStoreValues (storedExpr valueReg storedExpr_eval)
open ShrincsSignForsSignatureValues (nodeAt)
open ShrincsSignXmssSiblingIteration (result)
open ShrincsSignXmssSiblingStore (frame)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def slot (j : Fin 5) (k : Nat) : Nat := 3040+704*j.val+16*k

theorem word (j : Fin 5) (k : Fin 9) (s : MachineState) (i : Fin 2) :
    ((frame j k).toState s).getMem (BitVec.ofNat 64 (slot j k.val+8*i.val)) = s.getReg (valueReg i) := by
  have h : readMem {} ⟨none,BitVec.ofNat 64 (slot j k.val+8*i.val)⟩ (frame j k).st.mem =
      some (storedExpr (BitVec.ofNat 64 (slot j k.val+8*i.val)) (valueReg i), []) := by
    fin_cases j <;> fin_cases k <;> fin_cases i <;> shrincs_kernel_rfl
  exact (Result.toState_getMem_of_read _ s h (by simp [Oblig.all])).trans (storedExpr_eval s _ _)

theorem node (j : Fin 5) (k : Fin 9) (s : MachineState) :
    nodeAt ((frame j k).toState s) (slot j k.val) = ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10) := by
  have h0 := word j k s ⟨0,by decide⟩
  have h1 := word j k s ⟨1,by decide⟩
  simp only [Fin.val_mk,Nat.mul_zero,Nat.mul_one,Nat.add_zero,valueReg,
    if_pos (show 0=0 from rfl), if_neg (show ¬1=0 by decide)] at h0 h1
  exact congrArg ShrincsBytes.unpack (congrArg₂ BitVec.append h1 h0)

theorem value (hash : Hash) (j : Fin 5) (k : Fin 9) (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (ht : s.getReg .x10 = layer.setWidth 64) (hl : s.getReg .x11 = tree.setWidth 64)
    (i : Nat) (hi : i < 2^(9-k.val)) (hs : s.getReg .x13 = BitVec.ofNat 64 i) :
    nodeAt (result hash j k s) (slot j k.val) =
      ShrincsSignTreeRefinement.reference hash (ShrincsSignChainResult.seed s) layer tree k.val i :=
  (node j k _).trans (ShrincsSignTreeRefinement.tree_node hash k.val 0 (by have := k.isLt; dsimp; omega) s layer tree ht hl i hi hs)

theorem outside (hash : Hash) (j : Fin 5) (k : Fin 9) (s : MachineState) (p : Word)
    (hp : p.toNat < 6000) (hslot : p.toNat < slot j k.val ∨ slot j k.val+16 ≤ p.toNat) :
    (result hash j k s).getMem p = s.getMem p := by
  have h : ShrincsSignForsStoreMemory.writesWithin (slot j k.val) (frame j k).st.mem = true := by
    fin_cases j <;> fin_cases k <;> shrincs_eval
  exact (ShrincsSignForsStoreMemory.preserves_outside _ _ h _ p hp hslot).trans (ShrincsSignInputTree.tree hash k.val 0 s p hp)

theorem path_outside (hash : Hash) (j : Fin 5) (n i : Nat) (s : MachineState) (p : Word)
    (hp : p.toNat < 6000) (hr : p.toNat < slot j i ∨ slot j (i+n) ≤ p.toNat) :
    (ShrincsSignXmssSiblingLoop.run hash j n i s).getMem p = s.getMem p := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [ShrincsSignXmssSiblingLoop.run]
    split
    · rename_i hi
      unfold slot at hr
      exact (ih (i+1) _ (by unfold slot; omega)).trans
        (outside hash j ⟨i,hi⟩ s p hp (by unfold slot; dsimp; omega))
    · rfl

end ShrincsGolfCandidate.ShrincsSignXmssSiblingValues
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingValues.value
#print axioms ShrincsGolfCandidate.ShrincsSignXmssSiblingValues.path_outside
