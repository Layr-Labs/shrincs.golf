import ShrincsGolfCandidate.ShrincsLayerRefinement
import ShrincsGolfCandidate.ShrincsHypertreePosition

/-! Full five-layer recovery from the original loaded signature. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsLayerRefinement (signature publicPrimitives)
open ShrincsHypertreePosition
open SLHDSA.GeneralHypertree (recoverFromPosition)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

theorem signature_memory (s source : MachineState) (layer : Fin 5)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = source.getMem a) :
    signature s layer = signature source layer := by
  unfold signature ShrincsSignatureMemory.xmss
  apply congrArg₂ SLHDSA.XmssSigCore.mk
  all_goals
    apply congrArg Vector.ofFn
    funext i
    apply congrArg ShrincsBytes.unpack
    unfold inputNode
    apply congrArg₂ BitVec.append
    all_goals
      apply hm
      simp only [BitVec.toNat_ofNat]
      apply lt_of_le_of_lt (Nat.mod_le _ _)
      have := layer.isLt
      have := i.isLt
      omega

theorem layer_root (hash : Hash) (s : MachineState) (pos : Position)
    (ht : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val)
    (hk : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val) :
    ShrincsBytes.unpack (currentNode (ShrincsLayerExecution.returned hash s pos.layer)) =
      SLHDSA.xmssPkFromSig (publicPrimitives hash) pos.leaf.val
        (signature s pos.layer) (ShrincsBytes.unpack (currentNode s))
        ShrincsMachine.publicSeed pos.toAdrs := by
  have h := ShrincsLayerRefinement.public_root hash s pos.layer (treeBits pos) (leafBits pos)
    (ht.trans (tree_word pos).symm) (hk.trans (leaf_word pos).symm)
  have ha : ShrincsBoundedAddress.address (BitVec.ofNat 3 pos.layer.val)
      (treeBits pos) 0 0 0 0 = pos.toAdrs := bounded_address pos
  rw [leaf_val, ha] at h
  exact h

theorem iteration_root (hash : Hash) (s : MachineState) (pos : Position)
    (ht : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val)
    (hk : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val) :
    ShrincsBytes.unpack (currentNode (ShrincsLayerIteration.trace hash s pos.layer).state) =
      SLHDSA.xmssPkFromSig (publicPrimitives hash) pos.leaf.val
        (signature s pos.layer) (ShrincsBytes.unpack (currentNode s))
        ShrincsMachine.publicSeed pos.toAdrs := by
  rw [ShrincsLayerIteration.trace, ShrincsLayerInvariant.next, advance_node]
  exact layer_root hash s pos ht hk

theorem returned_tree (hash : Hash) (s : MachineState) (layer : Fin 5) :
    (ShrincsLayerExecution.returned hash s layer).getReg .x8 = s.getReg .x8 :=
  (auth_tree hash _ (2480+704*layer.val) (ShrincsLayerExecution.compressed_pointer hash s layer)).trans
    (ShrincsLayerRefinement.compressed_position hash s layer .x8 (Or.inl rfl))

theorem iteration_position (hash : Hash) (s : MachineState) (pos : Position)
    (hnext : pos.layer.val+1 < 5)
    (ht : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val) :
    (ShrincsLayerIteration.trace hash s pos.layer).state.getReg .x8 =
        BitVec.ofNat 64 (pos.next hnext).tree.val ∧
      (ShrincsLayerIteration.trace hash s pos.layer).state.getReg .x9 =
        BitVec.ofNat 64 (pos.next hnext).leaf.val := by
  have ha := ShrincsLayerAdvance.next_address (ShrincsLayerExecution.returned hash s pos.layer) pos.layer
  have ht' := (returned_tree hash s pos.layer).trans ht
  exact ⟨ha.2.1.trans ((congrArg (fun x : Word => x >>> 9) ht').trans (next_tree_word pos hnext)),
    ha.1.trans ((congrArg (fun x : Word => x &&& 511) ht').trans (next_leaf_word pos hnext))⟩

def signatures (source : MachineState) (pos : Position) (n : Nat)
    (hr : pos.layer.val+n = 5) :
    Vector (SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core) n :=
  Vector.ofFn fun i => signature source ⟨pos.layer.val+i.val, by have := i.isLt; omega⟩

theorem signatures_head (source : MachineState) (pos : Position) (n : Nat)
    (hr : pos.layer.val+(n+1) = 5) :
    (signatures source pos (n+1) hr).head = signature source pos.layer := by
  simp only [signatures, Vector.head, Vector.getElem_ofFn, Nat.add_zero]
  rfl

theorem signatures_tail (source : MachineState) (pos : Position) (n : Nat)
    (hr : pos.layer.val+(n+2) = 5) :
    (signatures source pos (n+2) hr).tail =
      signatures source (pos.next (by change pos.layer.val+1 < 5; omega)) (n+1) (by
        simp only [SLHDSA.LayerPosition.next_layer_val]
        omega) := by
  apply Vector.ext
  intro i hi
  simp [signatures, Vector.tail_eq_cast_extract, SLHDSA.LayerPosition.next_layer_val,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end ShrincsGolfCandidate.ShrincsHypertreeStep
#print axioms ShrincsGolfCandidate.ShrincsHypertreeStep.iteration_root
#print axioms ShrincsGolfCandidate.ShrincsHypertreeStep.iteration_position
