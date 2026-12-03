import ShrincsGolfCandidate.ShrincsForsAuthRefinement
import ShrincsGolfCandidate.ShrincsForsAuthResult
import ShrincsGolfCandidate.ShrincsForsInputMemory

/-! FORS authentication recovery in the public interpreter and its compiled caller. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthRecovery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsForsAuthResult (Arguments)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

abbrev publicPrimitives (hash : Hash) :=
  ShrincsFullOracle.FixedAnswer.publicPrimitives ShrincsSha2.primitives.core
    (ShrincsRawOracle.answers hash)

theorem public_node_hash (hash : Hash) (pk : ShrincsSha2.Node) (adrs : SLHDSA.Adrs) :
    SLHDSA.forsNodeHash (ShrincsWotsSecurity.rawPrimitives hash) pk adrs =
      SLHDSA.forsNodeHash (publicPrimitives hash) pk adrs := by
  rfl

theorem returned_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (h : Arguments s base tree leaf index) (hb : base+256 ≤ 6000) :
    ShrincsBytes.unpack (currentNode (ShrincsForsAuthExit.epilogue.res.toState
      (ShrincsForsAuthCaller.completed hash s))) =
      PerfectMerkleTree.climb
        (SLHDSA.forsNodeHash (publicPrimitives hash) ShrincsMachine.publicSeed
          (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0))
        index.toNat (ShrincsBytes.unpack (currentNode s))
        (List.ofFn fun i : Fin 16 => ShrincsBytes.unpack (inputNode s base i.val)) := by
  have hs := ShrincsForsAuthSetup.saved_arguments s
  have hp : ShrincsForsAuthParameters.Parameters (ShrincsForsAuthSetup.setup.res.toState s) tree leaf :=
    ⟨hs.2.1.trans h.layer, hs.2.2.1.trans h.treeField,
      (by rw [hs.2.2.2.1, h.typeField]; rfl),
      (by rw [hs.2.2.2.2, h.leafField]; exact BitVec.setWidth_setWidth_of_le leaf (by decide))⟩
  have hr := ShrincsForsAuthRefinement.thirteen_root hash
    (ShrincsForsAuthSetup.setup.res.toState s) base tree leaf index
    (ShrincsForsAuthInvariant.setup_invariant base s h.pointer) hb hp h.indexField
  have hf : (fun i : Fin 16 => ShrincsBytes.unpack
      (inputNode (ShrincsForsAuthSetup.setup.res.toState s) base i.val)) =
      (fun i : Fin 16 => ShrincsBytes.unpack (inputNode s base i.val)) := by
    funext i
    exact congrArg ShrincsBytes.unpack (ShrincsForsAuthResult.setup_sibling s base i hb)
  rw [ShrincsForsAuthResult.setup_node, hf, public_node_hash] at hr
  have he := ShrincsForsAuthExit.preserved_node (ShrincsForsAuthCaller.completed hash s)
  exact (congrArg ShrincsBytes.unpack (congrArg₂ BitVec.append he.2 he.1)).trans hr

theorem start_input (hash : Hash) (s : MachineState) (i : Fin 8)
    (a : Word) (ha : a.toNat < 6000) :
    (ShrincsForsTreeExecution.start hash s i).getMem a = s.getMem a :=
  (ShrincsForsInputMemory.auth_call_input _ a ha).trans
    ((ShrincsForsInputMemory.leaf_returned_input _ _ a ha).trans
      (ShrincsForsInputMemory.leaf_call_input s i a ha))

theorem start_sibling (hash : Hash) (s : MachineState) (i : Fin 8) (j : Fin 16) :
    inputNode (ShrincsForsTreeExecution.start hash s i) (256+272*i.val) j.val =
      inputNode s (256+272*i.val) j.val := by
  unfold inputNode
  apply congrArg₂ BitVec.append
  all_goals
    apply start_input
    simp only [BitVec.toNat_ofNat]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    have := i.isLt
    have := j.isLt
    omega

theorem tree_root (hash : Hash) (s : MachineState) (i : Fin 8)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (ht : s.getReg .x8 = tree.setWidth 64)
    (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ShrincsForsLeafCall.globalIndex s i = index.setWidth 64) :
    ShrincsBytes.unpack (currentNode (ShrincsForsTreeAdvance.returned hash s i)) =
      PerfectMerkleTree.climb
        (SLHDSA.forsNodeHash (publicPrimitives hash) ShrincsMachine.publicSeed
          (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0))
        index.toNat
        (ShrincsBytes.unpack ((ShrincsForsTreeExecution.leafAnswer hash s i).extractLsb' 0 128))
        (List.ofFn fun j : Fin 16 => ShrincsBytes.unpack (inputNode s (256+272*i.val) j.val)) := by
  have hr := returned_root hash (ShrincsForsTreeExecution.start hash s i) (256+272*i.val)
    tree leaf index (ShrincsForsLeafPreserved.auth_arguments s i _ tree leaf index ht hl hi)
    (by have := i.isLt; omega)
  have hn : currentNode (ShrincsForsTreeExecution.start hash s i) =
      (ShrincsForsTreeExecution.leafAnswer hash s i).extractLsb' 0 128 :=
    ShrincsForsLeafPreserved.auth_node s i _
  simp only [hn, start_sibling] at hr
  exact hr

end ShrincsGolfCandidate.ShrincsForsAuthRecovery
#print axioms ShrincsGolfCandidate.ShrincsForsAuthRecovery.tree_root
