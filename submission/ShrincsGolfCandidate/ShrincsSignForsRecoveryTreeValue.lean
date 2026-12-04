import ShrincsGolfCandidate.ShrincsSignForsRecoveryClimb
import ShrincsGolfCandidate.ShrincsSignForsRecoveryLeafValue
import ShrincsGolfCandidate.ShrincsForsRecoveredRoots
/-! The root recovered by the signer from its stored FORS signature component. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryTreeValue
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRecoveryIteration (start trace root)
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsSignForsRecoveryArguments (indexWord)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem setup_input (s : MachineState) (p : Word) (hp : p.toNat < 6000) :
    (ShrincsSignAuthSetup.setup.res.toState s).getMem p = s.getMem p :=
  ShrincsForsAuthInputMemory.preserves_input _ (by shrincs_eval) s p hp

theorem tree_root (hash : Hash) (s : MachineState) (j : Fin 8) (tree : BitVec 36) (leaf : BitVec 9)
    (index : BitVec 19) (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : indexWord s j = index.setWidth 64) :
    ShrincsBytes.unpack (currentNode (root hash s j)) =
      PerfectMerkleTree.climb (SLHDSA.forsNodeHash (ShrincsForsAuthRecovery.publicPrimitives hash)
        ShrincsMachine.publicSeed (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0)) index.toNat
        ((ShrincsForsAuthRecovery.publicPrimitives hash).F ShrincsMachine.publicSeed
          (ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index) (ShrincsSignatureMemory.forsTree s j).sk)
        (ShrincsSignatureMemory.forsTree s j).auth.toList := by
  let b := 256+272*j.val
  let t := start hash s j
  let u := ShrincsSignAuthSetup.setup.res.toState t
  have hs := ShrincsSignAuthSetup.saved_arguments t
  have hf := ShrincsSignForsRecoveryArguments.fields j s (ShrincsSignForsRecoveryIteration.answer hash s j)
  have hp : ShrincsSignAuthBoundedContext.Parameters u 0 tree 3 leaf :=
    ⟨hs.2.1.trans hf.2.2.1, hs.2.2.1.trans (hf.2.2.2.1.trans ht),
     hs.2.2.2.1.trans (by dsimp only [t, ShrincsSignForsRecoveryIteration.start]; rw [hf.2.2.2.2.1]; rfl),
     hs.2.2.2.2.trans (by dsimp only [t, ShrincsSignForsRecoveryIteration.start]; rw [hf.1.trans hl]; exact ShrincsSignAuthSetup.leaf_word _)⟩
  have hm (p : Word) (hp : p.toNat < 6000) : u.getMem p = s.getMem p :=
    (setup_input t p hp).trans (ShrincsSignForsRecoveryArguments.low_memory j s _ p hp)
  have hptr := (ShrincsSignForsRecoveryIteration.start_arguments hash s j).2.2.2.2
  have h := ShrincsSignForsRecoveryClimb.walk_root hash 16 u s b 0 tree leaf index (by decide)
    (ShrincsSignAuthInvariant.setup_invariant b t hptr) (by have := j.isLt; dsimp [b]; omega) hp
    ((ShrincsSignAuthSetup.loop_registers t).2.2.2.2.2.2.2.trans (hf.2.1.trans hi)) hm
  have hx := ShrincsSignAuthExit.preserved_node (trace hash s j).state
  have hroot : currentNode (root hash s j) = _ := (congrArg₂ BitVec.append hx.2 hx.1).trans h
  rw [hroot, ShrincsAuthClimbReference.fors_climb, ShrincsAuthClimbReference.fors_recovery hash tree leaf _ 16 (by decide),
    ShrincsAuthClimbReference.path_eq_ofFn, ShrincsForsAuthRecovery.public_node_hash]
  have hn : currentNode u = currentNode t := rfl
  rw [hn,ShrincsSignForsRecoveryLeafValue.value hash s j tree leaf index ht hl hi]
  rfl

end ShrincsGolfCandidate.ShrincsSignForsRecoveryTreeValue
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryTreeValue.tree_root
