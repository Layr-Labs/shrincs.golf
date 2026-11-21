import ShrincsGolfCandidate.ShrincsSignTreeValues
import ShrincsGolfCandidate.ShrincsSignTreeIndices
import ShrincsGolfCandidate.ShrincsSignPairRefinement
/-! Functional correctness of each compiled signing XMSS subtree. -/
namespace ShrincsGolfCandidate.ShrincsSignTreeRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignTreeValues ShrincsSignTreeIndices
open ShrincsKeygenTreeIndices (index_bound children_bound widen_leaf widen_index widen_height double_word right_word)
open ShrincsSignChainResult (seed)
open ShrincsSignTreeCaller (run childDepth)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reference (hash : Hash) (sk : ShrincsSha2.Node) (layer : BitVec 3) (tree : BitVec 36)
    (n i : Nat) : ShrincsSha2.Node :=
  PerfectMerkleTree.merkleRoot
    (SLHDSA.xmssLeaf (ShrincsWotsSecurity.rawPrimitives hash) sk ShrincsMachine.publicSeed (baseAddress layer tree))
    (SLHDSA.xmssNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed (baseAddress layer tree)) n i

theorem reference_zero (hash : Hash) (sk : ShrincsSha2.Node) (layer : BitVec 3) (tree : BitVec 36)
    (i : Nat) (hi : i < 512) :
    reference hash sk layer tree 0 i = SLHDSA.wotsPkGen (ShrincsWotsSecurity.rawPrimitives hash)
      sk ShrincsMachine.publicSeed (ShrincsBoundedAddress.address layer tree 0 (BitVec.ofNat 9 i) 0 0) := by
  rw [reference, PerfectMerkleTree.merkleRoot_zero, SLHDSA.xmssLeaf_eq_wotsPkGen, leaf_address layer tree i hi]

theorem reference_succ (hash : Hash) (sk : ShrincsSha2.Node) (layer : BitVec 3) (tree : BitVec 36)
    (n i : Nat) (hn : n < 9) (hi : i < 512) :
    reference hash sk layer tree (n+1) i =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 2 0 (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 17 i))
        (reference hash sk layer tree n (2*i)) (reference hash sk layer tree n (2*i+1)) := by
  rw [reference, PerfectMerkleTree.merkleRoot_succ, SLHDSA.xmssNodeHash_eq_h,
    parent_address layer tree (n+1) i (by omega) hi]
  rfl

/-- The compiled recursive tree returns the reference node at the supplied bounded address. -/
theorem tree_node (hash : Hash) (n : Nat) (depth : Fin 10) (hn : depth.val+n ≤ 9)
    (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (hlayer : s.getReg .x10 = layer.setWidth 64) (htree : s.getReg .x11 = tree.setWidth 64)
    (i : Nat) (hi : i < 2^(9-n)) (hs : s.getReg .x13 = BitVec.ofNat 64 i) :
    node (run hash n depth s) = reference hash (seed s) layer tree n i := by
  induction n generalizing depth s i with
  | zero =>
    have hib := index_bound 0 i (by omega) hi
    rw [reference_zero hash (seed s) layer tree i hib]
    exact ShrincsSignLeafRefinement.result_node hash depth s layer tree (BitVec.ofNat 9 i)
      hlayer htree (hs.trans (widen_leaf i hib).symm)
  | succ n ih =>
    have hn' : n < 9 := by omega
    have hd : depth.val < 9 := by omega
    have hfit : depth.val+n < 9 := by omega
    have hib := index_bound (n+1) i (by omega) hi
    let height : Fin 9 := ⟨n, hn'⟩
    have hb := children_bound n i hn' hi
    have hdepth : (childDepth depth hd).val+n ≤ 9 := by simp only [childDepth]; omega
    have hargs := ShrincsSignXmssDescent.child_arguments s depth height
    have hls : ((ShrincsSignXmssDescent.left depth height).toState s).getReg .x13 =
        BitVec.ofNat 64 (2*i) := by
      rw [hargs.2.2.2.1, hs, double_word i hib]
    have hrs : (rightEntry hash depth height hd s).getReg .x13 = BitVec.ofNat 64 (2*i+1) := by
      rw [right_child_index hash depth height hd hfit s, hs, right_word i hib]
    have hl : node (leftState hash depth height hd s) =
        reference hash (seed s) layer tree n (2*i) := by
      have h := ih (childDepth depth hd) hdepth ((ShrincsSignXmssDescent.left depth height).toState s)
        (hargs.1.trans hlayer) (hargs.2.1.trans htree) (2*i) hb.1 hls
      rw [descent_seed] at h
      exact h
    have hr : node (rightState hash depth height hd s) =
        reference hash (seed s) layer tree n (2*i+1) := by
      have h := ih (childDepth depth hd) hdepth (rightEntry hash depth height hd s)
        ((right_child_layer hash depth height hd hfit s).trans hlayer)
        ((right_child_tree hash depth height hd hfit s).trans htree) (2*i+1) hb.2 hrs
      rw [right_seed] at h
      exact h
    have hpl : (rightState hash depth height hd s).getReg .x18 = layer.setWidth 64 :=
      (right_parent_layer hash depth height hd hfit s).trans hlayer
    have hpt : (rightState hash depth height hd s).getReg .x9 = tree.setWidth 64 :=
      (right_parent_tree hash depth height hd hfit s).trans htree
    have hf : (rightState hash depth height hd s).getReg .x23 = (BitVec.ofNat 6 (n+1)).setWidth 64 :=
      (right_parent_height hash depth height hd hfit s).trans (widen_height (n+1) (by omega)).symm
    have hindex : (rightState hash depth height hd s).getReg .x8 = (BitVec.ofNat 17 i).setWidth 64 :=
      (right_parent_index hash depth height hd hfit s).trans (hs.trans (widen_index i hib).symm)
    rw [run, dif_pos (show n < 9 ∧ depth.val < 9 from ⟨hn',hd⟩)]
    change node (ShrincsSignPairExecution.result hash depth (rightState hash depth height hd s)) = _
    have hp := ShrincsSignPairRefinement.result_node hash (rightState hash depth height hd s) depth
      layer tree (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 17 i) hpl hpt hf hindex
    rw [saved_left hash depth height hd hfit s] at hp
    change node (ShrincsSignPairExecution.result hash depth (rightState hash depth height hd s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 2 0 (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 17 i))
        (node (leftState hash depth height hd s)) (node (rightState hash depth height hd s)) at hp
    rw [hl, hr] at hp
    exact hp.trans (reference_succ hash (seed s) layer tree n i hn' hib).symm

theorem reference_node (hash : Hash) (sk : ShrincsSha2.Node) (layer : BitVec 3) (tree : BitVec 36)
    (n i : Nat) :
    reference hash sk layer tree n i = SLHDSA.xmssNode (ShrincsWotsSecurity.rawPrimitives hash)
      sk ShrincsMachine.publicSeed (baseAddress layer tree) n i :=
  (SLHDSA.xmssNode_eq_merkleRoot _ _ _ _ _ _).symm
end ShrincsGolfCandidate.ShrincsSignTreeRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignTreeRefinement.tree_node
