import ShrincsGolfCandidate.ShrincsSignForsTreeValues
import ShrincsGolfCandidate.ShrincsSignForsTreeIndices
import ShrincsGolfCandidate.ShrincsSignForsPairRefinement
/-! Functional correctness of each compiled signing FORS subtree. -/
namespace ShrincsGolfCandidate.ShrincsSignForsTreeRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsTreeValues ShrincsSignForsTreeIndices
open ShrincsSignChainResult (seed)
open ShrincsSignForsTreeCaller (run childDepth)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def reference (hash : Hash) (sk : ShrincsSha2.Node) (tree : BitVec 36) (leaf : BitVec 9)
    (n i : Nat) : ShrincsSha2.Node :=
  PerfectMerkleTree.merkleRoot
    (SLHDSA.forsLeaf (ShrincsWotsSecurity.rawPrimitives hash) sk ShrincsMachine.publicSeed (baseAddress tree leaf))
    (SLHDSA.forsNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed (baseAddress tree leaf)) n i

theorem reference_zero (hash : Hash) (sk : ShrincsSha2.Node) (tree : BitVec 36) (leaf : BitVec 9)
    (i : Nat) :
    reference hash sk tree leaf 0 i = SLHDSA.forsLeaf (ShrincsWotsSecurity.rawPrimitives hash)
      sk ShrincsMachine.publicSeed (baseAddress tree leaf) i := by
  rw [reference, PerfectMerkleTree.merkleRoot_zero]

theorem reference_succ (hash : Hash) (sk : ShrincsSha2.Node) (tree : BitVec 36) (leaf : BitVec 9)
    (n i : Nat) (hn : n < 15) (hi : i < 524288) :
    reference hash sk tree leaf (n+1) i =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address19 0 tree 3 leaf (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 19 i))
        (reference hash sk tree leaf n (2*i)) (reference hash sk tree leaf n (2*i+1)) := by
  rw [reference, PerfectMerkleTree.merkleRoot_succ, SLHDSA.forsNodeHash_eq_h,
    parent_address tree leaf (n+1) i (by omega) hi]
  rfl

/-- The compiled recursive tree returns the reference node at the supplied bounded address. -/
theorem tree_node (hash : Hash) (n : Nat) (depth : Fin 16) (hn : depth.val+n ≤ 15)
    (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (i : Nat) (hi : i < 2^(19-n)) (hs : s.getReg .x13 = BitVec.ofNat 64 i) :
    node (run hash n depth s) = reference hash (seed s) tree leaf n i := by
  induction n generalizing depth s i with
  | zero =>
    have hib := index_bound 0 i (by omega) hi
    rw [reference_zero]
    have h := ShrincsSignForsLeafRefinement.result_node hash depth s tree leaf (BitVec.ofNat 19 i)
      htree hleaf (hs.trans (widen_index i hib).symm)
    have hidx : (BitVec.ofNat 19 i).toNat = i := Nat.mod_eq_of_lt hib
    rw [hidx] at h
    exact h
  | succ n ih =>
    have hn' : n < 15 := by omega
    have hd : depth.val < 15 := by omega
    have hfit : depth.val+n < 15 := by omega
    have hib := index_bound (n+1) i (by omega) hi
    let height : Fin 15 := ⟨n, hn'⟩
    have hb := children_bound n i hn' hi
    have hdepth : (childDepth depth hd).val+n ≤ 15 := by simp only [childDepth]; omega
    have hargs := ShrincsSignForsDescent.child_arguments s depth height
    have hls : ((ShrincsSignForsDescent.left depth height).toState s).getReg .x13 =
        BitVec.ofNat 64 (2*i) := by
      rw [hargs.2.2.2.2.1, hs, double_word i hib]
    have hrs : (rightEntry hash depth height hd s).getReg .x13 = BitVec.ofNat 64 (2*i+1) := by
      rw [right_child_index hash depth height hd hfit s, hs, right_word i hib]
    have hl : node (leftState hash depth height hd s) =
        reference hash (seed s) tree leaf n (2*i) := by
      have h := ih (childDepth depth hd) hdepth ((ShrincsSignForsDescent.left depth height).toState s)
        (hargs.2.1.trans htree) (hargs.2.2.1.trans hleaf) (2*i) hb.1 hls
      rw [descent_seed] at h
      exact h
    have hr : node (rightState hash depth height hd s) =
        reference hash (seed s) tree leaf n (2*i+1) := by
      have h := ih (childDepth depth hd) hdepth (rightEntry hash depth height hd s)
        ((right_child_tree hash depth height hd hfit s).trans htree)
        ((right_child_leaf hash depth height hd hfit s).trans hleaf) (2*i+1) hb.2 hrs
      rw [right_seed] at h
      exact h
    have hpt : (rightState hash depth height hd s).getReg .x18 = tree.setWidth 64 :=
      (right_parent_tree hash depth height hd hfit s).trans htree
    have hpl : (rightState hash depth height hd s).getReg .x9 = leaf.setWidth 64 :=
      (right_parent_leaf hash depth height hd hfit s).trans hleaf
    have hf : (rightState hash depth height hd s).getReg .x23 = (BitVec.ofNat 6 (n+1)).setWidth 64 :=
      (right_parent_height hash depth height hd hfit s).trans (widen_height (n+1) (by omega)).symm
    have hindex : (rightState hash depth height hd s).getReg .x8 = (BitVec.ofNat 19 i).setWidth 64 :=
      (right_parent_index hash depth height hd hfit s).trans (hs.trans (widen_index i hib).symm)
    rw [run, dif_pos (show n < 15 ∧ depth.val < 15 from ⟨hn',hd⟩)]
    change node (ShrincsSignForsPair.result hash depth (rightState hash depth height hd s)) = _
    have hp := ShrincsSignForsPairRefinement.result_node hash (rightState hash depth height hd s) depth
      tree leaf (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 19 i) hpt hpl hf hindex
    rw [saved_left hash depth height hd hfit s] at hp
    change node (ShrincsSignForsPair.result hash depth (rightState hash depth height hd s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address19 0 tree 3 leaf (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 19 i))
        (node (leftState hash depth height hd s)) (node (rightState hash depth height hd s)) at hp
    rw [hl, hr] at hp
    exact hp.trans (reference_succ hash (seed s) tree leaf n i hn' hib).symm

theorem reference_root (hash : Hash) (sk : ShrincsSha2.Node) (tree : BitVec 36) (leaf : BitVec 9)
    (i : Nat) :
    reference hash sk tree leaf 16 i = SLHDSA.forsRoot (ShrincsWotsSecurity.rawPrimitives hash)
      sk ShrincsMachine.publicSeed (baseAddress tree leaf) i :=
  (SLHDSA.forsRoot_eq_merkleRoot _ _ _ _ _).symm
end ShrincsGolfCandidate.ShrincsSignForsTreeRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignForsTreeRefinement.tree_node
