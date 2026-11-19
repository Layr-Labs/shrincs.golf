import ShrincsGolfCandidate.ShrincsKeygenTreeValues
import ShrincsGolfCandidate.ShrincsKeygenTreeIndices
import ShrincsGolfCandidate.ShrincsKeygenPairRefinement
/-! Functional correctness of the complete compiled key-generation tree. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTreeRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenTreeValues ShrincsKeygenTreeIndices
open ShrincsKeygenWotsEndpoints (seed)
open ShrincsKeygenTreeCaller (run)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reference (hash : Hash) (sk : ShrincsSha2.Node) (n i : Nat) : ShrincsSha2.Node :=
  PerfectMerkleTree.merkleRoot
    (SLHDSA.xmssLeaf (ShrincsWotsSecurity.rawPrimitives hash) sk ShrincsMachine.publicSeed baseAddress)
    (SLHDSA.xmssNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed baseAddress) n i

theorem reference_zero (hash : Hash) (sk : ShrincsSha2.Node) (i : Nat) (hi : i < 512) :
    reference hash sk 0 i = SLHDSA.wotsPkGen (ShrincsWotsSecurity.rawPrimitives hash)
      sk ShrincsMachine.publicSeed (ShrincsKeygenEncoding.address 0 (BitVec.ofNat 9 i) 0 0) := by
  rw [reference, PerfectMerkleTree.merkleRoot_zero, SLHDSA.xmssLeaf_eq_wotsPkGen, leaf_address i hi]

theorem reference_succ (hash : Hash) (sk : ShrincsSha2.Node) (n i : Nat)
    (hn : n < 9) (hi : i < 512) :
    reference hash sk (n+1) i =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 2 0 (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 17 i))
        (reference hash sk n (2*i)) (reference hash sk n (2*i+1)) := by
  rw [reference, PerfectMerkleTree.merkleRoot_succ, SLHDSA.xmssNodeHash_eq_h,
    parent_address (n+1) i (by omega) hi]
  rfl

/-- Every compiled key-generation subtree equals the corresponding reference subtree. -/
theorem tree_node (hash : Hash) (n : Nat) (hn : n ≤ 9) (s : MachineState)
    (i : Nat) (hi : i < 2^(9-n)) (hs : s.getReg .x11 = BitVec.ofNat 64 i) :
    node (run hash n s) = reference hash (seed s) n i := by
  induction n generalizing s i with
  | zero =>
    have hib := index_bound 0 i (by omega) hi
    rw [reference_zero hash (seed s) i hib]
    exact ShrincsKeygenLeafRefinement.result_node hash s (BitVec.ofNat 9 i)
      (hs.trans (widen_leaf i hib).symm)
  | succ n ih =>
    have hn' : n < 9 := by omega
    have hib := index_bound (n+1) i hn hi
    let height : Fin 9 := ⟨n, hn'⟩
    have hb := children_bound n i hn' hi
    have hls : ((ShrincsKeygenDescent.left height).toState s).getReg .x11 =
        BitVec.ofNat 64 (2*i) := by
      rw [ShrincsKeygenDescent.child_index, hs, double_word i hib]
    have hrs : (rightEntry hash height s).getReg .x11 = BitVec.ofNat 64 (2*i+1) := by
      rw [right_child_index, hs, right_word i hib]
    have hl : node (leftState hash height s) = reference hash (seed s) n (2*i) := by
      have h := ih (by omega) ((ShrincsKeygenDescent.left height).toState s) (2*i) hb.1 hls
      rw [descent_seed] at h
      exact h
    have hr : node (rightState hash height s) = reference hash (seed s) n (2*i+1) := by
      have h := ih (by omega) (rightEntry hash height s) (2*i+1) hb.2 hrs
      rw [right_seed] at h
      exact h
    have hf : (rightState hash height s).getReg .x21 = (BitVec.ofNat 6 (n+1)).setWidth 64 :=
      (right_parent_height hash height s).trans (widen_height (n+1) hn).symm
    have hindex : (rightState hash height s).getReg .x8 = (BitVec.ofNat 17 i).setWidth 64 :=
      (right_parent_index hash height s).trans (hs.trans (widen_index i hib).symm)
    rw [run, dif_pos hn']
    change node (ShrincsKeygenPairExecution.result hash height (rightState hash height s)) = _
    have hp := ShrincsKeygenPairRefinement.result_node hash (rightState hash height s) height
      (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 17 i) hf hindex
    rw [saved_left] at hp
    change node (ShrincsKeygenPairExecution.result hash height (rightState hash height s)) =
      (ShrincsWotsSecurity.rawPrimitives hash).H ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 2 0 (BitVec.ofNat 6 (n+1)) (BitVec.ofNat 17 i))
        (node (leftState hash height s)) (node (rightState hash height s)) at hp
    rw [hl, hr] at hp
    exact hp.trans (reference_succ hash (seed s) n i hn' hib).symm

theorem reference_node (hash : Hash) (sk : ShrincsSha2.Node) (n i : Nat) :
    reference hash sk n i = SLHDSA.xmssNode (ShrincsWotsSecurity.rawPrimitives hash)
      sk ShrincsMachine.publicSeed baseAddress n i :=
  (SLHDSA.xmssNode_eq_merkleRoot _ _ _ _ _ _).symm
end ShrincsGolfCandidate.ShrincsKeygenTreeRefinement
#print axioms ShrincsGolfCandidate.ShrincsKeygenTreeRefinement.tree_node
