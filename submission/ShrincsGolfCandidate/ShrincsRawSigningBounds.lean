/-
Merkle proof structure adapted from VCVio's addressed Merkle query bounds.
Copyright (c) 2026 Nicolas Consigny, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShrincsGolfCandidate.ShrincsRawOracleBounds

/-!
# Conservative signing bounds for every raw oracle response

Binary hashes are charged two blocks even when their address fits in one.
This avoids relying on address reachability outside the top key-generation tree.
-/

namespace ShrincsGolfCandidate.ShrincsRawOracle

open SLHDSA OracleComp

namespace Weighted

variable {ι Y : Type} {s : OracleSpec ι} {weight : ι → Nat}

def treeCost (leaf node h : Nat) : Nat :=
  2^h * leaf + (2^h - 1) * node

def pathCost (leaf node h : Nat) : Nat :=
  (2^h - 1) * leaf + (2^h - h - 1) * node

theorem treeCost_succ (leaf node h : Nat) :
    treeCost leaf node (h+1) = treeCost leaf node h + (treeCost leaf node h + node) := by
  have hp : 0 < 2^h := pow_pos (by decide) _
  have hs : 2 * (2^h - 1) + 1 = 2 * 2^h - 1 := by omega
  unfold treeCost
  rw [pow_succ, Nat.mul_comm (2^h) 2]
  calc
    _ = (2 * 2^h) * leaf + (2 * (2^h - 1) + 1) * node := by rw [hs]
    _ = _ := by ring

theorem pathCost_succ (leaf node h : Nat) :
    pathCost leaf node (h+1) = pathCost leaf node h + treeCost leaf node h := by
  have hp : 0 < 2^h := pow_pos (by decide) _
  have hz : h + 1 ≤ 2^h := by
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ]; omega
  have hl : (2^h - 1) + 2^h = 2 * 2^h - 1 := by omega
  have hn : (2^h - h - 1) + (2^h - 1) = 2 * 2^h - (h+1) - 1 := by omega
  unfold pathCost treeCost
  rw [pow_succ, Nat.mul_comm (2^h) 2, ← hl, ← hn]
  ring

theorem merkleRoot (leaf : Nat → OracleComp s Y) (node : Nat → Nat → Y → Y → OracleComp s Y)
    (l n : Nat) (hl : ∀ i, Bound weight (leaf i) l)
    (hn : ∀ h i x y, Bound weight (node h i x y) n) (h i : Nat) :
    Bound weight (PerfectMerkleTree.merkleRootM leaf node h i) (treeCost l n h) := by
  induction h generalizing i with
  | zero => simpa [treeCost, PerfectMerkleTree.merkleRootM] using hl i
  | succ h ih =>
      rw [treeCost_succ]
      exact bind (ih (2*i)) (fun x => bind (ih (2*i+1)) (fun y => hn (h+1) i x y))

theorem authPath (leaf : Nat → OracleComp s Y) (node : Nat → Nat → Y → Y → OracleComp s Y)
    (l n : Nat) (hl : ∀ i, Bound weight (leaf i) l)
    (hn : ∀ h i x y, Bound weight (node h i x y) n) (h i : Nat) :
    Bound weight (PerfectMerkleTree.intrinsicAuthPathM leaf node i h) (pathCost l n h) := by
  induction h with
  | zero => trivial
  | succ h ih =>
      simpa only [pathCost_succ, PerfectMerkleTree.intrinsicAuthPathM, Nat.add_zero] using bind ih (fun path =>
        bind (m := 0) (merkleRoot leaf node l n hl hn h
          (PerfectMerkleTree.sibling (i / 2^h)))
          (fun root => show Bound weight (pure (path.push root) : OracleComp s _) 0 from trivial))

open BinaryTree AddressedMerkleTree

theorem putativeRoot {shape : Skeleton}
    (nodeHash : SkeletonInternalIndex shape → Y → Y → OracleComp s Y)
    (budget : Nat) (idx : SkeletonLeafIndex shape) (node : Y)
    (proof : List.Vector Y idx.depth)
    (hn : ∀ a x y, Bound weight (nodeHash a x y) budget) :
    Bound weight (getPutativeRootAddressedM nodeHash idx node proof) (idx.depth * budget) := by
  induction idx generalizing node with
  | ofLeaf => trivial
  | ofLeft idx ih =>
      simpa only [getPutativeRootAddressedM, SkeletonLeafIndex.depth, Nat.add_mul, one_mul] using
        bind (ih (nodeHash := fun a => nodeHash (.ofLeft a)) (node := node) (proof := proof.tail)
          (fun a => hn (.ofLeft a))) (fun child => hn .ofInternal child proof.head)
  | ofRight idx ih =>
      simpa only [getPutativeRootAddressedM, SkeletonLeafIndex.depth, Nat.add_mul, one_mul] using
        bind (ih (nodeHash := fun a => nodeHash (.ofRight a)) (node := node) (proof := proof.tail)
          (fun a => hn (.ofRight a))) (fun child => hn .ofInternal proof.head child)

theorem climb (nodeHash : Nat → Nat → Y → Y → OracleComp s Y) (budget idx : Nat)
    (node : Y) (auth : List Y)
    (hn : ∀ h i x y, Bound weight (nodeHash h i x y) budget) :
    Bound weight (PerfectMerkleTree.climbM nodeHash idx node auth) (auth.length * budget) := by
  unfold PerfectMerkleTree.climbM
  simpa using putativeRoot _ budget (SkeletonLeafIndex.ofNat auth.length idx) node
    ⟨auth.reverse, by simp⟩ (fun a x y => hn _ _ x y)

end Weighted

private abbrev core := ShrincsSha2.primitives.core

theorem h_blocks (pk : ShrincsSha2.Node) (adrs : Adrs) (x y : ShrincsSha2.Node) :
    TypedBlockBound (ShrincsFullOracle.h core pk adrs x y) 2 := by
  apply query_blocks
  change (tweakRequest 0 4 pk (core.adrsToKey adrs) ([x,y].flatMap Vector.toList)).blocks ≤ 2
  rcases tweakRequest_block_cases 0 4 pk (core.adrsToKey adrs)
    ([x,y].flatMap Vector.toList) with h | h
  all_goals
    have hlen : ([x,y].flatMap Vector.toList).length = 32 := by simp
    simp only [hlen, ShrincsOracleWire.blocks, Nat.reduceAdd, Nat.reduceDiv] at h
    omega

theorem t10_blocks (pk : ShrincsSha2.Node) (adrs : Adrs) (xs : Vector ShrincsSha2.Node 8) :
    TypedBlockBound (ShrincsFullOracle.tl core pk adrs xs.toList) 4 := by
  apply query_blocks
  have h := (tweakRequest_fixed_blocks 0 4 pk (core.adrsToKey adrs)
    (xs.toList.flatMap Vector.toList)).2.1 (by simp [List.length_flatMap])
  change (tweakRequest 0 4 pk (core.adrsToKey adrs)
    (xs.toList.flatMap Vector.toList)).blocks ≤ 4
  omega

theorem public_bind {α β : Type} (p : OracleComp (publicHashSpec core) α)
    (f : α → OracleComp (publicHashSpec core) β) :
    ShrincsFullOracle.publicProgram core (p >>= f) =
      (ShrincsFullOracle.publicProgram core p >>= fun x => ShrincsFullOracle.publicProgram core (f x)) :=
  simulateQ_bind _ _ _

theorem public_ofFnM {α : Type} {n : Nat} (f : Fin n → OracleComp (publicHashSpec core) α) :
    ShrincsFullOracle.publicProgram core (Vector.ofFnM f) =
      Vector.ofFnM (fun i => ShrincsFullOracle.publicProgram core (f i)) := by
  induction n with
  | zero => simp [ShrincsFullOracle.publicProgram]
  | succ n ih =>
      rw [Vector.ofFnM_succ, public_bind, ih]
      rw [Vector.ofFnM_succ]
      congr 1
      funext xs
      rw [public_bind]
      rfl

theorem public_climb (node : Nat → Nat → core.Y → core.Y →
    OracleComp (publicHashSpec core) core.Y) (idx : Nat)
    (x : core.Y) (auth : List core.Y) :
    ShrincsFullOracle.publicProgram core (PerfectMerkleTree.climbM node idx x auth) =
      PerfectMerkleTree.climbM (fun h i l r => ShrincsFullOracle.publicProgram core (node h i l r))
        idx x auth :=
  PerfectMerkleTree.climbM_natural (simulateQ' _) _ _ (fun _ _ _ _ => rfl) idx x auth

theorem wotsSignature_blocks (msg sk pk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.wotsSignature core msg sk pk adrs) 560 := by
  apply Weighted.ofFnM (budget := 16)
  intro i
  apply Weighted.bind (m := 15) (prf_blocks pk sk _)
  intro start
  apply Weighted.mono (chain_blocks pk _ start 0 _)
  exact chainStepsCore_le core msg _

theorem forsLeaf_blocks (sk pk : ShrincsSha2.Node) (adrs : Adrs) (i : Nat) :
    TypedBlockBound (ShrincsFullOracle.forsLeaf core sk pk adrs i) 2 :=
  Weighted.bind (prf_blocks pk sk _) (fun secret => f_blocks pk _ secret)

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 20000000 in
theorem forsSignature_blocks (msg : List Byte) (sk pk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.forsSignature core msg sk pk adrs) 2096872 := by
  apply Weighted.ofFnM (budget := 262109)
  intro i
  have hp := Weighted.authPath (ShrincsFullOracle.forsLeaf core sk pk adrs)
    (ShrincsFullOracle.forsNode core pk adrs) 2 2 (forsLeaf_blocks sk pk adrs)
    (fun h j x y => h_blocks pk _ x y) 16
    (i.val * 2^16 + forsIdx ShrincsSha2.params msg i.val)
  have hc : Weighted.pathCost 2 2 16 = 262108 := by
    norm_num [Weighted.pathCost, Weighted.treeCost]
  rw [hc] at hp
  apply Weighted.bind (m := 1) hp
  intro path
  exact Weighted.bind (m := 0) (prf_blocks pk sk _)
    (fun secret => show TypedBlockBound (pure (ForsTreeSigCore.mk secret path)) 0 from trivial)

theorem xmssSignature_blocks (msg sk pk : ShrincsSha2.Node) (adrs : Adrs) (idx : Nat) :
    TypedBlockBound (ShrincsFullOracle.xmssSignature core msg sk pk adrs idx) 292834 := by
  have hp := Weighted.authPath (ShrincsFullOracle.xmssLeaf core sk pk adrs)
    (ShrincsFullOracle.xmssNode core pk adrs) 570 2
    (fun i => wotsPk_blocks sk pk _) (fun h j x y => h_blocks pk _ x y) 9 idx
  have hc : Weighted.pathCost 570 2 9 = 292274 := by
    norm_num [Weighted.pathCost, Weighted.treeCost]
  rw [hc] at hp
  apply Weighted.bind (m := 560) hp
  intro path
  exact Weighted.bind (m := 0) (wotsSignature_blocks msg sk pk _)
    (fun sig => show TypedBlockBound (pure (XmssSigCore.mk sig path)) 0 from trivial)

theorem wotsRecovery_blocks (sig : WotsSig ShrincsSha2.params core)
    (msg pk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.publicProgram core
      (wotsPkFromSigM core sig msg pk adrs)) 535 := by
  unfold wotsPkFromSigM wotsPkFromSigWith
  rw [public_bind]
  apply Weighted.bind (n := 525) (m := 10)
  · unfold wotsPkFromSigTopsWith
    rw [public_ofFnM]
    apply Weighted.ofFnM (budget := 15)
    intro i
    exact Weighted.mono (chain_blocks pk _ _ _ _) (Nat.sub_le _ _)
  · intro tops
    exact t35_blocks pk _ tops

theorem recovery_blocks (msg pk : ShrincsSha2.Node) (adrs : Adrs) (idx : Nat)
    (sig : XmssSig ShrincsSha2.params core) :
    TypedBlockBound (ShrincsFullOracle.publicProgram core
      (xmssPkFromSigM core idx sig msg pk adrs)) 553 := by
  unfold xmssPkFromSigM xmssPkFromSigWith
  rw [public_bind]
  apply Weighted.bind (m := 18) (wotsRecovery_blocks sig.wots msg pk _)
  intro leaf
  rw [public_climb]
  have hb := Weighted.climb (s := TypedSpec) (weight := fun q => (request q).blocks)
    (fun h i l r => ShrincsFullOracle.publicProgram core
      (xmssNodeHashWith (PublicHash.h core pk) adrs h i l r))
    2 idx leaf sig.auth.toList (fun h i x y => h_blocks pk (xmssNodeAdrs adrs h i) x y)
  have hc : sig.auth.toList.length * 2 = 18 := by simp; rfl
  rw [hc] at hb
  exact hb

theorem forsRecovery_blocks (sig : ForsSigCore ShrincsSha2.params core) (md : List Byte)
    (pk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.publicProgram core (forsPkFromSigM core sig md pk adrs)) 268 := by
  unfold forsPkFromSigM forsPkFromSigWith
  rw [public_bind]
  apply Weighted.bind (n := 264) (m := 4)
  · rw [public_ofFnM]
    apply Weighted.ofFnM (budget := 33)
    intro i
    rw [public_bind]
    apply Weighted.bind (m := 32) (f_blocks pk _ _)
    intro leaf
    rw [public_climb]
    have hb := Weighted.climb (s := TypedSpec) (weight := fun q => (request q).blocks)
      (fun h j l r => ShrincsFullOracle.publicProgram core
        (forsNodeHashWith (PublicHash.h core pk) adrs h j l r))
      2 (i.val * 2^ShrincsSha2.params.a + forsIdx ShrincsSha2.params md i.val)
      leaf (sig[i.val]).auth.toList (fun h j x y => h_blocks pk (forsNodeAdrs adrs h j) x y)
    have hc : (sig[i.val]).auth.toList.length * 2 = 32 := by simp; rfl
    rw [hc] at hb
    exact hb
  · intro roots
    exact t10_blocks pk _ roots

end ShrincsGolfCandidate.ShrincsRawOracle
