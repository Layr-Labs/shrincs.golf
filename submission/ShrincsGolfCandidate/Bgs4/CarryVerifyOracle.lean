import ShrincsGolfCandidate.Bgs4.CarryOracle

namespace ShrincsGolfCandidate.Bgs4.CarryVerifyOracle
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Budgets CarryOracle
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
attribute [local irreducible] bgsGuardChainM bgsVerifyOwnerClimbM bgsVerifyLeafNodeM bgsVerifyLayerM
  bgsVerifyLayersM bgsVerifyMerkleM bgsVerifyFtsM authClimbM verifyLeafM verifyLeafM.goChains
  chainM verifyHtLoop htVf resolveHWots

private theorem circuit_other {α : Type} {p : OracleComp HashSpec α}
    (hp : OnlyQueries (fun q => queryTag q = TAG_CIRCUIT) p) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) p :=
  onlyQueries_mono (fun q hq => by rw [hq]; decide) hp

theorem only_owner (pos layer owner : Nat) (cw : BgsDigits) (sig : List Node) :
    ∀ rem h0 idx st, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG)
      (bgsVerifyOwnerClimbM pos layer owner cw sig rem h0 idx st) := by
  intro rem
  induction rem with
  | zero => intros; simp only [bgsVerifyOwnerClimbM]; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro h0 idx st
    unfold bgsVerifyOwnerClimbM
    apply onlyQueries_bind (circuit_other (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _))
    intro gc
    apply onlyQueries_bind (circuit_other (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _))
    intro gs
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery,wireBgsNode,queryTag_wireCircuit]; decide
    · intro ans; exact ih _ _ _

theorem only_bgsLeaf (pos layer owner leaf : Nat) (ge : Node) (cr : Option (BitVec 256)) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (bgsVerifyLeafNodeM pos layer owner leaf ge cr) := by
  cases cr with
  | none => simp only [bgsVerifyLeafNodeM]; exact onlyQueries_pure _ _
  | some cr =>
    unfold bgsVerifyLeafNodeM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery,wireBgsLeaf,queryTag_wireCircuit]; decide
    · intro ans; exact onlyQueries_pure _ _

theorem only_bgsLayer (pos layer owner leaf : Nat) (cw : BgsDigits) (cr : Option (BitVec 256)) (sig : List Node) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (bgsVerifyLayerM pos layer owner leaf cw cr sig) := by
  unfold bgsVerifyLayerM
  exact onlyQueries_bind (circuit_other (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _)) fun ge =>
    onlyQueries_bind (only_bgsLeaf _ _ _ _ _ _) fun nd =>
    onlyQueries_bind (only_owner _ _ _ _ _ _ _ _ _) fun res => onlyQueries_pure _ _

theorem only_layers (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem cr, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (bgsVerifyLayersM gd nodes rem cr) := by
  intro rem
  induction rem with
  | zero => intros; simp only [bgsVerifyLayersM]; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro cr
    unfold bgsVerifyLayersM
    exact onlyQueries_bind (only_bgsLayer _ _ _ _ _ _ _) fun ans => ih _

theorem only_bgsMerkle (pos : Nat) : ∀ auth h idx cur,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (bgsVerifyMerkleM pos h idx auth cur) := by
  intro auth
  induction auth with
  | nil => intros; simp only [bgsVerifyMerkleM]; exact onlyQueries_pure _ _
  | cons n ns ih =>
    intro h idx cur
    unfold bgsVerifyMerkleM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery,wireBgsMerkle,queryTag_wireCircuit]; decide
    · intro ans; exact ih _ _ _

theorem only_fts (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (bgsVerifyFtsM gd nodes) := by
  unfold bgsVerifyFtsM
  exact onlyQueries_bind (only_layers _ _ _ _) fun cr =>
    onlyQueries_bind (only_bgsMerkle _ _ _ _ _) fun ans => onlyQueries_pure _ _

theorem only_auth (l tree : Nat) : ∀ auth h idx cur,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (authClimbM l tree h idx auth cur) := by
  intro auth
  induction auth with
  | nil => intros; simp only [authClimbM]; exact onlyQueries_pure _ _
  | cons n ns ih =>
    intro h idx cur
    unfold authClimbM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery,wireH,queryTag_wireCircuit]; decide
    · intro ans; exact ih _ _ _

theorem only_chains (l tree leaf : Nat) (vf : Nat → Nat) (maxStep : Nat) : ∀ chains ci acc,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (verifyLeafM.goChains l tree leaf vf maxStep ci chains acc) := by
  intro chains
  induction chains with
  | nil => intros; simp only [verifyLeafM.goChains]; exact onlyQueries_pure _ _
  | cons n ns ih =>
    intro ci acc
    unfold verifyLeafM.goChains
    exact onlyQueries_bind (circuit_other (onlyQueries_chainM _ _ _ _ _ _ _)) fun nd => ih _ _

theorem only_leaf (l tree leaf : Nat) (vf : Nat → Nat) (chains : List Node) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (verifyLeafM l tree leaf vf chains) := by
  unfold verifyLeafM
  apply onlyQueries_bind (only_chains _ _ _ _ _ _ _ _)
  intro ends
  rw [onlyQueries_hQuery,wireWotsLeaf,queryTag_wireCircuit]; decide

theorem only_resolve (l tree leaf c0 : Nat) (cur : Node × Node) : ∀ rem k,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (resolveHWots l tree leaf c0 cur rem k) := by
  intro rem
  induction rem with
  | zero => intros; simp only [resolveHWots]; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro k
    unfold resolveHWots
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, queryTag_wireHWots]; decide
    · intro ans
      split
      · exact onlyQueries_pure _ _
      · exact ih _

theorem only_ht (p : ParsedSig) : ∀ rem pos cur,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (verifyHtLoop p rem pos cur) := by
  intro rem
  induction rem with
  | zero => intros; simp only [verifyHtLoop]; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro pos cur
    unfold verifyHtLoop
    apply onlyQueries_bind
    · exact only_resolve _ _ _ _ _ _ _
    · intro ans
      split
      · exact onlyQueries_pure _ _
      · try dsimp only
        split
        · exact onlyQueries_pure _ _
        · try dsimp only
          apply onlyQueries_bind (only_leaf _ _ _ _ _)
          intro la
          try dsimp only
          split
          · exact onlyQueries_bind (only_auth _ _ _ _ _ _) fun top => ih _ _
          · exact onlyQueries_bind (only_auth _ _ _ _ _ _) fun top => onlyQueries_pure _ _

theorem eval_fts (nodes : HMsgCarry.TopPair) (h : Hash) (gd : GoodDigest) (ns : Fin TOTAL_NODES → Node) :
    evalWithAnswerFn (twistHash nodes h) (bgsVerifyFtsM gd ns) = evalWithAnswerFn h (bgsVerifyFtsM gd ns) :=
  eval_other nodes h _ (only_fts gd ns)

theorem eval_ht (nodes : HMsgCarry.TopPair) (h : Hash) (p : ParsedSig) (rem pos : Nat) (cur : Node × Node) :
    evalWithAnswerFn (twistHash nodes h) (verifyHtLoop p rem pos cur) = evalWithAnswerFn h (verifyHtLoop p rem pos cur) :=
  eval_other nodes h _ (only_ht p rem pos cur)

theorem eval_keygen (nodes : HMsgCarry.TopPair) (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn (twistHash nodes h) (keygenIdeal sk) = evalWithAnswerFn h (keygenIdeal sk) := by
  unfold keygenIdeal
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rw [eval_t01 nodes h _ (onlyQueries_treehashM _ _ _ _ _ _ _)]

end ShrincsGolfCandidate.Bgs4.CarryVerifyOracle
