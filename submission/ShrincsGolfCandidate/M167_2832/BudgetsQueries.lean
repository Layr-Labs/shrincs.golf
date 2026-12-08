import ShrincsGolfCandidate.M167_2832.BudgetsInfra

/-!
# `M167_2832` Budgets: Query Tags, Exact Block Counts, and Path Coverage (`BudgetsQueries.lean`)

Proves:
- `OnlyQueries (fun q => queryTag q < 2)` for `buildL3HeapM`, `bgsSignFtsM`, `htLeafM`, `htLeafSkipM`,
  `htPadLeafM`, `htSubtreeM`.
- Exact block counts for signing:
  - `compBlocks_bgsSignFtsM`: `= 533,310` (`BGS_SIGN_BLOCKS`)
  - `compBlocks_htLeafM`: `= htLeafBlocks ly` (`[932, 932, 1268, 932]`; PIS-2 leaf: 2 PRF calls)
  - `compBlocks_htSubtreeM_pair`: `= htTreeCost ly` (`[895258, 895258, 648458]`)
  - `compBlocks_htLeafSkipM_3`: `= 516` (`htTreeCost 3`)
- `covL l pos q` (`H_wots` queries on layer `l` of `pos`) and `covL_inj`, `prefix_mono`.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

/-! ### 1. `OnlyQueries` Tag Lemmas (`queryTag q < 2` for all PRF / Circuit helpers) -/

theorem onlyQueries_bgsGuardChainM (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsGuard, queryTag_wireCircuit]; decide
    · intro ans; exact ih (start + 1) (bgsGuardRed ri depth start ans)

theorem onlyQueries_bgsGuardWithSave (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) := by
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    exact onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some _ =>
    exact onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_bgsRound11LeavesM (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) (d2 : Nat) :
    ∀ rem acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsRound11LeavesM]
  | succ rem ih =>
    intro acc sv
    unfold bgsRound11LeavesM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsPrf, queryTag_wirePrf]; decide
    · intro _
      apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
      intro _
      apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
      intro _; exact ih _ _

theorem onlyQueries_bgsRoundGLLeavesM (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc
    unfold bgsRoundGLLeavesM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsLeafGL, queryTag_wireCircuit]; decide
    · intro _; exact ih _

theorem onlyQueries_bgsEdgeGuardListM (pos ri owner d cap : Nat) (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) := by
  intro j cur
  induction cur generalizing j with
  | nil => intro _ _; simp [bgsEdgeGuardListM]
  | cons nd rest ih =>
    intro acc sv
    unfold bgsEdgeGuardListM
    exact onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_bgsNodeMergeListM (pos ri owner d : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsNodeMergeListM pos ri owner d p cur acc) := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro _; simp [bgsNodeMergeListM]
  | singleton _ => intro _; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro acc
    unfold bgsNodeMergeListM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsNode, queryTag_wireCircuit]; decide
    · intro _; exact ih _ _

theorem onlyQueries_bgsClimbOwnerM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsClimbOwnerM]
  | succ rem ih =>
    intro k cur edges
    unfold bgsClimbOwnerM
    exact onlyQueries_bind (onlyQueries_bgsEdgeGuardListM _ _ _ _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsNodeMergeListM _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_bgsOwnerTopM (pos ri owner L : Nat) (activeLeaf : Option Nat) (digs : List Nat)
    (cur : List Node) :
    OnlyQueries (fun q => queryTag q < 2) (bgsOwnerTopM pos ri owner L activeLeaf digs cur) := by
  unfold bgsOwnerTopM
  refine onlyQueries_bind (onlyQueries_bgsClimbOwnerM _ _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_bgsEdgeGuardListM _ _ _ _ _ _ _ _ _ _ _) fun x => ?_
  obtain ⟨ends, saved⟩ := x
  dsimp only
  split_ifs
  · exact onlyQueries_bind (onlyQueries_bgsNodeMergeListM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri owner : Nat) (nextRoots : List Node)
    (activeLeaf : Option Nat) (digs : List Nat) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsBuildOwnerM skSeed pos ri owner nextRoots activeLeaf digs) := by
  unfold bgsBuildOwnerM
  dsimp only
  split_ifs
  · exact onlyQueries_bind (onlyQueries_bgsRound11LeavesM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsOwnerTopM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_bind (onlyQueries_bgsRoundGLLeavesM _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_pure _ _) fun _ =>
        onlyQueries_bind (onlyQueries_bgsOwnerTopM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List Node) (digs : List Nat) :
    ∀ rem roots gd eds,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildRoundOwnersM]
  | succ rem ih =>
    intro roots gd eds
    unfold bgsBuildRoundOwnersM
    exact onlyQueries_bind (onlyQueries_bgsBuildOwnerM _ _ _ _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextRoots edgesAcc
    unfold bgsBuildMiddleRoundsM
    exact onlyQueries_bind (onlyQueries_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem onlyQueries_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerklePairM pos k p cur acc) := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton _ => intro _; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro acc
    unfold bgsMerklePairM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsMerkle, queryTag_wireCircuit]; decide
    · intro _; exact ih _ _

theorem onlyQueries_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth,
      OnlyQueries (fun q => queryTag q < 2) (bgsMerkleReduceM pos rem k idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k idx cur auth
    unfold bgsMerkleReduceM
    exact onlyQueries_bind (onlyQueries_bgsMerklePairM _ _ _ _ _) fun _ => ih _ _ _ _

theorem onlyQueries_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries (fun q => queryTag q < 2) (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  exact onlyQueries_bind (onlyQueries_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_bgsBuildMiddleRoundsM _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsBuildRoundOwnersM _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_bgsMerkleReduceM _ _ _ _ _ _) fun _ =>
          onlyQueries_pure _ _

theorem onlyQueries_htChainM (layer tree leaf ch : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q < 2) (htChainM layer tree leaf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [htChainM]
  | succ steps ih =>
    intro start nd
    unfold htChainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireF, queryTag_wireCircuit]; decide
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem onlyQueries_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafOneChainM layer tree lf ch digs sd) := by
  unfold htLeafOneChainM
  cases digs with
  | none => exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | some _ =>
    exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_htLeafChainsM (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (digs : Option WotsDigits) :
    ∀ rem c endsAcc midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafChainsM layer tree lf a0 a1 a2 a3 digs rem c endsAcc midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htLeafChainsM]
  | succ rem ih =>
    intro c endsAcc midsAcc
    unfold htLeafChainsM
    apply onlyQueries_bind (onlyQueries_htLeafOneChainM _ _ _ _ _ _)
    intro x
    rcases x with ⟨e, m⟩
    exact ih _ _ _

theorem onlyQueries_htLeafPairsM (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafPairsM skSeed layer tree lf digs) := by
  unfold htLeafPairsM
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
  · intro _
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
    · intro _; exact onlyQueries_htLeafChainsM _ _ _ _ _ _ _ _ _ _ _ _

theorem onlyQueries_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafM skSeed layer tree lf digs) := by
  unfold htLeafM
  apply onlyQueries_bind (onlyQueries_htLeafPairsM _ _ _ _ _)
  intro _
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide
  · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_htLeafSkipChainsM (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (digs : WotsDigits) :
    ∀ rem c midsAcc,
      OnlyQueries (fun q => queryTag q < 2)
        (htLeafSkipChainsM layer tree lf a0 a1 a2 a3 digs rem c midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafSkipChainsM]
  | succ rem ih =>
    intro c midsAcc
    unfold htLeafSkipChainsM
    dsimp only
    exact onlyQueries_bind (onlyQueries_htChainM _ _ _ _ _ _ _) fun _ => ih _ _

theorem onlyQueries_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafSkipPairsM skSeed layer tree lf digs) := by
  unfold htLeafSkipPairsM
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
  · intro _
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
    · intro _; exact onlyQueries_htLeafSkipChainsM _ _ _ _ _ _ _ _ _ _ _

theorem onlyQueries_htLeafSkipM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : WotsDigits) :
    OnlyQueries (fun q => queryTag q < 2) (htLeafSkipM skSeed layer tree lf digs) :=
  onlyQueries_htLeafSkipPairsM skSeed layer tree lf digs

theorem onlyQueries_htPadLeafM (skSeed : BitVec 128) (layer tree lf : Nat) :
    OnlyQueries (fun q => queryTag q < 2) (htPadLeafM skSeed layer tree lf) := by
  unfold htPadLeafM
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wirePrfHt, queryTag_wirePrf]; decide
  · intro _; rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide

theorem onlyQueries_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat) (digs : WotsDigits)
    (precompSib : Nat) (precompNode : Node) :
    ∀ h base,
      OnlyQueries (fun q => queryTag q < 2)
        (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode h base) := by
  intro h
  induction h with
  | zero =>
    intro base
    unfold htSubtreeM
    split_ifs
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_htPadLeafM _ _ _ _) fun _ => onlyQueries_pure _ _
  | succ h ih =>
    intro base
    unfold htSubtreeM
    apply onlyQueries_bind (ih base)
    intro _
    apply onlyQueries_bind (ih (base + 2 ^ h))
    intro _
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LeavesM skSeed rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc
    unfold buildL3LeavesM
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ =>
        onlyQueries_bind (onlyQueries_pure _ _) fun _ => ih _
    · exact onlyQueries_bind (onlyQueries_htPadLeafM _ _ _ _) fun _ => ih _

theorem onlyQueries_htMerklePairL3M (h : Nat) :
    ∀ idx cur acc, OnlyQueries (fun q => queryTag q < 2) (htMerklePairL3M h idx cur acc) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [htMerklePairL3M]
  | singleton _ => intro _; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro acc
    unfold htMerklePairL3M
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _; exact ih _ _

theorem onlyQueries_buildL3LevelsM :
    ∀ rem h cur acc, OnlyQueries (fun q => queryTag q < 2) (buildL3LevelsM rem h cur acc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [buildL3LevelsM]
  | succ rem ih =>
    intro h cur acc
    unfold buildL3LevelsM
    exact onlyQueries_bind (onlyQueries_htMerklePairL3M _ _ _ _) fun _ => ih _ _ _

theorem onlyQueries_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    OnlyQueries (fun q => queryTag q < 2) (buildL3HeapM skSeed computeRoot) := by
  unfold buildL3HeapM
  apply onlyQueries_bind (onlyQueries_buildL3LeavesM _ _ _)
  intro _
  apply onlyQueries_bind (onlyQueries_buildL3LevelsM _ _ _ _)
  intro _
  cases computeRoot with
  | false => exact onlyQueries_pure _ _
  | true =>
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _; exact onlyQueries_pure _ _

/-! ### 2. Exact Block Counts for `bgsSignFtsM` and `signHtLayerM` -/

abbrev BGS_SIGN_BLOCKS : Nat := 530494

def htLeafBlocks : Nat → Nat
  | 2 => 1268
  | _ => 932

def htSibCost : Nat → Nat
  | 0 => 932
  | 1 => 932
  | 2 => 1268
  | _ => 0

def htTreeCost : Nat → Nat
  | 0 => 895258
  | 1 => 895258
  | 2 => 648458
  | _ => 516

private theorem compBlocks_bgsGuardWithSave (h : Hash) (pos ri owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hs : ∀ v, saveE = some v → v ≤ cap) :
    compBlocks h (bgsGuardWithSave pos ri owner depth nodeIdx cap saveE nd) = cap := by
  unfold bgsGuardWithSave
  cases saveE with
  | none => rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_pure, Nat.add_zero]
  | some v =>
    have hv : v ≤ cap := hs v rfl
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_pure, Nat.add_zero]; omega

private theorem compBlocks_bgsRound11LeavesM (h : Hash) (skSeed : BitVec 128) (pos owner : Nat)
    (activeLeaf : Option Nat) {d2 : Nat} (hd2 : d2 ≤ capL 2) :
    ∀ rem acc sv,
      compBlocks h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv) = 39 * rem ∧
      (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf d2 rem acc sv)).1.length =
        acc.length + 2 * rem := by
  intro rem
  induction rem with
  | zero => intro acc sv; simp [bgsRound11LeavesM]
  | succ rem ih =>
    intro acc sv
    have hs0 : ∀ v, (if activeLeaf = some (2 * (2 - (rem + 1))) then some d2 else none) = some v → v ≤ capL 2 := by
      intro v hv
      split at hv
      · exact Option.some.inj hv ▸ hd2
      · cases hv
    have hs1 : ∀ v, (if activeLeaf = some (2 * (2 - (rem + 1)) + 1) then some d2 else none) = some v → v ≤ capL 2 := by
      intro v hv
      split at hv
      · exact Option.some.inj hv ▸ hd2
      · cases hv
    constructor
    · rw [bgsRound11LeavesM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf,
        compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs0,
        compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs1, (ih _ _).1]
      change 1 + (19 + (19 + 39 * rem)) = 39 * (rem + 1); omega
    · rw [bgsRound11LeavesM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
        (ih _ _).2, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsRoundGLLeavesM (h : Hash) (pos ri owner : Nat) (nextRoots : List Node) :
    ∀ rem acc,
      compBlocks h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc) = rem ∧
      (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextRoots rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [bgsRoundGLLeavesM]
  | succ rem ih =>
    intro acc
    constructor
    · rw [bgsRoundGLLeavesM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeafGL, (ih _).1]; omega
    · rw [bgsRoundGLLeavesM, evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem compBlocks_bgsEdgeGuardListM (h : Hash) (pos ri owner d cap : Nat)
    (sibPos : Option Nat) {ed : Nat} (hed : ed ≤ cap) :
    ∀ j cur acc sv,
      compBlocks h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv) = cur.length * cap ∧
      (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner d cap sibPos ed j cur acc sv)).1.length =
        acc.length + cur.length := by
  intro j cur
  induction cur generalizing j with
  | nil => intro acc sv; simp [bgsEdgeGuardListM]
  | cons nd rest ih =>
    intro acc sv
    have hs : ∀ v, (if sibPos = some j then some ed else none) = some v → v ≤ cap := by
      intro v hv; by_cases hc : sibPos = some j <;> simp [hc] at hv; exact hv ▸ hed
    constructor
    · rw [bgsEdgeGuardListM, compBlocks_bind, compBlocks_bgsGuardWithSave _ _ _ _ _ _ _ _ _ hs,
        (ih (j + 1) _ _).1, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · rw [bgsEdgeGuardListM, evalWithAnswerFn_bind, (ih (j + 1) _ _).2, List.length_cons,
        List.length_cons]; omega

private theorem compBlocks_bgsNodeMergeListM (h : Hash) (pos ri owner d : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsNodeMergeListM pos ri owner d p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner d p cur acc)).length = acc.length + cur.length / 2 := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc; simp [bgsNodeMergeListM]
  | singleton x => intro acc; simp [bgsNodeMergeListM]
  | cons_cons l r rest ih =>
    intro acc
    constructor
    · rw [bgsNodeMergeListM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, (ih (p + 1) _).1,
        List.length_cons, List.length_cons]; omega
    · rw [bgsNodeMergeListM, evalWithAnswerFn_bind, (ih (p + 1) _).2,
        List.length_cons, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsClimbOwnerM (h : Hash) (pos ri owner L : Nat)
    (activeLeaf : Option Nat) (digs : List Nat) (t : Nat)
    (hdigs : ∀ d < L, digs.getD d 0 ≤ bgsRoundCap ri d) :
    ∀ rem k cur edges, k + rem + t = L → cur.length = 2 ^ (rem + t) →
      compBlocks h (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges) =
        ∑ j ∈ Finset.range rem, (2 ^ (rem + t - j) * bgsRoundCap ri (rem + t - 1 - j) + 2 ^ (rem + t - 1 - j)) ∧
      (evalWithAnswerFn h (bgsClimbOwnerM pos ri owner L activeLeaf digs rem k cur edges)).1.length = 2 ^ t := by
  intro rem
  induction rem with
  | zero => intro k cur edges _ hlen; simp [bgsClimbOwnerM, hlen]
  | succ rem ih =>
    intro k cur edges hk hlen
    have hd : L - 1 - k = rem + t := by omega
    have hed : digs.getD (L - 1 - k) 0 ≤ bgsRoundCap ri (L - 1 - k) := hdigs _ (by omega)
    let edgeOut := (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
        (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) (digs.getD (L - 1 - k) 0) 0 cur [] none)).1
    have hE := compBlocks_bgsEdgeGuardListM h pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
      (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) hed 0 cur [] none
    have hELen : edgeOut.length = 2 ^ (rem + t + 1) := by
      rw [hE.2, List.length_nil, Nat.zero_add, hlen, show rem + 1 + t = rem + t + 1 by omega]
    have hM := compBlocks_bgsNodeMergeListM h pos ri owner (L - 1 - k) 0 edgeOut []
    have hMLen : (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner (L - 1 - k) 0 edgeOut [])).length =
        2 ^ (rem + t) := by
      rw [hM.2, List.length_nil, Nat.zero_add, hELen, pow_succ]; omega
    let saved := (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner (L - 1 - k) (bgsRoundCap ri (L - 1 - k))
        (activeLeaf.map fun al => (al / 2 ^ k) ^^^ 1) (digs.getD (L - 1 - k) 0) 0 cur [] none)).2
    have hih := ih (k + 1) (evalWithAnswerFn h (bgsNodeMergeListM pos ri owner (L - 1 - k) 0 edgeOut []))
      (saved.getD 0 :: edges) (by omega) hMLen
    constructor
    · rw [bgsClimbOwnerM, compBlocks_bind, hE.1, hlen, compBlocks_bind, hM.1, hELen, hih.1, hd,
        Finset.sum_range_succ']
      have hsumEq : (∑ x ∈ Finset.range rem,
          (2 ^ (rem + 1 + t - (x + 1)) * bgsRoundCap ri (rem + 1 + t - 1 - (x + 1)) + 2 ^ (rem + 1 + t - 1 - (x + 1)))) =
          ∑ j ∈ Finset.range rem, (2 ^ (rem + t - j) * bgsRoundCap ri (rem + t - 1 - j) + 2 ^ (rem + t - 1 - j)) := by
        apply Finset.sum_congr rfl; intro x _
        rw [show rem + 1 + t - (x + 1) = rem + t - x by omega,
          show rem + 1 + t - 1 - (x + 1) = rem + t - 1 - x by omega]
      rw [hsumEq]
      have hdiv : 2 ^ (rem + t + 1) / 2 = 2 ^ (rem + t) := by rw [pow_succ]; omega
      rw [hdiv, show rem + 1 + t - 0 = rem + t + 1 by omega, show rem + 1 + t - 1 - 0 = rem + t by omega,
        show 2 ^ (rem + 1 + t) = 2 ^ (rem + t + 1) by rw [show rem + 1 + t = rem + t + 1 by omega]]
      omega
    · rw [bgsClimbOwnerM, evalWithAnswerFn_bind, evalWithAnswerFn_bind]
      exact hih.2
private def bgsOwnerBlocks (ri : Nat) : Nat :=
  if ri = 11 then 154 else if ri = 0 then 291 else 190

/-- Length of an owner's `top` output (PR): `[root]` at round `0`, the end pair otherwise. -/
private def bgsTopLen (ri : Nat) : Nat := if ri = 0 then 1 else 2

private theorem compBlocks_bgsOwnerTopM (h : Hash) (pos ri owner L : Nat) (activeLeaf : Option Nat)
    (digs : List Nat) (hL : 1 ≤ L) (hdigs : ∀ d < L, digs.getD d 0 ≤ bgsRoundCap ri d)
    (cur : List Node) (hlen : cur.length = 2 ^ L) :
    compBlocks h (bgsOwnerTopM pos ri owner L activeLeaf digs cur) =
      (∑ j ∈ Finset.range (L - 1), (2 ^ (L - 1 + 1 - j) * bgsRoundCap ri (L - 1 + 1 - 1 - j) +
          2 ^ (L - 1 + 1 - 1 - j))) + 2 * bgsRoundCap ri 0 + (if ri = 0 then 1 else 0) ∧
    (evalWithAnswerFn h (bgsOwnerTopM pos ri owner L activeLeaf digs cur)).1.length = bgsTopLen ri := by
  have hc := compBlocks_bgsClimbOwnerM h pos ri owner L activeLeaf digs 1 hdigs (L - 1) 0 cur []
    (by omega) (by rw [hlen, Nat.sub_add_cancel hL])
  have hed : digs.getD 0 0 ≤ bgsRoundCap ri 0 := hdigs 0 (by omega)
  have hE := compBlocks_bgsEdgeGuardListM h pos ri owner 0 (bgsRoundCap ri 0)
    (activeLeaf.map (fun al => (al / 2 ^ (L - 1)) ^^^ 1)) hed 0
    (evalWithAnswerFn h (bgsClimbOwnerM pos ri owner L activeLeaf digs (L - 1) 0 cur [])).1 [] none
  rw [hc.2] at hE
  have hM := compBlocks_bgsNodeMergeListM h pos ri owner 0 0
    (evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner 0 (bgsRoundCap ri 0)
      (activeLeaf.map (fun al => (al / 2 ^ (L - 1)) ^^^ 1)) (digs.getD 0 0) 0
      (evalWithAnswerFn h (bgsClimbOwnerM pos ri owner L activeLeaf digs (L - 1) 0 cur [])).1 [] none)).1 []
  rw [hE.2] at hM
  have hE2 := hE.2
  cases hq : evalWithAnswerFn h (bgsEdgeGuardListM pos ri owner 0 (bgsRoundCap ri 0)
      (activeLeaf.map (fun al => (al / 2 ^ (L - 1)) ^^^ 1)) (digs.getD 0 0) 0
      (evalWithAnswerFn h (bgsClimbOwnerM pos ri owner L activeLeaf digs (L - 1) 0 cur [])).1 [] none) with
  | mk ends saved =>
  rw [hq] at hM hE2
  dsimp only at hM hE2
  unfold bgsOwnerTopM
  constructor
  · rw [compBlocks_bind, hc.1, compBlocks_bind, hE.1, hq]
    dsimp only
    split_ifs with h0
    · rw [compBlocks_bind, hM.1]; simp [compBlocks_pure, Nat.add_assoc]
    · rw [compBlocks_bind, compBlocks_pure, compBlocks_pure]; simp
  · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, hq]
    dsimp only
    unfold bgsTopLen
    split_ifs with h0
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; simpa using hM.2
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_pure]; simpa using hE2

private theorem gd_roundDigits_le' (gd : GoodDigest) (ri : Nat) :
    ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by
  intro d hd
  by_cases h0 : ri = 0
  · subst h0; exact BgsCode.r0Digit_le gd.rk0 ⟨d, hd⟩
  · by_cases h11 : ri = 11
    · subst h11; exact BgsCode.rLDigit_le gd.rk11 ⟨d, by unfold bgsRoundL at hd; simp at hd; omega⟩
    · have hd4 : d < 4 := by unfold bgsRoundL at hd; simp [h11] at hd; exact hd
      unfold GoodDigest.roundDigits bgsRoundCap
      simp only [h0, h11, ↓reduceIte]
      by_cases hr : ri - 1 < 10
      · rw [dif_pos hr]; exact BgsCode.rMDigit_le (gd.rkM ⟨ri - 1, hr⟩) ⟨d, hd4⟩
      · rw [dif_neg hr]; simp

private theorem gd_round11_d2_le' (gd : GoodDigest) :
    (gd.roundDigits 11).getD 2 0 ≤ capL 2 :=
  BgsCode.rLDigit_le gd.rk11 ⟨2, by decide⟩

private theorem compBlocks_bgsBuildOwnerM (h : Hash) (skSeed : BitVec 128) (pos ri owner : Nat)
    (nextEnds : List Node) (activeLeaf : Option Nat) (gd : GoodDigest) (_hri : ri < 12) :
    compBlocks h (bgsBuildOwnerM skSeed pos ri owner nextEnds activeLeaf (gd.roundDigits ri)) =
      bgsOwnerBlocks ri ∧
    (evalWithAnswerFn h (bgsBuildOwnerM skSeed pos ri owner nextEnds activeLeaf (gd.roundDigits ri))).1.length =
      bgsTopLen ri := by
  have hdigs : ∀ d < bgsRoundL ri, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d :=
    gd_roundDigits_le' gd ri
  unfold bgsBuildOwnerM; dsimp only
  by_cases h11 : ri = 11
  · subst h11
    have hd2 : (gd.roundDigits 11).getD 2 0 ≤ capL 2 := gd_round11_d2_le' gd
    have hl := compBlocks_bgsRound11LeavesM h skSeed pos owner activeLeaf hd2 2 [] none
    have hlen : (evalWithAnswerFn h (bgsRound11LeavesM skSeed pos owner activeLeaf ((gd.roundDigits 11).getD 2 0) 2 [] none)).1.length = 2 ^ 2 := by
      rw [hl.2]; decide
    have ht := compBlocks_bgsOwnerTopM h pos 11 owner 2 activeLeaf _ (by decide) hdigs _ hlen
    simp only [↓reduceIte, bgsRoundL]
    constructor
    · rw [compBlocks_bind, hl.1, compBlocks_bind, ht.1, compBlocks_pure, Nat.add_zero]
      decide
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]; exact ht.2
  · have hl := compBlocks_bgsRoundGLLeavesM h pos ri owner nextEnds 16 []
    have hlen : (evalWithAnswerFn h (bgsRoundGLLeavesM pos ri owner nextEnds 16 [])).length = 2 ^ 4 := by
      rw [hl.2]; decide
    have hL4 : bgsRoundL ri = 4 := by simp [bgsRoundL, h11]
    have hdigs4 : ∀ d < 4, (gd.roundDigits ri).getD d 0 ≤ bgsRoundCap ri d := by simpa [hL4] using hdigs
    have ht := compBlocks_bgsOwnerTopM h pos ri owner 4 activeLeaf _ (by decide) hdigs4 _ hlen
    simp only [h11, ↓reduceIte, bgsRoundL]
    constructor
    · rw [compBlocks_bind, hl.1, compBlocks_bind, compBlocks_pure, Nat.zero_add,
        evalWithAnswerFn_pure, compBlocks_bind, ht.1, compBlocks_pure, Nat.add_zero]
      by_cases h0 : ri = 0
      · subst h0; decide
      · have hcap : ∀ d, bgsRoundCap ri d = capM d := fun d => by simp [bgsRoundCap, h0, h11]
        simp only [hcap, bgsOwnerBlocks, h11, h0, ↓reduceIte]
        decide
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact ht.2

private theorem compBlocks_bgsBuildRoundOwnersM (h : Hash) (skSeed : BitVec 128)
    (pos ri nOwners openOwner targetLeaf : Nat) (nextEnds : List Node) (gd : GoodDigest) (hri : ri < 12) :
    ∀ rem tops g eds,
      compBlocks h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextEnds
          (gd.roundDigits ri) rem tops g eds) = rem * bgsOwnerBlocks ri ∧
      (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextEnds
          (gd.roundDigits ri) rem tops g eds)).1.length = tops.length + rem * bgsTopLen ri := by
  intro rem
  induction rem with
  | zero => intro tops g eds; simp [bgsBuildRoundOwnersM]
  | succ rem ih =>
    intro tops g eds
    constructor
    · rw [bgsBuildRoundOwnersM, compBlocks_bind,
        (compBlocks_bgsBuildOwnerM h skSeed pos ri _ nextEnds _ gd hri).1, (ih _ _ _).1,
        Nat.add_mul, Nat.one_mul]; omega
    · rw [bgsBuildRoundOwnersM, evalWithAnswerFn_bind, (ih _ _ _).2, List.length_append,
        List.length_reverse, (compBlocks_bgsBuildOwnerM h skSeed pos ri _ nextEnds _ gd hri).2,
        Nat.add_mul, Nat.one_mul]; omega

private theorem compBlocks_bgsBuildMiddleRoundsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextEnds edgesAcc, rem ≤ 10 →
      compBlocks h (bgsBuildMiddleRoundsM skSeed gd rem nextEnds edgesAcc) = rem * (256 * 190) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [bgsBuildMiddleRoundsM]
  | succ rem ih =>
    intro nextEnds edgesAcc hrem
    have hri : rem + 1 < 12 := by omega
    have hcb := (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat (rem + 1) 256 (gd.owner (rem + 1))
      (gd.leaf (rem + 1)) nextEnds gd hri 256 [] none []).1
    have hob : bgsOwnerBlocks (rem + 1) = 190 := by
      unfold bgsOwnerBlocks; rw [if_neg (by omega), if_neg (by omega)]
    rw [bgsBuildMiddleRoundsM, compBlocks_bind, hcb, hob, ih _ _ (by omega), Nat.add_mul, Nat.one_mul]
    omega

private theorem compBlocks_bgsMerklePairM (h : Hash) (pos k : Nat) :
    ∀ p cur acc,
      compBlocks h (bgsMerklePairM pos k p cur acc) = cur.length / 2 ∧
      (evalWithAnswerFn h (bgsMerklePairM pos k p cur acc)).length = acc.length + cur.length / 2 := by
  intro p cur
  induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc; simp [bgsMerklePairM]
  | singleton x => intro acc; simp [bgsMerklePairM]
  | cons_cons l r rest ih =>
    intro acc
    constructor
    · rw [bgsMerklePairM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, (ih (p + 1) _).1,
        List.length_cons, List.length_cons]; omega
    · rw [bgsMerklePairM, evalWithAnswerFn_bind, (ih (p + 1) _).2,
        List.length_cons, List.length_cons, List.length_cons]; omega

private theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem k idx cur auth, cur.length = 2 ^ (rem + 1) →
      compBlocks h (bgsMerkleReduceM pos rem k idx cur auth) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro k idx cur auth hlen
    have hp := compBlocks_bgsMerklePairM h pos k 0 cur []
    have hlenNxt : (evalWithAnswerFn h (bgsMerklePairM pos k 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [hp.2, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [bgsMerkleReduceM, compBlocks_bind, hp.1, hlen, ih (k + 1) _ _ _ hlenNxt, pow_succ]
    have hge : 2 ≤ 2 ^ (rem + 1) := by
      have : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    omega

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS := by
  unfold bgsSignFtsM
  rw [compBlocks_bind,
    (compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11)
      [] gd (by decide) 256 [] none []).1]
  rcases evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 11 256 (gd.owner 11) (gd.leaf 11)
      [] (gd.roundDigits 11) 256 [] none []) with ⟨roots11, _, eds11⟩
  dsimp only
  rw [compBlocks_bind, compBlocks_bgsBuildMiddleRoundsM h skSeed gd 10 roots11 eds11 le_rfl]
  rcases evalWithAnswerFn h (bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11) with ⟨roots1, _⟩
  dsimp only
  have hr0 := compBlocks_bgsBuildRoundOwnersM h skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
    roots1 gd (by decide) 16 [] none []
  rw [compBlocks_bind, hr0.1]
  have hlen0 : (evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
      roots1 (gd.roundDigits 0) 16 [] none [])).1.length = 2 ^ (3 + 1) := by
    simpa [bgsTopLen] using hr0.2
  rcases hres0 : evalWithAnswerFn h (bgsBuildRoundOwnersM skSeed gd.posNat 0 16 gd.uInit.val (gd.leaf 0)
      roots1 (gd.roundDigits 0) 16 [] none []) with ⟨roots0, _, _⟩
  rw [hres0] at hlen0; dsimp only at hlen0 ⊢
  rw [compBlocks_bind, show BGS_U_LOG - 1 = 3 by decide,
    compBlocks_bgsMerkleReduceM h gd.posNat 3 0 gd.uInit.val roots0 [] hlen0,
    compBlocks_pure, Nat.add_zero]
  decide

/-! ### 3. Exact Block Counts for `htLeafM`, `htSubtreeM`, and `htLeafSkipM` -/

private theorem compBlocks_htLeafOneChainM (h : Hash) (layer tree lf ch : Nat)
    (digs : Option WotsDigits) (sd : Node)
    (hv : ∀ v, digs = some v → wotsNat v ch ≤ htW layer - 1) :
    compBlocks h (htLeafOneChainM layer tree lf ch digs sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  cases digs with
  | none => rw [compBlocks_bind, compBlocks_htChainM, compBlocks_pure, Nat.add_zero]
  | some v =>
    have hle := hv v rfl
    rw [compBlocks_bind, compBlocks_htChainM, compBlocks_bind, compBlocks_htChainM,
      compBlocks_pure, Nat.add_zero]; omega

private theorem compBlocks_htLeafChainsM (h : Hash) (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    ∀ rem c endsAcc midsAcc, c + rem ≤ htL layer →
      compBlocks h (htLeafChainsM layer tree lf a0 a1 a2 a3 digs rem c endsAcc midsAcc) =
        rem * (htW layer - 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [htLeafChainsM]
  | succ rem ih =>
    intro c endsAcc midsAcc hrem
    rw [htLeafChainsM, compBlocks_bind,
      compBlocks_htLeafOneChainM h layer tree lf c digs _ (fun v hv' => hv v hv' c (by omega))]
    rcases evalWithAnswerFn h (htLeafOneChainM layer tree lf c digs (seedNode (pisStart a0 a1 a2 a3 c)))
      with ⟨e, m⟩
    dsimp only
    rw [ih _ _ _ (by omega), Nat.succ_mul, Nat.add_comm]

private theorem compBlocks_htLeafPairsM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1) :
    compBlocks h (htLeafPairsM skSeed layer tree lf digs) = 2 + htL layer * (htW layer - 1) := by
  unfold htLeafPairsM
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt, compBlocks_bind, compBlocks_hQuery,
    blocks_wirePrfHt, compBlocks_htLeafChainsM h layer tree lf _ _ _ _ digs hv _ _ _ _ (by omega)]
  omega

theorem compBlocks_htLeafM (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) (hv : ∀ v, digs = some v → wotsValidX layer v) :
    compBlocks h (htLeafM skSeed layer tree lf digs) = htLeafBlocks layer := by
  have hv' : ∀ v, digs = some v → ∀ c < htL layer, wotsNat v c ≤ htW layer - 1 := by
    intro v hveq c hc
    have hc22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 layer)
    have hlt := (hv v hveq).1.1 ⟨c, hc22⟩
    have hnat : wotsNat v c = (v ⟨c, hc22⟩).val := by simp [wotsNat, hc22]
    rw [hnat]; omega
  unfold htLeafM
  rw [compBlocks_bind, compBlocks_htLeafPairsM h skSeed layer tree lf digs hv',
    compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure, Nat.add_zero]
  rcases layer with _ | _ | _ | k <;> simp only [htL, htW, htLeafBlocks, WOTS_LEAF_BLOCKS] <;> decide

theorem compBlocks_htLeafSkipM_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat)
    (digs : WotsDigits) (hv : wotsValidX 3 digs) :
    compBlocks h (htLeafSkipM skSeed 3 tree lf digs) = htTreeCost 3 := by
  have hgo : ∀ rem c midsAcc (a0 a1 a2 a3 : BitVec 128),
      compBlocks h (htLeafSkipChainsM 3 tree lf a0 a1 a2 a3 digs rem c midsAcc) =
        ∑ j ∈ Finset.range rem, (42 - wotsNat digs (c + j)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _; simp [htLeafSkipChainsM]
    | succ rem ih =>
      intro c midsAcc a0 a1 a2 a3
      rw [htLeafSkipChainsM]
      try dsimp only
      rw [compBlocks_bind, compBlocks_htChainM, ih, Finset.sum_range_succ']
      have hs : ∑ j ∈ Finset.range rem, (42 - wotsNat digs (c + 1 + j)) =
          ∑ j ∈ Finset.range rem, (42 - wotsNat digs (c + (j + 1))) := by
        apply Finset.sum_congr rfl; intro j _; congr 2; omega
      rw [hs]
      simp only [htW, Nat.add_zero]
      omega
  have hlt : ∀ c < 22, wotsNat digs c ≤ 42 := fun c hc => by
    have hlt' := hv.1.1 ⟨c, hc⟩
    have hnat : wotsNat digs c = (digs ⟨c, hc⟩).val := by simp [wotsNat, hc]
    rw [hnat]; simp [htW] at hlt'; omega
  have hV : ∑ c ∈ Finset.range 22, wotsNat digs c = 410 := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => wotsNat digs c) 22]
    have heq : (∑ i : Fin 22, wotsNat digs i.val) = wotsSum digs := by
      unfold wotsSum
      apply Finset.sum_congr rfl; intro i _
      simp [wotsNat, i.isLt]
    rw [heq]; exact hv.1.2.2
  have haux : ∀ n ≤ 22, (∑ j ∈ Finset.range n, (42 - wotsNat digs j)) +
      (∑ j ∈ Finset.range n, wotsNat digs j) = 42 * n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h0 := hlt n (by omega)
      have hi := ih (by omega)
      omega
  have hsum : ∑ j ∈ Finset.range 22, (42 - wotsNat digs j) = 514 := by
    have h22 := haux 22 le_rfl
    omega
  unfold htLeafSkipM htLeafSkipPairsM
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt, compBlocks_bind, compBlocks_hQuery,
    blocks_wirePrfHt, hgo]
  simp only [Nat.zero_add, show htL 3 = 22 from rfl, hsum]
  decide

private theorem compBlocks_htSubtreeM (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (digs : WotsDigits) (hv : wotsValidX layer digs) (precompSib : Nat) (precompNode : Node) :
    ∀ k base,
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode k base) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0
          else if base + i < htN layer then htLeafBlocks layer
          else 7) + (2 ^ k - 1) := by
  intro k
  induction k with
  | zero =>
    intro base
    rw [htSubtreeM]
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.sub_self]
    by_cases h1 : base = precompSib
    · simp [h1]
    · by_cases h2 : base < htN layer
      · by_cases h3 : base = targetLf
        · rw [if_neg h1, if_pos h2, if_pos h3, if_neg h1, if_pos h2, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact compBlocks_htLeafM h skSeed layer tree base (some digs) (fun v hveq => by
            cases Option.some.inj hveq; exact hv)
        · rw [if_neg h1, if_pos h2, if_neg h3, if_neg h1, if_pos h2, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact compBlocks_htLeafM h skSeed layer tree base none (fun _ hc => by cases hc)
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, compBlocks_bind, compBlocks_htPadLeafM, compBlocks_pure, Nat.add_zero]
  | succ k ih =>
    intro base
    rw [htSubtreeM, compBlocks_bind, ih base, compBlocks_bind, ih (base + 2 ^ k),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have hp : ∀ (a b c : Node × List Node × Option (List Node)),
        compBlocks h (if base ≤ targetLf ∧ targetLf < base + 2 * 2 ^ k then
          if targetLf < base + 2 ^ k then pure a else pure b else pure c) = 0 := by
      intro a b c; split_ifs <;> rfl
    rw [hp, Nat.add_zero]
    have hsplit : (∑ i ∈ Finset.range (2 ^ (k + 1)),
        if base + i = precompSib then 0 else if base + i < htN layer then htLeafBlocks layer else 7) =
        (∑ i ∈ Finset.range (2 ^ k),
          if base + i = precompSib then 0 else if base + i < htN layer then htLeafBlocks layer else 7) +
        (∑ i ∈ Finset.range (2 ^ k),
          if base + 2 ^ k + i = precompSib then 0 else if base + 2 ^ k + i < htN layer then htLeafBlocks layer else 7) := by
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Nat.add_assoc]
    rw [hsplit]
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem compBlocks_htSubtreeM_pair (h : Hash) (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (hly : layer < 3) (digs : WotsDigits) (hv : wotsValidX layer digs)
    (precompSib : Nat) (hsib : precompSib < htN layer) (precompNode : Node) :
    compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) 0) +
      compBlocks h (htSubtreeM skSeed layer tree targetLf digs precompSib precompNode (htHeight layer - 1) (2 ^ (htHeight layer - 1))) =
      htTreeCost layer := by
  rw [compBlocks_htSubtreeM h skSeed layer tree targetLf digs hv precompSib precompNode,
    compBlocks_htSubtreeM h skSeed layer tree targetLf digs hv precompSib precompNode]
  have hsumAll :
      (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
      (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 2 ^ (htHeight layer - 1) + i = precompSib then 0
        else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) =
      (htN layer - 1) * htLeafBlocks layer + (2 ^ htHeight layer - htN layer) * 7 := by
    have hpow : 2 ^ (htHeight layer - 1) + 2 ^ (htHeight layer - 1) = 2 ^ htHeight layer := by
      have hh : 1 ≤ htHeight layer := by
        have : layer = 0 ∨ layer = 1 ∨ layer = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hh]
    have hcombine :
        (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
          if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
        (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
          if 2 ^ (htHeight layer - 1) + i = precompSib then 0
          else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) =
        ∑ i ∈ Finset.range (2 ^ htHeight layer),
          if i = precompSib then 0 else if i < htN layer then htLeafBlocks layer else 7 := by
      rw [← hpow, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Nat.zero_add]
    rw [hcombine]
    have hnLe : htN layer ≤ 2 ^ htHeight layer := htN_le_pow layer
    have hsplitN : ∑ i ∈ Finset.range (2 ^ htHeight layer),
        (if i = precompSib then 0 else if i < htN layer then htLeafBlocks layer else 7) =
        (∑ i ∈ Finset.range (htN layer), if i = precompSib then 0 else htLeafBlocks layer) +
        (∑ _i ∈ Finset.range (2 ^ htHeight layer - htN layer), 7) := by
      conv_lhs => rw [← Nat.add_sub_of_le hnLe, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro i hi
        have hlt : i < htN layer := Finset.mem_range.mp hi
        simp [hlt]
      · apply Finset.sum_congr rfl; intro i _
        have hge : ¬ (htN layer + i < htN layer) := by omega
        have hne : htN layer + i ≠ precompSib := by omega
        simp [hne, hge]
    rw [hsplitN, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsub1 : (∑ i ∈ Finset.range (htN layer), if i = precompSib then 0 else htLeafBlocks layer) +
        htLeafBlocks layer = htN layer * htLeafBlocks layer := by
      have hadd := Finset.add_sum_erase (Finset.range (htN layer))
        (fun i => if i = precompSib then 0 else htLeafBlocks layer) (Finset.mem_range.mpr hsib)
      simp only [↓reduceIte, zero_add] at hadd
      rw [← hadd]
      have hcongr : ∑ i ∈ (Finset.range (htN layer)).erase precompSib,
          (if i = precompSib then 0 else htLeafBlocks layer) =
          ∑ _i ∈ (Finset.range (htN layer)).erase precompSib, htLeafBlocks layer := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ precompSib := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hsib),
        Finset.card_range, smul_eq_mul]
      have hpos : 1 ≤ htN layer := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    have h1 : (htN layer - 1) * htLeafBlocks layer + htLeafBlocks layer = htN layer * htLeafBlocks layer := by
      have hpos : 1 ≤ htN layer := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega
  have h1 : (∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 0 + i = precompSib then 0 else if 0 + i < htN layer then htLeafBlocks layer else 7) +
      (2 ^ (htHeight layer - 1) - 1) +
      ((∑ i ∈ Finset.range (2 ^ (htHeight layer - 1)),
        if 2 ^ (htHeight layer - 1) + i = precompSib then 0
        else if 2 ^ (htHeight layer - 1) + i < htN layer then htLeafBlocks layer else 7) +
      (2 ^ (htHeight layer - 1) - 1)) =
      (htN layer - 1) * htLeafBlocks layer + (2 ^ htHeight layer - htN layer) * 7 +
        2 * (2 ^ (htHeight layer - 1) - 1) := by omega
  rw [h1]
  have hcases : layer = 0 ∨ layer = 1 ∨ layer = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-! ### 4. Path Coverage of `H_wots` Queries (`covL` & Injectivity) -/

/-- `q` is one of the layer-`l` `H_wots` search queries on the hypertree path of `pos`. -/
def covL (l pos : Nat) (q : Query) : Prop :=
  ∃ c ch1 ch2, c < 2 ^ 24 ∧ q = wireHWots l (htTree l pos) (htLeaf l pos) c ch1 ch2

theorem queryTag_of_covL {l pos : Nat} {q : Query} (hq : covL l pos q) : queryTag q = TAG_H_WOTS := by
  obtain ⟨c, ch1, ch2, _, rfl⟩ := hq
  exact queryTag_wireHWots _ _ _ _ _ _

theorem htMaxCtr_lt_pow24 (l : Nat) : htMaxCtr l < 2 ^ 24 := by
  rcases l with _ | _ | _ | k <;> simp [htMaxCtr]

theorem htTree_lt {l pos : Nat} (hpos : pos < 2 ^ 38) : htTree l pos < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hpos (by norm_num))

theorem htLeaf_lt {l pos : Nat} (hl : l < D_LAYERS) : htLeaf l pos < 4096 := by
  unfold htLeaf
  have h1 := Nat.mod_lt (pos / 2 ^ htBitOffset l) (by positivity : 0 < 2 ^ htHeight l)
  have h2 : 2 ^ htHeight l ≤ 1024 := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  omega

theorem prefix_eq_tree_leaf (l pos : Nat) :
    pos / 2 ^ htBitOffset l = htTree l pos * 2 ^ htHeight l + htLeaf l pos := by
  unfold htTree htLeaf
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod' _ _).symm

theorem covL_inj {l l' pos pos' : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < D_LAYERS)
    (hpos : pos < 2 ^ 38) (hpos' : pos' < 2 ^ 38) (h1 : covL l pos q) (h2 : covL l' pos' q) :
    l = l' ∧ pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l := by
  obtain ⟨c, a1, a2, hc, rfl⟩ := h1
  obtain ⟨c', b1, b2, hc', heq⟩ := h2
  have h16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
  have h16' : l' < 16 := lt_of_lt_of_le hl' (by unfold D_LAYERS; decide)
  obtain ⟨hll, htt, hlf, -⟩ := wireHWots_inj h16 h16' (htTree_lt hpos) (htTree_lt hpos')
    (htLeaf_lt hl) (htLeaf_lt hl') hc hc' heq
  subst hll
  refine ⟨rfl, ?_⟩
  rw [prefix_eq_tree_leaf, prefix_eq_tree_leaf, htt, hlf]

theorem covL_layer_ne {l l' pos : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < l)
    (hpos : pos < 2 ^ 38) (h1 : covL l pos q) (h2 : covL l' pos q) : False := by
  have := (covL_inj hl (lt_trans hl' hl) hpos hpos h1 h2).1
  omega

theorem prefix_mono {l l' pos pos' : Nat} (hll : l ≤ l') (hl' : l' < D_LAYERS)
    (h : pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l) :
    pos / 2 ^ htBitOffset l' = pos' / 2 ^ htBitOffset l' := by
  have hoff : htBitOffset l ≤ htBitOffset l' := by
    have hcases : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 := by unfold D_LAYERS at hl'; omega
    have hcl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> rcases hcl with rfl | rfl | rfl | rfl <;>
      first | omega | decide
  have hsplit : ∀ n, n / 2 ^ htBitOffset l' = n / 2 ^ htBitOffset l / 2 ^ (htBitOffset l' - htBitOffset l) := by
    intro n
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hoff]
  rw [hsplit pos, hsplit pos', h]

end ShrincsGolfCandidate.M167_2832.Budgets
