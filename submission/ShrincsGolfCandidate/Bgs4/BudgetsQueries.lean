import ShrincsGolfCandidate.Bgs4.BudgetsInfra

/-!
# `S = 2,899 B` Budgets: query tags, block bounds and path coverage of the 2,899 B scheme (EXT-11)

* `OnlyQueries` tag lemmas for every forest / hypertree sub-program (circuit / `PRF` queries only: `tag < 2`).
* Upper block counts of the signer's trees (`compBlocks_htLayerSignM_le`, layer `3` `skip_top` included).
* `covL l pos q`: `q` is one of the layer-`l` `H_wots` search queries on the path of position `pos`;
  `covL_inj` (the layer and the layer-`l` prefix `pos >> htBitOffset l` are determined by the query).
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open scoped BigOperators ENNReal

/-! ### 1. Query tags -/

theorem onlyQueries_bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
        (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsGuard]; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (guardRed depth start ans)

theorem onlyQueries_bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) :
    OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
      (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) := by
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    exact onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some _ =>
    exact onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_bgsGuardChainM _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
      (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) := by
  unfold bgsLeafOneM
  apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  cases rNext with
  | none => exact onlyQueries_pure _ _
  | some rs =>
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; unfold wireBgsLeaf; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _
    · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_bgsMergeEdgeM (pos layer owner height base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (left right : Node) (svL svR : List Node) :
    OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
      (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR) := by
  unfold bgsMergeEdgeM
  apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind (onlyQueries_bgsGuardWithSave _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wireBgsNode]; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _
  · intro _
    cases targetLeaf with
    | none => exact onlyQueries_pure _ _
    | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    ∀ k base,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base) := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold bgsOwnerSubtreeM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, queryTag_wireBgsPrf]; decide
    · intro _
      apply onlyQueries_bind (onlyQueries_mono (fun q hq => by rw [hq]; decide)
        (onlyQueries_bgsLeafOneM _ _ _ _ _ _ _ _))
      intro _
      apply onlyQueries_bind (onlyQueries_mono (fun q hq => by rw [hq]; decide)
        (onlyQueries_bgsLeafOneM _ _ _ _ _ _ _ _))
      intro _
      exact onlyQueries_mono (fun q hq => by rw [hq]; decide)
        (onlyQueries_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _)
  | succ k ih =>
    intro base
    unfold bgsOwnerSubtreeM
    apply onlyQueries_bind (ih (2 * base))
    intro _
    apply onlyQueries_bind (ih (2 * base + 1))
    intro _
    exact onlyQueries_mono (fun q hq => by rw [hq]; decide)
      (onlyQueries_bgsMergeEdgeM _ _ _ _ _ _ _ _ _ _ _)

theorem onlyQueries_bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    OnlyQueries (fun q => queryTag q < 2)
      (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) :=
  onlyQueries_bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw 5 0

theorem onlyQueries_bgsBuildLayerOwnersM (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat) :
    ∀ rem roots saved,
      OnlyQueries (fun q => queryTag q < 2)
        (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    exact onlyQueries_bind (onlyQueries_bgsOwnerTreeM _ _ _ _ _ _ _) fun _ => ih _ _

theorem onlyQueries_bgsSignLayersM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes,
      OnlyQueries (fun q => queryTag q < 2) (bgsSignLayersM skSeed gd rem rNext sigNodes) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rNext sigNodes
    unfold bgsSignLayersM
    dsimp only
    exact onlyQueries_bind (onlyQueries_bgsBuildLayerOwnersM _ _ _ _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem onlyQueries_bgsMerklePairM (pos h : Nat) :
    ∀ idx cur acc,
      OnlyQueries (fun q => queryTag q = TAG_CIRCUIT) (bgsMerklePairM pos h idx cur acc) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton _ => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireBgsMerkle]; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _
    · intro _; exact ih _ _

theorem onlyQueries_bgsMerkleReduceM (pos : Nat) :
    ∀ rem h idx cur auth,
      OnlyQueries (fun q => queryTag q = TAG_CIRCUIT) (bgsMerkleReduceM pos rem h idx cur auth) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro h idx cur auth
    unfold bgsMerkleReduceM
    exact onlyQueries_bind (onlyQueries_bgsMerklePairM _ _ _ _ _) fun _ => ih _ _ _ _

theorem onlyQueries_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OnlyQueries (fun q => queryTag q < 2) (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  apply onlyQueries_bind (onlyQueries_bgsSignLayersM _ _ _ _ _)
  intro _
  apply onlyQueries_bind (onlyQueries_mono (fun q hq => by rw [hq]; decide)
    (onlyQueries_bgsMerkleReduceM _ _ _ _ _ _))
  intro _
  exact onlyQueries_pure _ _

theorem onlyQueries_chainM (layer tree leaf chain : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
        (chainM layer tree leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireF]; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (chainRed start ans)

theorem onlyQueries_chainWithSave (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) :
    OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
      (chainWithSave layer tree leaf ci maxStep saveV s) := by
  unfold chainWithSave
  cases saveV with
  | none =>
    exact onlyQueries_bind (onlyQueries_chainM _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some vf =>
    exact onlyQueries_bind (onlyQueries_chainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_chainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_leafM (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) :
    OnlyQueries (fun q => queryTag q < 2) (leafM skSeed layer tree leaf saveV) := by
  unfold leafM
  dsimp only
  have hgo : ∀ pair rem ends saved,
      OnlyQueries (fun q => queryTag q < 2)
        (leafM.goPairs skSeed layer tree leaf saveV
          (htL layer) (htW layer - 1) pair rem ends saved) := by
    intro pair rem
    induction rem generalizing pair with
    | zero => intro _ _; simp [leafM.goPairs]
    | succ rem ih =>
      intro ends saved
      unfold leafM.goPairs
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery, queryTag_wirePrfHt]; decide
      · intro ans
        apply onlyQueries_bind
        · exact onlyQueries_mono (fun q hq => by rw [hq]; decide)
            (onlyQueries_chainWithSave _ _ _ _ _ _ _)
        · intro r0
          rcases r0 with ⟨e0, sv0⟩
          by_cases hci : 2 * pair + 1 < htL layer
          · simp only [hci, ↓reduceIte]
            apply onlyQueries_bind
            · exact onlyQueries_mono (fun q hq => by rw [hq]; decide)
                (onlyQueries_chainWithSave _ _ _ _ _ _ _)
            · intro r1
              rcases r1 with ⟨e1, sv1⟩
              exact ih _ _ _
          · simp only [hci, ↓reduceIte]
            exact ih _ _ _
  apply onlyQueries_bind (hgo 0 _ _ _)
  intro res
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide
  · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_leafSkipM (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OnlyQueries (fun q => queryTag q < 2) (leafSkipM skSeed layer tree leaf vf) := by
  unfold leafSkipM
  dsimp only
  have hgo : ∀ pair rem saved,
      OnlyQueries (fun q => queryTag q < 2)
        (leafSkipM.goPairs skSeed layer tree leaf vf (htL layer) (htW layer - 1) pair rem saved) := by
    intro pair rem
    induction rem generalizing pair with
    | zero => intro _; simp [leafSkipM.goPairs]
    | succ rem ih =>
      intro saved
      unfold leafSkipM.goPairs
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery, queryTag_wirePrfHt]; decide
      · intro ans
        apply onlyQueries_bind
        · exact onlyQueries_mono (fun q hq => by rw [hq]; decide) (onlyQueries_chainM _ _ _ _ _ _ _)
        · intro m0
          by_cases hci : 2 * pair + 1 < htL layer
          · simp only [hci, ↓reduceIte]
            exact onlyQueries_bind (onlyQueries_mono (fun q hq => by rw [hq]; decide)
              (onlyQueries_chainM _ _ _ _ _ _ _)) fun _ => ih _ _
          · simp only [hci, ↓reduceIte]
            exact ih _ _
  exact hgo 0 _ _

theorem onlyQueries_treehashM (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    ∀ height base,
      OnlyQueries (fun q => queryTag q < 2)
        (treehashM skSeed layer tree targetLeaf saveV height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    split
    · exact onlyQueries_bind (onlyQueries_leafM _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
    · -- EXT-PAD secret pad leaf: PRF (tag 1) + 2-endpoint `wireWotsLeaf` (tag 0)
      unfold padLeafM
      refine onlyQueries_bind (onlyQueries_bind ?_ fun _ => ?_) (fun _ => onlyQueries_pure _ _)
      · rw [onlyQueries_hQuery, queryTag_wirePrfHt]; decide
      · rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide
  | succ height ih =>
    intro base
    unfold treehashM
    apply onlyQueries_bind (ih _)
    intro rL
    apply onlyQueries_bind (ih _)
    intro rR
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _
      cases targetLeaf with
      | none => exact onlyQueries_pure _ _
      | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_treeTopM (skSeed : BitVec 128) (layer tree : Nat) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) :
    OnlyQueries (fun q => queryTag q < 2) (treeTopM skSeed layer tree targetLeaf saveV) := by
  unfold treeTopM
  apply onlyQueries_bind (onlyQueries_treehashM _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind (onlyQueries_treehashM _ _ _ _ _ _ _)
  intro _
  cases targetLeaf with
  | none => exact onlyQueries_pure _ _
  | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_treehashSkipM (skSeed : BitVec 128) (layer tree tl : Nat) (vf : Nat → Nat) :
    ∀ height base,
      OnlyQueries (fun q => queryTag q < 2) (treehashSkipM skSeed layer tree tl vf height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashSkipM
    exact onlyQueries_bind (onlyQueries_leafSkipM _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | succ height ih =>
    intro base
    unfold treehashSkipM
    split_ifs
    · exact onlyQueries_bind (ih _) fun _ =>
        onlyQueries_bind (onlyQueries_treehashM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_treehashM _ _ _ _ _ _ _) fun _ =>
        onlyQueries_bind (ih _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_htLayerSignM (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OnlyQueries (fun q => queryTag q < 2) (htLayerSignM skSeed layer tree leaf vf) := by
  unfold htLayerSignM
  split_ifs
  · exact onlyQueries_treeTopM _ _ _ _ _
  · exact onlyQueries_bind (onlyQueries_treehashSkipM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_treehashTblM (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ height base,
      OnlyQueries (fun q => queryTag q < 2) (treehashTblM skSeed layer tree height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashTblM
    split_ifs
    · exact onlyQueries_bind (onlyQueries_leafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · unfold padLeafM
      refine onlyQueries_bind (onlyQueries_bind ?_ fun _ => ?_) fun _ => onlyQueries_pure _ _
      · rw [onlyQueries_hQuery, queryTag_wirePrfHt]; decide
      · rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide
  | succ height ih =>
    intro base
    unfold treehashTblM
    apply onlyQueries_bind (ih _)
    intro _
    apply onlyQueries_bind (ih _)
    intro _
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_precomputeT3M (skSeed : BitVec 128) :
    OnlyQueries (fun q => queryTag q < 2) (precomputeT3M skSeed) := by
  unfold precomputeT3M
  exact onlyQueries_bind (onlyQueries_treehashTblM _ _ _ _ _) fun _ =>
    onlyQueries_bind (onlyQueries_treehashTblM _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_htPreSibM (skSeed : BitVec 128) (t3 : Nat → Nat → Node) (l tree leaf : Nat) :
    OnlyQueries (fun q => queryTag q < 2) (htPreSibM skSeed t3 l tree leaf) := by
  unfold htPreSibM
  split_ifs
  · exact onlyQueries_bind (onlyQueries_leafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
  · exact onlyQueries_pure _ _

theorem onlyQueries_treehashPreM (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (pb : Nat) (pnd : BitVec 256) :
    ∀ height base,
      OnlyQueries (fun q => queryTag q < 2)
        (treehashPreM skSeed layer tree targetLeaf saveV pb pnd height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashPreM
    split_ifs
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (onlyQueries_leafM _ _ _ _ _) fun _ => onlyQueries_pure _ _
    · unfold padLeafM
      refine onlyQueries_bind (onlyQueries_bind ?_ fun _ => ?_) fun _ => onlyQueries_pure _ _
      · rw [onlyQueries_hQuery, queryTag_wirePrfHt]; decide
      · rw [onlyQueries_hQuery, wireWotsLeaf, queryTag_wireCircuit]; decide
  | succ height ih =>
    intro base
    unfold treehashPreM
    apply onlyQueries_bind (ih _)
    intro _
    apply onlyQueries_bind (ih _)
    intro _
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _
      cases targetLeaf with
      | none => exact onlyQueries_pure _ _
      | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_treeTopPreM (skSeed : BitVec 128) (layer tree leaf : Nat)
    (vf : Nat → Nat) (pb : Nat) (pnd : BitVec 256) :
    OnlyQueries (fun q => queryTag q < 2) (treeTopPreM skSeed layer tree leaf vf pb pnd) := by
  unfold treeTopPreM
  apply onlyQueries_bind (onlyQueries_treehashPreM _ _ _ _ _ _ _ _ _)
  intro _
  apply onlyQueries_bind (onlyQueries_treehashPreM _ _ _ _ _ _ _ _ _)
  intro _
  split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_htLayerSignCarryM (skSeed : BitVec 128) (t3 : Nat → Nat → Node)
    (layer tree leaf : Nat) (vf : Nat → Nat) (sibAns : BitVec 256) :
    OnlyQueries (fun q => queryTag q < 2) (htLayerSignCarryM skSeed t3 layer tree leaf vf sibAns) := by
  unfold htLayerSignCarryM
  split_ifs
  · exact onlyQueries_treeTopPreM _ _ _ _ _ _ _
  · exact onlyQueries_bind (onlyQueries_leafSkipM _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_searchLoop {β : Type} {P : Query → Prop}
    (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (hP : ∀ c, P (inputs c)) :
    ∀ fuel ctr0, OnlyQueries P (searchLoop inputs decode fuel ctr0) := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact hP ctr0
    · intro ans
      cases decode ans with
      | some _ => exact onlyQueries_pure _ _
      | none => exact ih (ctr0 + 1)

/-- Search loops whose counters stay below `bound` only query inputs with counters below `bound`. -/
theorem onlyQueries_searchLoop_lt {β : Type} {P : Query → Prop}
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (bound : Nat)
    (hP : ∀ c, c < bound → P (inputs c)) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → OnlyQueries P (searchLoop inputs decode fuel ctr0) := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0 hb
    unfold searchLoop
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact hP ctr0 (by omega)
    · intro ans
      cases decode ans with
      | some _ => exact onlyQueries_pure _ _
      | none => exact ih (ctr0 + 1) (by omega)

/-! ### 2. Block counts of the signer pieces -/

theorem compBlocks_searchLoop_le {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (hblk : ∀ c, (inputs c).blocks = 1) :
    ∀ fuel ctr0, compBlocks h (searchLoop inputs decode fuel ctr0) ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    rw [compBlocks_bind, compBlocks_hQuery, hblk, evalWithAnswerFn_hQuery]
    cases decode (h (inputs ctr0)) with
    | some _ => simp
    | none =>
      have := ih (ctr0 + 1)
      show 1 + compBlocks h (searchLoop inputs decode fuel (ctr0 + 1)) ≤ fuel + 1
      omega

theorem compBlocks_leafSkipM_le (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    compBlocks h (leafSkipM skSeed layer tree leaf vf) ≤ htLeafBlocks layer := by
  unfold leafSkipM
  dsimp only
  set L := htL layer
  set maxStep := htW layer - 1
  have hgo : ∀ rem pair saved, pair + rem = (L + 1) / 2 →
      compBlocks h (leafSkipM.goPairs skSeed layer tree leaf vf L maxStep pair rem saved) ≤
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero => intro pair saved _; simp [leafSkipM.goPairs]
    | succ rem ih =>
      intro pair saved hsum
      unfold leafSkipM.goPairs
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt, compBlocks_bind, compBlocks_chainM]
      have h0 : maxStep - vf (2 * pair) ≤ maxStep := Nat.sub_le _ _
      by_cases h1lt : 2 * pair + 1 < L
      · simp only [h1lt, ↓reduceIte]
        rw [compBlocks_bind, compBlocks_chainM]
        have h1 : maxStep - vf (2 * pair + 1) ≤ maxStep := Nat.sub_le _ _
        refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (ih (pair + 1) _ (by omega)) _) _) _) ?_
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub, Nat.add_mul]
        omega
      · simp only [h1lt, ↓reduceIte]
        refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih (pair + 1) _ (by omega)) _) _) ?_
        have hsub1 : L - 2 * pair = 1 := by omega
        have hsub2 : L - 2 * (pair + 1) = 0 := by omega
        rw [hsub2, hsub1]
        omega
  have hg := hgo ((L + 1) / 2) 0 [] (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero] at hg
  have hLB : (L + 1) / 2 + L * maxStep ≤ htLeafBlocks layer := by
    simp only [L, maxStep]
    match layer with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | _ + 3 => simp only [htL, htW, htLeafBlocks]; norm_num
  omega

private theorem presentLeaves_split (layer height base : Nat) :
    presentLeaves layer (height + 1) base =
      presentLeaves layer height (2 * base) + presentLeaves layer height (2 * base + 1) := by
  unfold presentLeaves
  rw [pow_succ, show 2 * base * 2 ^ height = base * (2 ^ height * 2) by ring,
    show (2 * base + 1) * 2 ^ height = base * (2 ^ height * 2) + 2 ^ height by ring]
  generalize 2 ^ height = P
  generalize htN layer = N
  have : N - (base * (P * 2) + P) = N - base * (P * 2) - P := by omega
  rw [this]
  generalize N - base * (P * 2) = X
  omega

theorem compBlocks_treehashSkipM_le (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat) (vf : Nat → Nat)
    (htl : tl < htN layer) :
    ∀ height base, tl / 2 ^ height = base →
      compBlocks h (treehashSkipM skSeed layer tree tl vf height base) ≤
        presentLeaves layer height base * htLeafBlocks layer + padLeaves layer height base * htPadBlocks layer +
          (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base hb
    simp only [pow_zero, Nat.div_one] at hb
    subst hb
    unfold treehashSkipM
    rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
    have hp : presentLeaves layer 0 tl = 1 := by unfold presentLeaves; simp; omega
    have hq : padLeaves layer 0 tl = 0 := by unfold padLeaves; rw [hp]; simp
    rw [hp, hq, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact le_trans (compBlocks_leafSkipM_le _ _ _ _ _ _) (by simp)
  | succ height ih =>
    intro base hb
    unfold treehashSkipM
    have hdiv : tl / 2 ^ height / 2 = base := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hb
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    have hP1 : presentLeaves layer height (2 * base) ≤ 2 ^ height := by unfold presentLeaves; omega
    have hP2 : presentLeaves layer height (2 * base + 1) ≤ 2 ^ height := by unfold presentLeaves; omega
    have hPad : padLeaves layer (height + 1) base =
        padLeaves layer height (2 * base) + padLeaves layer height (2 * base + 1) := by
      unfold padLeaves; rw [presentLeaves_split, pow_succ]; omega
    rw [hPad, presentLeaves_split, pow_succ]
    split_ifs with hL
    · rw [compBlocks_bind, compBlocks_bind, compBlocks_pure,
        compBlocks_treehashM h skSeed layer tree none none trivial height (2 * base + 1)]
      have := ih (2 * base) hL
      rw [Nat.add_mul, Nat.add_mul]; omega
    · have hR : tl / 2 ^ height = 2 * base + 1 := by omega
      rw [compBlocks_bind, compBlocks_treehashM h skSeed layer tree none none trivial height (2 * base),
        compBlocks_bind, compBlocks_pure]
      have := ih (2 * base + 1) hR
      rw [Nat.add_mul, Nat.add_mul]; omega

/-- Signer tree costs per layer: merged layers `664,062 / 664,062 / 964,606`, layer `3` (`skip_top`, EXT-PAD
    secret pad leaves `96 · 7`) `≤ 392,639`. -/
def htTreeCost : Nat → Nat
  | 0 => 664062
  | 1 => 664062
  | 2 => 964606
  | _ => 392639

theorem compBlocks_htLayerSignM_le (h : Hash) (skSeed : BitVec 128) {l : Nat} (hl : l < D_LAYERS)
    (tree leaf : Nat) (vf : Nat → Nat) (hsv : validSaveV l (some vf)) (hleaf : leaf < htN l) :
    compBlocks h (htLayerSignM skSeed l tree leaf vf) ≤ htTreeCost l := by
  unfold htLayerSignM
  split_ifs with hm
  · unfold treeTopM
    rw [compBlocks_bind, compBlocks_treehashM h skSeed l tree _ _ hsv, compBlocks_bind,
      compBlocks_treehashM h skSeed l tree _ _ hsv]
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by
      unfold htMerged at hm; have := of_decide_eq_true hm; omega
    generalize evalWithAnswerFn h (treehashM skSeed l tree (some leaf) (some vf) (htHeight l - 1) 0) = a
    generalize evalWithAnswerFn h (treehashM skSeed l tree (some leaf) (some vf) (htHeight l - 1) 1) = b
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have hz : compBlocks h (match (some leaf : Option Nat) with
        | none => (pure ((merkleNodeOf a1, merkleNodeOf b1), [], []) :
            OracleComp HashSpec ((Node × Node) × List Node × List Node))
        | some tl =>
            if tl / 2 ^ (htHeight l - 1) = 0 then pure ((merkleNodeOf a1, merkleNodeOf b1), a2 ++ [merkleNodeOf b1], a3)
            else pure ((merkleNodeOf a1, merkleNodeOf b1), b2 ++ [merkleNodeOf a1], b3)) = 0 := by
      dsimp only; split_ifs <;> rfl
    dsimp only
    rw [hz]
    rcases hcases with rfl | rfl | rfl <;> decide
  · have hl3 : l = 3 := by
      unfold htMerged at hm; simp at hm; unfold D_LAYERS at hl; omega
    subst hl3
    rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
    have hle := compBlocks_treehashSkipM_le h skSeed 3 tree leaf vf hleaf (htHeight 3) 0
      (Nat.div_eq_of_lt (lt_of_lt_of_le hleaf (by decide)))
    refine le_trans hle ?_
    simp only [htTreeCost, padLeaves, presentLeaves, htHeight, htN, htLeafBlocks, htPadBlocks, htWotsLeafBlocks]
    norm_num

/-- Precomputed sibling-leaf cost before `H_wots` search: `1296` (layers 0,1), `941` (layer 2), `0` (layer 3). -/
def htSibCost : Nat → Nat
  | 0 => 1296
  | 1 => 1296
  | 2 => 941
  | _ => 0

theorem compBlocks_htPreSibM_le (h : Hash) (skSeed : BitVec 128) (t3 : Nat → Nat → Node)
    {l : Nat} (hl : l < D_LAYERS) (tree leaf : Nat) :
    compBlocks h (htPreSibM skSeed t3 l tree leaf) ≤ htSibCost l := by
  unfold htPreSibM
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [htMerged, show decide (0 < 3) = true from rfl, ↓reduceIte, compBlocks_bind, compBlocks_pure, Nat.add_zero]
    rw [compBlocks_leafM h skSeed 0 tree (leaf ^^^ 1) none trivial]; decide
  · simp only [htMerged, show decide (1 < 3) = true from rfl, ↓reduceIte, compBlocks_bind, compBlocks_pure, Nat.add_zero]
    rw [compBlocks_leafM h skSeed 1 tree (leaf ^^^ 1) none trivial]; decide
  · simp only [htMerged, show decide (2 < 3) = true from rfl, ↓reduceIte, compBlocks_bind, compBlocks_pure, Nat.add_zero]
    rw [compBlocks_leafM h skSeed 2 tree (leaf ^^^ 1) none trivial]; decide
  · simp only [htMerged, show decide (3 < 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, compBlocks_pure]
    exact Nat.zero_le _

/-- Post-search tree cost per layer under `2,889 B` generalized carry (`htTreeCost l - htSibCost l` for `l < 3`,
    and `≤ 941` for `leafSkipM` on layer 3 since `T_3` is precomputed). -/
def htTreeCostCarry : Nat → Nat
  | 0 => 662766
  | 1 => 662766
  | 2 => 963665
  | _ => 941

theorem compBlocks_htLayerSignCarryM_le (h : Hash) (skSeed : BitVec 128) (t3 : Nat → Nat → Node)
    {l : Nat} (hl : l < D_LAYERS) (tree leaf : Nat) (vf : Nat → Nat)
    (hsv : validSaveV l (some vf)) (sibAns : BitVec 256)
    (hleaf : leaf < 2 ^ htHeight l) (hleafN : leaf < htN l) :
    compBlocks h (htLayerSignCarryM skSeed t3 l tree leaf vf sibAns) ≤ htTreeCostCarry l := by
  unfold htLayerSignCarryM
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  split_ifs with hm
  · have hhl1 : 1 ≤ htHeight l := by rcases hcases with rfl | rfl | rfl | rfl <;> decide
    have hpb : leaf ^^^ 1 < 2 ^ htHeight l := xor_one_lt_pow hhl1 hleaf
    have hpbN : leaf ^^^ 1 < htN l := xor_one_lt_htN hl hleafN
    have hadd := compBlocks_treeTopPreM_add h skSeed l tree leaf vf hsv sibAns hhl1 hpb hpbN
    have hfull := compBlocks_htLayerSignM_le h skSeed hl tree leaf vf hsv hleafN
    unfold htLayerSignM at hfull
    rw [if_pos hm] at hfull
    have hdiff : htTreeCost l - htLeafBlocks l = htTreeCostCarry l := by
      rcases hcases with rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · simp [htMerged] at hm
    omega
  · have hl3 : l = 3 := by
      rcases hcases with rfl | rfl | rfl | rfl
      · simp [htMerged] at hm
      · simp [htMerged] at hm
      · simp [htMerged] at hm
      · rfl
    subst hl3
    rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
    exact le_trans (compBlocks_leafSkipM_le h skSeed 3 tree leaf vf) (by decide)

/-! ### 3. Path coverage of `H_wots` search queries -/

/-- `q` is one of the layer-`l` `H_wots` counter-search queries on the hypertree path of position `pos`. -/
def covL (l pos : Nat) (q : Query) : Prop :=
  ∃ c ch1 ch2, c < 2 ^ 24 ∧ q = wireHWots l (htTree l pos) (htLeaf l pos) c ch1 ch2

theorem queryTag_of_covL {l pos : Nat} {q : Query} (hq : covL l pos q) : queryTag q = TAG_H_WOTS := by
  obtain ⟨c, ch1, ch2, _, rfl⟩ := hq
  exact queryTag_wireHWots _ _ _ _ _ _

theorem htTree_lt {l pos : Nat} (hpos : pos < 2 ^ 37) : htTree l pos < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hpos (by norm_num))

theorem htLeaf_lt {l pos : Nat} (hl : l < D_LAYERS) : htLeaf l pos < 4096 := by
  unfold htLeaf
  have h1 := Nat.mod_lt (pos / 2 ^ htBitOffset l) (by positivity : 0 < 2 ^ htHeight l)
  have h2 : 2 ^ htHeight l ≤ 1024 := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  omega

/-- Layer-`l` prefix `pos >> htBitOffset l = htTree l pos · 2^h + htLeaf l pos`. -/
theorem prefix_eq_tree_leaf (l pos : Nat) :
    pos / 2 ^ htBitOffset l = htTree l pos * 2 ^ htHeight l + htLeaf l pos := by
  unfold htTree htLeaf
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod' _ _).symm

/-- A covered query determines its layer and the layer prefix of the position. -/
theorem covL_inj {l l' pos pos' : Nat} {q : Query} (hl : l < D_LAYERS) (hl' : l' < D_LAYERS)
    (hpos : pos < 2 ^ 37) (hpos' : pos' < 2 ^ 37) (h1 : covL l pos q) (h2 : covL l' pos' q) :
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

/-- Equal layer-`l` prefixes give equal layer-`l'` prefixes for every `l' ≥ l`. -/
theorem prefix_mono {l l' pos pos' : Nat} (hll : l ≤ l') (hl' : l' < D_LAYERS + 1)
    (h : pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l) :
    pos / 2 ^ htBitOffset l' = pos' / 2 ^ htBitOffset l' := by
  have hoff : htBitOffset l ≤ htBitOffset l' := by
    have hcases : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 ∨ l' = 4 := by unfold D_LAYERS at hl'; omega
    have hcl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> rcases hcl with rfl | rfl | rfl | rfl | rfl <;>
      first | omega | decide
  have hsplit : ∀ n, n / 2 ^ htBitOffset l' = n / 2 ^ htBitOffset l / 2 ^ (htBitOffset l' - htBitOffset l) := by
    intro n
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hoff]
  rw [hsplit pos, hsplit pos', h]

end ShrincsGolfCandidate.Bgs4.Budgets
