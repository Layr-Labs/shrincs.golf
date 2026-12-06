import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.Wire
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# `S = 2,883 B` Functional Specification (`keygen`, `sign`, `verify`) — `bgs9l5-2883`

Ideal `OracleComp HashSpec` programs for the `2,883 B` `9L5` butterfly ABI:
1. Site-exact hash → node reductions: `guardRed` (leaf-guard step `0` `step1NodeOf`, every other guard step
   `chainNodeOf`), `chainRed` (WOTS step `0` `step1NodeOf`, later steps `chainNodeOf`), BGS leaf / inner
   owner nodes `chainNodeOf`, owner roots / Merkle-type nodes `merkleNodeOf`, top `pkRoot`.
2. Forest `D180` (`d180Unrank`), `K = 1, L = 5, r = 9, b = 2, u = 4` (`O0 = 16, Omid = 128`, butterfly
   owner coupling `owner_{s+1} = leaf_s + 32 * (owner_s % 4)`), bottom forest leaf = guard top
   (no `wireBgsLeaf` on layer 8), forest root merged (its children feed layer 0's `wireHWots`).
3. Hypertree: merged roots on layers `0..2` (`treeTopM` / `mergedChildren`), EXT-PAD secret-pad leaves
   `418..511` of the 418-leaf top tree (`padLeafM`: PRF pair `0` → 2-endpoint `wireWotsLeaf`), `skip_top` in
   sign (`treehashSkipM`), `H_wots` hit `474/2^136`, `step1Idx` / `reconstructWotsChains`.
4. Raw 97-bit randomizer `R_i = (R_0 + i) mod 2^97` and path rejection (`signTryLoop`, frozen v1).
5. EXT-11: memoized path rejection on layers `2` and `3` (`signTryLoopMemo`, used by `signIdeal`), with the
   determinism fact `layerFails_congr`, the equivalence `evalWithAnswerFn_signTryLoopMemo_eq` /
   `evalWithAnswerFn_signIdeal_eq_plain` and the query relation `queryTrace_signTryLoopMemo_sublist`.
-/

namespace ShrincsGolfCandidate.Bgs4.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open scoped BigOperators

/-! ### Core `OracleComp HashSpec` Helpers -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Generic fresh-counter search loop (exact match to RV64IM search loops). -/
def searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _ => pure none
  | fuel + 1, ctr => do
      let ans ← hQuery (inputs ctr)
      match decode ans with
      | some v => pure (some (ctr, v))
      | none => searchLoop inputs decode fuel (ctr + 1)

def sliceNodes (nodes : Fin TOTAL_NODES → Node) (start len : Nat) : List Node :=
  (List.range len).map fun i => if h : start + i < TOTAL_NODES then nodes ⟨start + i, h⟩ else 0

/-! ### Deterministic Compression Block Counter -/

/-- Exact total SHA-256 compression blocks spent by `oa` under deterministic hash function `h`. -/
def compBlocks (h : Hash) : {α : Type} → OracleComp HashSpec α → Nat
  | _, oa =>
    OracleComp.construct
      (fun _ => 0)
      (fun q _ k => q.blocks + k (h q))
      oa

@[simp] theorem compBlocks_pure (h : Hash) {α : Type} (a : α) :
    compBlocks h (pure a : OracleComp HashSpec α) = 0 := rfl

@[simp] theorem compBlocks_hQuery (h : Hash) (q : Query) :
    compBlocks h (hQuery q) = q.blocks := by
  change q.blocks + 0 = q.blocks; omega

theorem compBlocks_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    compBlocks h (oa >>= f) = compBlocks h oa + compBlocks h (f (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [compBlocks]
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q) >>= f) =
      (q.blocks + compBlocks h (k (h q))) + compBlocks h (f (evalWithAnswerFn h (k (h q))))
    rw [ih (h q)]; omega

@[simp] theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (hQuery q) = h q := rfl

/-! ### BGS-CC Ideal Primitives (`K = 1, L = 5, r = 9, b = 2, u = 4`, `D180`) -/

/-- Guard-step reduction: the leaf guard's (`depth = BGS_L`) step `st = 0` is a
    true-width step-1 node (`step1NodeOf`, `150·2^121`); every other guard step (edge guards, leaf-guard
    steps `st ≥ 1`, hence the bottom layer's guard top) reduces to `chainNodeOf` (`138·2^121`). -/
def guardRed (depth st : Nat) (ans : BitVec 256) : Node :=
  if depth = BGS_L ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

/-- Apply `steps` BGS guard-chain steps starting from `start` on `nd`. -/
def bgsGuardChainM (pos layer owner depth nodeIdx : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireBgsGuard pos 0 layer owner depth nodeIdx start nd)
      bgsGuardChainM pos layer owner depth nodeIdx (start + 1) steps (guardRed depth start ans)

theorem bgsGuardChainM_add (pos layer owner depth nodeIdx : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← bgsGuardChainM pos layer owner depth nodeIdx start s1 nd
          bgsGuardChainM pos layer owner depth nodeIdx (start + s1) s2 mid) =
      bgsGuardChainM pos layer owner depth nodeIdx start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [bgsGuardChainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [bgsGuardChainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (guardRed depth start ans)

/-- Run a BGS guard chain of length `cap`, optionally saving the intermediate node at `cap - e`. -/
def bgsGuardWithSave (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveE with
  | none => do
      let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd
      pure (e, none)
  | some v => do
      let pre := cap - v
      let mid ← bgsGuardChainM pos layer owner depth nodeIdx 0 pre nd
      let e ← bgsGuardChainM pos layer owner depth nodeIdx pre v mid
      pure (e, some mid)

/-- BGS leaf node of leaf `leaf ∈ 0..31` (as consumed by its depth-4 edge guard): the leaf guard
    (`depth = 5, cap = 8`), then `chainNodeOf (wireBgsLeaf …)` on layers `0..7` (`rNext = some _`, indexing
    `rNext` at butterfly owner `leaf + 32 * (owner % 4)`), or the guard top itself on layer 8 (`rNext = none`). -/
def bgsLeafOneM (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    OracleComp HashSpec (Node × Option Node) := do
  let saveE := match targetLeaf, cw with
    | some tl, some d => if tl = leaf then some (d ⟨5, by decide⟩).val else none
    | _, _ => none
  let (gEnd, sv) ← bgsGuardWithSave pos layer owner BGS_L leaf (bgsCap BGS_L) saveE sd
  let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd
    (rNext.map fun rs => merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0)))
  pure (chainNodeOf ans, sv)

/-- Merge two height-`h` children nodes (`2*base`, `2*base + 1`) at depth `j = 4 - h`, running both
    edge guard chains (left then right) and saving the sibling's intermediate guard node if
    `targetLeaf` lies inside this subtree. Returns the raw `wireBgsNode` answer. -/
def bgsMergeEdgeM (pos layer owner h base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) : OracleComp HashSpec (BitVec 256 × List Node) := do
  let j := BGS_L - 1 - h
  let cap := bgsCap j
  let saveL := match targetLeaf, cw with
    | some tl, some d =>
        if hj : j < 6 then
          if tl / 2 ^ h = 2 * base + 1 then some (d ⟨j, hj⟩).val else none
        else none
    | _, _ => none
  let saveR := match targetLeaf, cw with
    | some tl, some d =>
        if hj : j < 6 then
          if tl / 2 ^ h = 2 * base then some (d ⟨j, hj⟩).val else none
        else none
    | _, _ => none
  let (gL, midL) ← bgsGuardWithSave pos layer owner j (2 * base) cap saveL left
  let (gR, midR) ← bgsGuardWithSave pos layer owner j (2 * base + 1) cap saveR right
  let ans ← hQuery (wireBgsNode pos 0 layer owner j base gL gR)
  let root := ans
  match targetLeaf with
  | none => pure (root, [])
  | some tl =>
      if tl / 2 ^ h = 2 * base then
        pure (root, (match midR with | some m => m :: svL | none => svL))
      else if tl / 2 ^ h = 2 * base + 1 then
        pure (root, (match midL with | some m => m :: svR | none => svR))
      else
        pure (root, [])

/-- Post-order recursive BGS owner subtree of height `k + 1` (`k = 0` is a 2-leaf pair calling
    one 2-in-1 `wireBgsPrf`; `k = 4, base = 0` is the full 32-leaf owner tree). Inner children are
    consumed as `chainNodeOf` (depth `1..4`). -/
def bgsOwnerSubtreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node)
  | 0, pair => do
      let prfAns ← hQuery (wireBgsPrf pos 0 layer owner pair skSeed)
      let s0 := seedNode (prfAns.extractLsb' 0 128)
      let s1 := seedNode (prfAns.extractLsb' 128 128)
      let (lNd, lSv) ← bgsLeafOneM pos layer owner (2 * pair) rNext targetLeaf cw s0
      let (rNd, rSv) ← bgsLeafOneM pos layer owner (2 * pair + 1) rNext targetLeaf cw s1
      let svL := match lSv with | some m => [m] | none => []
      let svR := match rSv with | some m => [m] | none => []
      bgsMergeEdgeM pos layer owner 0 pair targetLeaf cw lNd rNd svL svR
  | k + 1, base => do
      let (lNd, svL) ← bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base)
      let (rNd, svR) ← bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base + 1)
      bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw (chainNodeOf lNd) (chainNodeOf rNd) svL svR

/-- Full 32-leaf BGS owner tree (`k = 4, base = 0`); the raw answer is the owner root (`merkleNodeOf`). -/
def bgsOwnerTreeM (skSeed : BitVec 128) (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) : OracleComp HashSpec (BitVec 256 × List Node) :=
  bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw 4 0

/-- Build all `nOwners` owners of BGS layer `layer` in order, saving the 6 signature nodes of `openOwner`. -/
def bgsBuildLayerOwnersM (skSeed : BitVec 128) (pos layer : Nat) (rNext : Option (List (BitVec 256)))
    (openOwner : Nat) (targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat) :
    Nat → List (BitVec 256) → List Node → OracleComp HashSpec (List (BitVec 256) × List Node)
  | 0, roots, saved => pure (roots.reverse, saved)
  | rem + 1, roots, saved => do
      let owner := nOwners - (rem + 1)
      let res ← bgsOwnerTreeM skSeed pos layer owner rNext
        (if owner = openOwner then some targetLeaf else none)
        (if owner = openOwner then some cw else none)
      let saved' := if owner = openOwner then res.2 else saved
      bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem (res.1 :: roots) saved'

/-- Codeword of BGS layer `s` (`d180Unrank` of the unranked index). -/
def layerCw (gd : GoodDigest) (s : Nat) : BgsDigits :=
  if hsLt : s < BGS_R then d180Unrank (gd.ranks ⟨s, hsLt⟩) else d180Unrank ⟨0, by decide⟩

/-- Build BGS layers `s = rem - 1` down to `0` bottom-up (`rem = 9` builds layers `8 .. 0`). -/
def bgsSignLayersM (skSeed : BitVec 128) (gd : GoodDigest) :
    Nat → Option (List (BitVec 256)) → List Node → OracleComp HashSpec (List (BitVec 256) × List Node)
  | 0, rNext, sigNodes => pure (rNext.getD [], sigNodes)
  | rem + 1, rNext, sigNodes => do
      let s := rem
      let openOwner := openOwnerNat gd s
      let targetLeaf := if hsLt : s < BGS_R then (gd.leaves ⟨s, hsLt⟩).val else 0
      let cw := layerCw gd s
      let (roots, layerSaved) ←
        bgsBuildLayerOwnersM skSeed gd.pos.toNat s rNext openOwner targetLeaf cw
          (bgsLayerOwners s) (bgsLayerOwners s) [] []
      bgsSignLayersM skSeed gd rem (some roots) (sigNodes ++ layerSaved)

/-- Reduce one level of the layer-0 owner Merkle tree (pair adjacent raw answers left-to-right,
    each consumed as `merkleNodeOf`). -/
def bgsMerklePairM (pos h : Nat) :
    Nat → List (BitVec 256) → List (BitVec 256) → OracleComp HashSpec (List (BitVec 256))
  | _, [], acc => pure acc.reverse
  | _, [_], acc => pure acc.reverse
  | idx, a :: b :: rest, acc => do
      let ans ← hQuery (wireBgsMerkle pos 0 h idx (merkleNodeOf a) (merkleNodeOf b))
      bgsMerklePairM pos h (idx + 1) rest (ans :: acc)

/-- Reduce `2^(rem+1)` layer-0 owner root answers via `rem` binary Merkle levels, saving
    `merkleNodeOf cur[idx ^^^ 1]` at each level; returns the remaining raw answers (`2` of them). -/
def bgsMerkleReduceM (pos : Nat) :
    Nat → Nat → Nat → List (BitVec 256) → List Node → OracleComp HashSpec (List (BitVec 256) × List Node)
  | 0, _, _, cur, auth => pure (cur, auth.reverse)
  | rem + 1, h, idx, cur, auth => do
      let sib := merkleNodeOf (cur.getD (idx ^^^ 1) 0)
      let nxt ← bgsMerklePairM pos h 0 cur []
      bgsMerkleReduceM pos rem (h + 1) (idx / 2) nxt (sib :: auth)

/-- Full BGS-CC FTS signing (`704,158` blocks, `58` signature nodes). The forest root (height `u - 1 = 3`)
    is merged: its two children are returned for layer 0's `wireHWots`. -/
def bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    OracleComp HashSpec ((Node × Node) × List Node) := do
  let (layer0Roots, layerSigNodes) ← bgsSignLayersM skSeed gd BGS_R none []
  let (top2, uAuth) ← bgsMerkleReduceM gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val layer0Roots []
  let idx2 := gd.uIdx.val / 2 ^ (BGS_U - 1)
  pure ((merkleNodeOf (top2.getD 0 0), merkleNodeOf (top2.getD 1 0)),
    layerSigNodes ++ uAuth ++ [merkleNodeOf (top2.getD (idx2 ^^^ 1) 0)])

/-- Verify `rem` levels of a BGS owner tree bottom-up from height `h0` (`j = 4 - h0`). The state is
    `(chain-type current node, raw answer of the last wireBgsNode)`. -/
def bgsVerifyOwnerClimbM (pos layer owner : Nat) (cw : BgsDigits) (sigLayer : List Node) :
    Nat → Nat → Nat → Node × BitVec 256 → OracleComp HashSpec (Node × BitVec 256)
  | 0, _, _, st => pure st
  | rem + 1, h0, idx, st => do
      let j := BGS_L - 1 - h0
      let cap := bgsCap j
      let e := if hj : j < 6 then (cw ⟨j, hj⟩).val else 0
      let sibIdx := idx ^^^ 1
      let sibSig := sigLayer.getD j 0
      let gCur ← bgsGuardChainM pos layer owner j idx 0 cap st.1
      let gSib ← bgsGuardChainM pos layer owner j sibIdx (cap - e) e sibSig
      let left := if idx % 2 = 0 then gCur else gSib
      let right := if idx % 2 = 0 then gSib else gCur
      let ans ← hQuery (wireBgsNode pos 0 layer owner j (idx / 2) left right)
      bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem (h0 + 1) (idx / 2) (chainNodeOf ans, ans)

/-- Verifier leaf node: `chainNodeOf (wireBgsLeaf …)` on layers `0..7`, the guard top on the bottom layer. -/
def bgsVerifyLeafNodeM (pos layer owner leaf : Nat) (gEnd : Node)
    (childRoot : Option (BitVec 256)) : OracleComp HashSpec Node := do
  let a ← hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd (childRoot.map merkleNodeOf))
  pure (chainNodeOf a)

/-- Verify one BGS layer (`s ∈ 0..8`) given `childRoot` (`none` at `s = 8`: the leaf is the guard top)
    and its 6 signature nodes `sigLayer`; returns the raw owner-root answer. -/
def bgsVerifyLayerM (pos layer owner leaf : Nat) (cw : BgsDigits)
    (childRoot : Option (BitVec 256)) (sigLayer : List Node) : OracleComp HashSpec (BitVec 256) := do
  let eLeaf := (cw ⟨5, by decide⟩).val
  let leafSig := sigLayer.getD BGS_L 0
  let gEnd ← bgsGuardChainM pos layer owner BGS_L leaf (bgsCap BGS_L - eLeaf) eLeaf leafSig
  let leafNd ← bgsVerifyLeafNodeM pos layer owner leaf gEnd childRoot
  let r ← bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (leafNd, 0)
  pure r.2

/-- Verify BGS layers `s = rem - 1` down to `0` bottom-up (`rem = 9` verifies `8 .. 0`). -/
def bgsVerifyLayersM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    Nat → Option (BitVec 256) → OracleComp HashSpec (BitVec 256)
  | 0, cur => pure (cur.getD 0)
  | rem + 1, childRoot => do
      let s := rem
      let owner := openOwnerNat gd s
      let leaf := if hsLt : s < BGS_R then (gd.leaves ⟨s, hsLt⟩).val else 0
      let cw := layerCw gd s
      let sigLayer := sliceNodes nodes (bgsLayerSigBase s) (BGS_L + 1)
      let nextRoot ← bgsVerifyLayerM gd.pos.toNat s owner leaf cw childRoot sigLayer
      bgsVerifyLayersM gd nodes rem (some nextRoot)

/-- Climb the layer-0 owner Merkle auth path bottom-up, hashing every level. -/
def bgsVerifyMerkleM (pos : Nat) :
    Nat → Nat → List Node → BitVec 256 → OracleComp HashSpec (BitVec 256)
  | _, _, [], cur => pure cur
  | h, idx, sib :: rest, cur => do
      let left := if idx % 2 = 0 then merkleNodeOf cur else sib
      let right := if idx % 2 = 0 then sib else merkleNodeOf cur
      let ans ← hQuery (wireBgsMerkle pos 0 h (idx / 2) left right)
      bgsVerifyMerkleM pos (h + 1) (idx / 2) rest ans

/-- Children `(left, right)` of a merged root from the path node `cur` (raw), its index and the top sibling. -/
def mergedChildren (idx : Nat) (cur : BitVec 256) (sib : Node) : Node × Node :=
  if idx % 2 = 0 then (merkleNodeOf cur, sib) else (sib, merkleNodeOf cur)

/-- Full BGS-CC FTS verification (`443` blocks): returns the forest root's two children (merged). -/
def bgsVerifyFtsM (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    OracleComp HashSpec (Node × Node) := do
  let owner0Root ← bgsVerifyLayersM gd nodes BGS_R none
  let uAuth := sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U
  let top ← bgsVerifyMerkleM gd.pos.toNat 0 gd.uIdx.val (uAuth.take (BGS_U - 1)) owner0Root
  pure (mergedChildren (gd.uIdx.val / 2 ^ (BGS_U - 1)) top (uAuth.getD (BGS_U - 1) 0))

/-! ### Hypertree WOTS+C Ideal Primitives (`d = 4, H = 37`, 0-Indexed `wireH` Height) -/

/-- WOTS chain-step reduction (`wireF`): step `0` is the true-width step-1 node (`step1NodeOf`),
    later steps reduce to `chainNodeOf` (`134·2^121`). -/
def chainRed (start : Nat) (ans : BitVec 256) : Node :=
  if start = 0 then step1NodeOf ans else chainNodeOf ans

/-- Apply `steps` HT WOTS chain steps starting from `start` on `nd`. -/
def chainM (layer tree leaf chain : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF layer tree leaf chain start nd)
      chainM layer tree leaf chain (start + 1) steps (chainRed start ans)

theorem chainM_add (layer tree leaf chain : Nat) :
    ∀ s1 s2 start nd,
      (do let mid ← chainM layer tree leaf chain start s1 nd
          chainM layer tree leaf chain (start + s1) s2 mid) =
      chainM layer tree leaf chain start (s1 + s2) nd := by
  intro s1
  induction s1 with
  | zero => intro s2 start nd; simp [chainM]
  | succ s1 ih =>
    intro s2 start nd
    rw [show s1 + 1 + s2 = (s1 + s2) + 1 by omega]
    simp only [chainM, bind_assoc]
    congr 1; funext ans
    rw [show start + (s1 + 1) = (start + 1) + s1 by omega]
    exact ih s2 (start + 1) (chainRed start ans)

/-- Run one HT chain and optionally save the intermediate node at step `maxStep - vf ci`. -/
def chainWithSave (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveV with
  | none => do
      let e ← chainM layer tree leaf ci 0 maxStep s
      pure (e, none)
  | some vf => do
      let v := vf ci
      let st := maxStep - v
      let mid ← chainM layer tree leaf ci 0 st s
      let e ← chainM layer tree leaf ci st v mid
      pure (e, some mid)

/-- Compute all `htL layer` chains of one HT leaf (2-in-1 PRF + `htWotsLeafBlocks layer`-block `wireWotsLeaf`). -/
def leafM (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) : OracleComp HashSpec (BitVec 256 × List Node) := do
  let L := htL layer
  let maxStep := htW layer - 1
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (ends saved : List Node) :
      OracleComp HashSpec (List Node × List Node) :=
    match rem with
    | 0 => pure (ends.reverse, saved.reverse)
    | rem + 1 => do
        let ans ← hQuery (wirePrfHt layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let (e0, sv0) ← chainWithSave layer tree leaf (2 * pair) maxStep saveV s0
        let ends1 := e0 :: ends
        let saved1 := match sv0 with | some nd => nd :: saved | none => saved
        if 2 * pair + 1 < L then do
          let (e1, sv1) ← chainWithSave layer tree leaf (2 * pair + 1) maxStep saveV s1
          let ends2 := e1 :: ends1
          let saved2 := match sv1 with | some nd => nd :: saved1 | none => saved1
          goPairs (pair + 1) rem ends2 saved2
        else
          goPairs (pair + 1) rem ends1 saved1
  let (endpoints, saved) ← goPairs 0 numPairs [] []
  let leafAns ← hQuery (wireWotsLeaf layer tree leaf endpoints)
  pure (leafAns, saved)

/-- `skip_top` target leaf (`CONTRACT_2899.md` §5.4): every chain runs only the `w - 1 - v_ci` steps up
    to its revealed node (saved); no tails, no `wireWotsLeaf`. -/
def leafSkipM (skSeed : BitVec 128) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OracleComp HashSpec (List Node) := do
  let L := htL layer
  let maxStep := htW layer - 1
  let numPairs := (L + 1) / 2
  let rec goPairs (pair : Nat) (rem : Nat) (saved : List Node) : OracleComp HashSpec (List Node) :=
    match rem with
    | 0 => pure saved.reverse
    | rem + 1 => do
        let ans ← hQuery (wirePrfHt layer tree leaf pair skSeed)
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        let m0 ← chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0
        if 2 * pair + 1 < L then do
          let m1 ← chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1
          goPairs (pair + 1) rem (m1 :: m0 :: saved)
        else
          goPairs (pair + 1) rem (m0 :: saved)
  goPairs 0 numPairs []

/-- EXT-PAD secret pad leaf (`leaf ≥ htN layer`: only layer `3`, leaves `416..511`). The pair-`0` PRF answer
    (disjoint from every present leaf's PRF query) is split into its two `128`-bit halves, which are hashed as a
    2-endpoint WOTS leaf (`Site.htLeaf layer tree leaf` with parents `Seed.ht … 0`, `Seed.ht … 1`). Raw answer;
    consumed through `merkleNodeOf` like every other HT leaf. Cost `1 + htWotsLeafBlocks layer` blocks. -/
def padLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) : OracleComp HashSpec (BitVec 256) := do
  let ans ← hQuery (wirePrfHt layer tree leaf 0 skSeed)
  hQuery (wireWotsLeaf layer tree leaf [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)])

/-- Post-order recursive HT Merkle treehash over leaves `0 .. 2^h - 1` (0-indexed merge height); leaf
    `i ≥ htN layer` is the EXT-PAD secret pad leaf (`padLeafM`). Returns `(root, authPath, savedChains)`. -/
def treehashM (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node × List Node)
  | 0, base => do
      if base < htN layer then do
        let sv := match targetLeaf with
          | some tl => if tl = base then saveV else none
          | none => none
        let (nd, saved) ← leafM skSeed layer tree base sv
        pure (nd, [], saved)
      else do
        let nd ← padLeafM skSeed layer tree base
        pure (nd, [], [])
  | h + 1, base => do
      let (left, authL, svL) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base)
      let (right, authR, svR) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base + 1)
      let ans ← hQuery (wireH layer tree base h (merkleNodeOf left) (merkleNodeOf right))
      let root := ans
      match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (root, authL ++ [merkleNodeOf right], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (root, authR ++ [merkleNodeOf left], svR)
          else
            pure (root, [], [])

/-- Merged layer tree (`htMerged l`, layers `0..2`): the two height-`(h-1)` halves, root NOT hashed;
    returns the root's children, the auth path (`h` nodes, the last is the sibling half) and the saved chains. -/
def treeTopM (skSeed : BitVec 128) (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) := do
  let hl := htHeight layer
  let (left, authL, svL) ← treehashM skSeed layer tree targetLeaf saveV (hl - 1) 0
  let (right, authR, svR) ← treehashM skSeed layer tree targetLeaf saveV (hl - 1) 1
  let ch := (merkleNodeOf left, merkleNodeOf right)
  match targetLeaf with
  | none => pure (ch, [], [])
  | some tl =>
      if tl / 2 ^ (hl - 1) = 0 then pure (ch, authL ++ [merkleNodeOf right], svL)
      else pure (ch, authR ++ [merkleNodeOf left], svR)

/-- `skip_top` signer tree (layer 3): siblings of the target path are built in full (`treehashM`), the
    target leaf by `leafSkipM`, and no ancestor of the target is hashed. Returns `(authPath, savedChains)`. -/
def treehashSkipM (skSeed : BitVec 128) (layer tree tl : Nat) (vf : Nat → Nat) :
    Nat → Nat → OracleComp HashSpec (List Node × List Node)
  | 0, base => do
      let saved ← leafSkipM skSeed layer tree base vf
      pure ([], saved)
  | h + 1, base => do
      if tl / 2 ^ h = 2 * base then do
        let (authL, svL) ← treehashSkipM skSeed layer tree tl vf h (2 * base)
        let (right, _, _) ← treehashM skSeed layer tree none none h (2 * base + 1)
        pure (authL ++ [merkleNodeOf right], svL)
      else do
        let (left, _, _) ← treehashM skSeed layer tree none none h (2 * base)
        let (authR, svR) ← treehashSkipM skSeed layer tree tl vf h (2 * base + 1)
        pure (authR ++ [merkleNodeOf left], svR)

/-- Cached binary Merkle tree of Layer 3 built upfront before `H_msg` search (`392,639` blocks = exact `keygenIdeal` trace). -/
inductive MerkleTree where
  | leaf (val : BitVec 256)
  | node (val : BitVec 256) (left right : MerkleTree)

def MerkleTree.root : MerkleTree → BitVec 256
  | .leaf v => v
  | .node v _ _ => v

def MerkleTree.leftChild : MerkleTree → Node
  | .leaf _ => 0
  | .node _ l _ => merkleNodeOf l.root

def MerkleTree.rightChild : MerkleTree → Node
  | .leaf _ => 0
  | .node _ _ r => merkleNodeOf r.root

def MerkleTree.authPath : Nat → Nat → MerkleTree → List Node
  | 0, _, _ => []
  | h + 1, tl, .node _ l r =>
      if (tl / 2 ^ h) % 2 = 0 then l.authPath h tl ++ [merkleNodeOf r.root]
      else r.authPath h tl ++ [merkleNodeOf l.root]
  | _ + 1, _, .leaf _ => []

def MerkleTree.leafAt : Nat → Nat → MerkleTree → BitVec 256
  | 0, _, t => t.root
  | h + 1, tl, .node _ l r =>
      if (tl / 2 ^ h) % 2 = 0 then l.leafAt h tl else r.leafAt h tl
  | _ + 1, _, .leaf v => v

/-- Post-order recursive Merkle cache builder issuing the exact same query sequence as `treehashM … none none`. -/
def buildTreeCacheM (skSeed : BitVec 128) (layer tree : Nat) :
    Nat → Nat → OracleComp HashSpec MerkleTree
  | 0, base => do
      if base < htN layer then do
        let (nd, _) ← leafM skSeed layer tree base none
        pure (.leaf nd)
      else do
        let nd ← padLeafM skSeed layer tree base
        pure (.leaf nd)
  | h + 1, base => do
      let l ← buildTreeCacheM skSeed layer tree h (2 * base)
      let r ← buildTreeCacheM skSeed layer tree h (2 * base + 1)
      let ans ← hQuery (wireH layer tree base h (merkleNodeOf l.root) (merkleNodeOf r.root))
      pure (.node ans l r)

/-- Build the full layer-3 Merkle cache upfront (`392,639` blocks = exact `keygenIdeal` query trace). -/
def buildL3CacheM (skSeed : BitVec 128) : OracleComp HashSpec MerkleTree :=
  buildTreeCacheM skSeed 3 0 (htHeight 3) 0

/-- Target `H_msg` carry function from the upfront L3 cache (`auth[3][8]` = `L3_top[1 - leaf3/256]`). -/
def l3CarryFn (l3Cache : MerkleTree) : Nat → Nat :=
  l3TopCarryFn l3Cache.leftChild l3Cache.rightChild

/-- Signer side of HT layer `l` at `(tree, leaf)` with step vector `vf`: merged layers call `treeTopM`;
    layer 3 computes ONLY `leafSkipM` (`532` blocks) and reads `auth[3]` directly from `l3Cache` (`0` blocks). -/
def htLayerSignM (skSeed : BitVec 128) (l3Cache : MerkleTree) (layer tree leaf : Nat) (vf : Nat → Nat) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) :=
  if htMerged layer then treeTopM skSeed layer tree (some leaf) (some vf)
  else do
    let sv ← leafSkipM skSeed layer tree leaf vf
    pure ((0, 0), l3Cache.authPath (htHeight layer) leaf, sv)

/-- Climb HT `auth` path bottom-to-top from `(h = 0, leafIdx, cur)` with 0-indexed `wireH` height. -/
def authClimbM (layer tree : Nat) :
    Nat → Nat → List Node → BitVec 256 → OracleComp HashSpec (BitVec 256)
  | _, _, [], cur => pure cur
  | h, idx, sib :: rest, cur => do
      let left := if idx % 2 = 0 then merkleNodeOf cur else sib
      let right := if idx % 2 = 0 then sib else merkleNodeOf cur
      let ans ← hQuery (wireH layer tree (idx / 2) h left right)
      authClimbM layer tree (h + 1) (idx / 2) rest ans

/-- Verify one HT leaf: reconstruct the `htL layer` chain ends and hash the WOTS leaf (raw answer). -/
def verifyLeafM (layer tree leaf : Nat) (vf : Nat → Nat) (chains : List Node) :
    OracleComp HashSpec (BitVec 256) := do
  let maxStep := htW layer - 1
  let rec goChains (ci : Nat) (cs : List Node) (acc : List Node) : OracleComp HashSpec (List Node) :=
    match cs with
    | [] => pure acc.reverse
    | c :: rest => do
        let v := vf ci
        let e ← chainM layer tree leaf ci (maxStep - v) v c
        goChains (ci + 1) rest (e :: acc)
  let endpoints ← goChains 0 chains []
  hQuery (wireWotsLeaf layer tree leaf endpoints)

/-! ### Top-Level Ideal Programs (`keygenIdeal`, `signIdeal`, `verifyIdeal`, `idealProgram`) -/

def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

/-- Top public key `pkRoot`: the low `128` bits of the layer-3 root answer. -/
def pkRootOf (ans : BitVec 256) : PublicKey := ans.extractLsb' 0 128

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0
  pure (some (pkRootOf root))

/-- Irreducible wrapper around `leafM ... none` for the height-0 sibling leaf (keeps `isDefEq` instant). -/
irreducible_def sibLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) :
    OracleComp HashSpec (BitVec 256 × List Node) :=
  leafM skSeed layer tree leaf none

/-- Sibling `auth[l][0]` node for B1 carry: computed by `sibLeafM` on layers `0..2`, read from `l3Cache` on layer 3 (`0` blocks). -/
def sibNodeM (skSeed : BitVec 128) (l3Cache : MerkleTree) (layer tree leaf : Nat) : OracleComp HashSpec Node :=
  if htMerged layer then do
    let a ← sibLeafM skSeed layer tree leaf
    pure (merkleNodeOf a.1)
  else
    pure (merkleNodeOf (l3Cache.leafAt (htHeight layer) leaf))

/-- Hypertree signing loop with upfront `l3Cache`: accumulates the HT step-1 nodes, the non-step-1 chains,
    the carried-stripped auth nodes (layer order `0..3`, with both `auth[l][0]` and `auth[3][8]` stripped)
    and the counters (reversed). `none` = some layer's PR counter range is exhausted. -/
def signHtLoop (skSeed : BitVec 128) (l3Cache : MerkleTree) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Option (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (some (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let sibNd ← sibNodeM skSeed l3Cache l tree (leaf ^^^ 1)
      let targetCarry := auth0Carry l sibNd
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsTarget l targetCarry) (htMaxCtr l) 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← htLayerSignM skSeed l3Cache l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoop skSeed l3Cache rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ htAuthStrip l authL) (ctrL :: ctrs)

/-- Signer outcome of one accepted `R_i`: the randomizer, the `59` FTS nodes and the HT pieces. -/
abbrev SignRes := RVal × List Node × (List Node × List Node × List Node × List Nat)

/-- `H_msg` trial loop with Joint `X49` top-tree carry (`l3CarryFn l3Cache`) and path rejection. -/
def signTryLoop (skSeed : BitVec 128) (r0 : RVal) (msg : Message) (l3Cache : MerkleTree) :
    Nat → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _ => pure none
  | fuel + 1, i => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgTarget (l3CarryFn l3Cache) ans with
      | none => signTryLoop skSeed r0 msg l3Cache fuel (i + 1)
      | some gd => do
          let (children, fts) ← bgsSignFtsM skSeed gd
          let htRes ← signHtLoop skSeed l3Cache D_LAYERS gd.pos.toNat children [] [] [] []
          match htRes with
          | none => signTryLoop skSeed r0 msg l3Cache fuel (i + 1)
          | some res => pure (some (rAt r0 i, fts, res))

/-! #### Memoized path rejection on layers `2` and `3` + SIGN-CAP (`REJ_CAP = 19`) -/

/-- `signHtLoop` that reports the failing layer: `Sum.inl l` iff layer `l`'s counter range is exhausted. -/
def signHtLoopE (skSeed : BitVec 128) (l3Cache : MerkleTree) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Sum Nat (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (Sum.inr (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let sibNd ← sibNodeM skSeed l3Cache l tree (leaf ^^^ 1)
      let targetCarry := auth0Carry l sibNd
      let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsTarget l targetCarry) (htMaxCtr l) 0
      match found with
      | none => pure (Sum.inl l)
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← htLayerSignM skSeed l3Cache l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoopE skSeed l3Cache rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ htAuthStrip l authL) (ctrL :: ctrs)

structure MemoPR where
  b2 : Finset Nat
  b3 : Finset Nat

def MemoPR.empty : MemoPR := ⟨∅, ∅⟩

def memoIdx (l pos : Nat) : Nat := pos / 2 ^ htBitOffset l

def memoSkip (m : MemoPR) (pos : Nat) : Bool :=
  decide (memoIdx 3 pos ∈ m.b3) || decide (memoIdx 2 pos ∈ m.b2)

def memoAdd (m : MemoPR) (l pos : Nat) : MemoPR :=
  if l = 2 then { m with b2 := insert (memoIdx 2 pos) m.b2 }
  else if l = 3 then { m with b3 := insert (memoIdx 3 pos) m.b3 }
  else m

/-- SIGN-CAP (`W9B_SPEC.json`): `REJ_CAP = 19` (`20` non-skipped attempts, `PR = [22, 23, 25, 30]`). -/
def REJ_CAP : Nat := 15

def signTryLoopMemo (skSeed : BitVec 128) (r0 : RVal) (msg : Message) (l3Cache : MerkleTree) :
    Nat → Nat → MemoPR → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _, _, _ => pure none
  | fuel + 1, i, m, k => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgTarget (l3CarryFn l3Cache) ans with
      | none => signTryLoopMemo skSeed r0 msg l3Cache fuel (i + 1) m k
      | some gd =>
          if memoSkip m gd.pos.toNat then signTryLoopMemo skSeed r0 msg l3Cache fuel (i + 1) m k
          else do
            let (children, fts) ← bgsSignFtsM skSeed gd
            let htRes ← signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat children [] [] [] []
            match htRes with
            | Sum.inl l =>
                if k = REJ_CAP then pure none
                else signTryLoopMemo skSeed r0 msg l3Cache fuel (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)
            | Sum.inr res => pure (some (rAt r0 i, fts, res))

/-- The sign program: `wirePrfMsg`, then upfront `buildL3CacheM` (`392,639` blocks), then `signTryLoopMemo`. -/
def signIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let l3Cache ← buildL3CacheM (skSeedOf sk)
  let res ← signTryLoopMemo (skSeedOf sk) (rOfAns rAns) msg l3Cache M_FTS 0 MemoPR.empty 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (encodeSig (mkParsedSig r fts s1s oths auths ctrsHt)))

/-- Un-memoized sign program (same upfront `wirePrfMsg` + `buildL3CacheM`), kept for downstream transfer. -/
def signIdealPlain (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let l3Cache ← buildL3CacheM (skSeedOf sk)
  let res ← signTryLoop (skSeedOf sk) (rOfAns rAns) msg l3Cache M_FTS 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (encodeSig (mkParsedSig r fts s1s oths auths ctrsHt)))

/-- Verifier hypertree loop: merged layers hand the root's children to the next `H_wots`; the top layer
    returns its raw root answer. -/
def verifyHtLoop (p : ParsedSig) : Nat → Nat → Node × Node → OracleComp HashSpec (Option (BitVec 256))
  | 0, _, _ => pure none
  | rem + 1, remPos, cur => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := p.ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩
      let wAns ← hQuery (wireHWots l tree leaf ctrL cur.1 cur.2)
      match decodeHWotsCarry l wAns with
      | none => pure none
      | some (vHt, carry) => do
          let rawAuth := htAuthOf p l
          match auth0Reconstruct l (rawAuth.getD 0 0) carry with
          | none => pure none
          | some auth0 => do
              let chains := reconstructWotsChains l vHt (htStep1Of p l) (htOthersOf p l)
              let leafAns ← verifyLeafM l tree leaf (htVf vHt) chains
              let auth := auth0 :: rawAuth.tail
              if htMerged l then do
                let top ← authClimbM l tree 0 leaf (auth.take (hl - 1)) leafAns
                verifyHtLoop p rem tree (mergedChildren (leaf / 2 ^ (hl - 1)) top (auth.getD (hl - 1) 0))
              else do
                let top ← authClimbM l tree 0 leaf auth leafAns
                pure (some top)

def verifyIdeal (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := input
  match decodeSig sig with
  | none => pure none
  | some p => do
      let hAns ← hQuery (wireHMsg p.r msg)
      match decodeHMsgCarry hAns with
      | none => pure none
      | some (gd, carryMsg) => do
          match auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
          | none => pure none
          | some a38 => do
              let p' := withAuth38 p a38
              let children ← bgsVerifyFtsM gd (bgsNodesOf p')
              let topRes ← verifyHtLoop p' D_LAYERS gd.pos.toNat children
              match topRes with
              | none => pure none
              | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

def idealProgram : (p : Program) → Input bgs4Sizes p → OracleComp HashSpec (Option (Output bgs4Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => signIdeal input
  | .verify, input => verifyIdeal input

/-! ### Exact Compression Block Counts -/

theorem compBlocks_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd,
      compBlocks h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [bgsGuardChainM]
  | succ steps ih =>
    intro start nd
    unfold bgsGuardChainM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, evalWithAnswerFn_hQuery, ih]
    omega

theorem compBlocks_bgsGuardWithSave (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hle : ∀ v, saveE = some v → v ≤ cap) :
    compBlocks h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) = cap := by
  unfold bgsGuardWithSave
  cases saveE with
  | none => rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_pure]; omega
  | some v =>
    have hv := hle v rfl
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_pure]
    omega

/-- Valid BGS codeword predicate (every `bgsUnrank r`, hence every `d180Unrank k`, satisfies this). -/
def validBgsCw (cw : Option BgsDigits) : Prop :=
  match cw with
  | none => True
  | some d => ∀ j : Fin 6, (d j).val ≤ bgsCap j.val

theorem validBgsCw_unrank (r : Fin BGS_N) : validBgsCw (some (bgsUnrank r)) :=
  fun j => bgsUnrank_cap r j

theorem validBgsCw_d180 (k : Fin BGS_NP) : validBgsCw (some (d180Unrank k)) :=
  fun j => d180Unrank_cap k j

theorem validBgsCw_layerCw (gd : GoodDigest) (s : Nat) : validBgsCw (some (layerCw gd s)) := by
  unfold layerCw; split_ifs <;> exact validBgsCw_d180 _

/-- `wireBgsLeaf` blocks of one leaf: `1` on layers `0..6`, `0` on the bottom layer (guard top). -/
def leafHashBlocks (_rNext : Option (List (BitVec 256))) : Nat := 1

theorem compBlocks_bgsLeafOneM (h : Hash) (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) (sd : Node) :
    compBlocks h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) =
      bgsCap BGS_L + leafHashBlocks rNext := by
  unfold bgsLeafOneM
  rw [compBlocks_bind, compBlocks_bgsGuardWithSave]
  · rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeaf, compBlocks_pure]; rfl
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, rfl⟩
    exact hcw ⟨5, by decide⟩

theorem compBlocks_bgsMergeEdgeM (h : Hash) (pos layer owner height base : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node) :
    compBlocks h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR) =
      2 * bgsCap (BGS_L - 1 - height) + 1 := by
  unfold bgsMergeEdgeM
  rw [compBlocks_bind, compBlocks_bgsGuardWithSave, compBlocks_bind, compBlocks_bgsGuardWithSave,
    compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode]
  · have htail : ∀ (root : BitVec 256) (sv1 sv2 : List Node), compBlocks h (match targetLeaf with
        | none => pure (root, [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, sv1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, sv2)
            else pure (root, [])) = 0 := by
      intro root _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [htail]; omega
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩
    exact hcw ⟨BGS_L - 1 - height, hj⟩
  · intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩
    exact hcw ⟨BGS_L - 1 - height, hj⟩

/-- Exact blocks of a BGS owner subtree of height `k + 1` (`lb` = `wireBgsLeaf` blocks per leaf). -/
def bgsSubtreeBlocks (lb : Nat) : Nat → Nat
  | 0 => 1 + 2 * (bgsCap BGS_L + lb) + 2 * bgsCap (BGS_L - 1) + 1
  | k + 1 => 2 * bgsSubtreeBlocks lb k + 2 * bgsCap (BGS_L - 1 - (k + 1)) + 1

theorem compBlocks_bgsOwnerSubtreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    ∀ k base,
      compBlocks h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base) =
        bgsSubtreeBlocks (leafHashBlocks rNext) k := by
  intro k
  induction k with
  | zero =>
    intro base
    unfold bgsOwnerSubtreeM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf,
      compBlocks_bind, compBlocks_bgsLeafOneM _ _ _ _ _ _ _ _ hcw,
      compBlocks_bind, compBlocks_bgsLeafOneM _ _ _ _ _ _ _ _ hcw,
      compBlocks_bgsMergeEdgeM _ _ _ _ _ _ _ _ hcw]
    simp only [bgsSubtreeBlocks, Nat.sub_zero]; omega
  | succ k ih =>
    intro base
    unfold bgsOwnerSubtreeM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bgsMergeEdgeM _ _ _ _ _ _ _ _ hcw]
    simp only [bgsSubtreeBlocks]; omega

/-- Owner-tree blocks: `681` on layers `0..7`, `649` on the bottom layer. -/
def ownerBlocks (rNext : Option (List (BitVec 256))) : Nat :=
  if rNext.isSome then BGS_OWNER_BLOCKS else BGS_OWNER7_BLOCKS

theorem compBlocks_bgsOwnerTreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    compBlocks h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) = ownerBlocks rNext := by
  rw [bgsOwnerTreeM, compBlocks_bgsOwnerSubtreeM h skSeed pos layer owner rNext targetLeaf cw hcw 4 0]
  cases rNext <;>
    simp only [ownerBlocks, leafHashBlocks, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ↓reduceIte] <;> decide

theorem compBlocks_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat)
    (hcw : validBgsCw (some cw)) :
    ∀ rem roots saved,
      compBlocks h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved) =
        rem * ownerBlocks rNext := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    rw [compBlocks_bind, compBlocks_bgsOwnerTreeM h skSeed pos layer _ rNext _ _
      (by split_ifs; exact hcw; trivial), ih]
    ring

/-- Layers `0 .. rem - 1` built on top of a non-bottom child (`rNext = some _`). -/
theorem compBlocks_bgsSignLayersM_some (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rs sigNodes,
      compBlocks h (bgsSignLayersM skSeed gd rem (some rs) sigNodes) =
        ∑ s ∈ Finset.range rem, bgsLayerOwners s * BGS_OWNER_BLOCKS := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsSignLayersM]
  | succ rem ih =>
    intro rs sigNodes
    unfold bgsSignLayersM
    dsimp only
    rw [compBlocks_bind, compBlocks_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem _ _ _ _ _
      (validBgsCw_layerCw gd rem), ih, Finset.sum_range_succ]
    simp only [ownerBlocks, Option.isSome_some, ↓reduceIte]
    ring

theorem compBlocks_bgsSignLayersM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) (rem : Nat)
    (sigNodes : List Node) :
    compBlocks h (bgsSignLayersM skSeed gd (rem + 1) none sigNodes) =
      bgsLayerOwners rem * BGS_OWNER7_BLOCKS + ∑ s ∈ Finset.range rem, bgsLayerOwners s * BGS_OWNER_BLOCKS := by
  unfold bgsSignLayersM
  dsimp only
  rw [compBlocks_bind, compBlocks_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem _ _ _ _ _
    (validBgsCw_layerCw gd rem), compBlocks_bgsSignLayersM_some]
  simp [ownerBlocks]

theorem compBlocks_bgsMerklePairM (h : Hash) (pos height : Nat) :
    ∀ idx cur acc,
      compBlocks h (bgsMerklePairM pos height idx cur acc) = cur.length / 2 := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton a => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih]
    simp only [List.length_cons]; omega

theorem length_bgsMerklePairM (h : Hash) (pos height : Nat) :
    ∀ idx cur acc,
      (evalWithAnswerFn h (bgsMerklePairM pos height idx cur acc)).length = acc.length + cur.length / 2 := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _; simp [bgsMerklePairM]
  | singleton a => intro _; simp [bgsMerklePairM]
  | cons_cons a b rest ih =>
    intro acc
    unfold bgsMerklePairM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ih]
    simp only [List.length_cons]; omega

theorem compBlocks_bgsMerkleReduceM (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, cur.length = 2 ^ (rem + 1) →
      compBlocks h (bgsMerkleReduceM pos rem height idx cur auth) = 2 ^ (rem + 1) - 2 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; simp [bgsMerkleReduceM]
  | succ rem ih =>
    intro height idx cur auth hlen
    unfold bgsMerkleReduceM
    rw [compBlocks_bind, compBlocks_bgsMerklePairM, hlen]
    have hlen' : (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).length = 2 ^ (rem + 1) := by
      rw [length_bgsMerklePairM, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    rw [ih _ _ _ _ hlen', pow_succ, pow_succ]
    have hpos : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
    omega

theorem length_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat) :
    ∀ rem roots saved,
      (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw nOwners rem roots saved)).1.length =
        roots.length + rem := by
  intro rem
  induction rem with
  | zero => intro roots _; simp [bgsBuildLayerOwnersM]
  | succ rem ih =>
    intro roots saved
    unfold bgsBuildLayerOwnersM
    rw [evalWithAnswerFn_bind, ih]
    simp only [List.length_cons]; omega

theorem length_bgsSignLayersM_fst (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem rNext sigNodes, rem > 0 →
      (evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext sigNodes)).1.length = BGS_O := by
  intro rem
  induction rem with
  | zero => intro _ _ h0; omega
  | succ rem ih =>
    intro rNext sigNodes _
    unfold bgsSignLayersM
    dsimp only
    rw [evalWithAnswerFn_bind]
    cases rem with
    | zero =>
      simp only [bgsSignLayersM, evalWithAnswerFn_pure, Option.getD_some]
      simpa [bgsLayerOwners] using
        length_bgsBuildLayerOwnersM h skSeed gd.pos.toNat 0 rNext _ _ _ (bgsLayerOwners 0) (bgsLayerOwners 0) [] []
    | succ rem' =>
      exact ih _ _ (by omega)

theorem compBlocks_bgsSignFtsM (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (bgsSignFtsM skSeed gd) = BGS_SIGN_BLOCKS := by
  unfold bgsSignFtsM
  rw [compBlocks_bind, show BGS_R = 8 + 1 from rfl, compBlocks_bgsSignLayersM]
  have hlen : (evalWithAnswerFn h (bgsSignLayersM skSeed gd (8 + 1) none [])).1.length = 2 ^ (BGS_U - 1 + 1) := by
    have := length_bgsSignLayersM_fst h skSeed gd (8 + 1) none [] (by decide)
    simpa [BGS_O, BGS_U] using this
  rw [compBlocks_bind, compBlocks_bgsMerkleReduceM h gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val _ [] hlen,
    compBlocks_pure]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bgsLayerOwners, BGS_O, BGS_O_MID,
    BGS_OWNER_BLOCKS, BGS_OWNER7_BLOCKS, BGS_U, BGS_SIGN_BLOCKS]
  norm_num

/-! ### Verify Block Counts (`bgsVerifyFtsM`, `verifyLeafM`, `verifyIdeal`) -/

theorem compBlocks_bgsVerifyOwnerClimbM (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) :
    ∀ rem h0 idx st, h0 + rem ≤ BGS_L →
      compBlocks h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx st) =
        ∑ k ∈ Finset.range rem,
          (bgsCap (BGS_L - 1 - (h0 + k)) + (cw ⟨BGS_L - 1 - (h0 + k), by unfold BGS_L at *; omega⟩).val + 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; simp [bgsVerifyOwnerClimbM]
  | succ rem ih =>
    intro h0 idx st hle
    unfold bgsVerifyOwnerClimbM
    dsimp only
    have hj : BGS_L - 1 - h0 < 6 := by unfold BGS_L at *; omega
    simp only [hj, ↓reduceDIte]
    rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, compBlocks_bgsGuardChainM,
      compBlocks_bind, compBlocks_hQuery, blocks_wireBgsNode, ih (h0 + 1) _ _ (by omega)]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : (∑ k ∈ Finset.range rem,
        (bgsCap (BGS_L - 1 - (h0 + 1 + k)) + (cw ⟨BGS_L - 1 - (h0 + 1 + k), by unfold BGS_L; omega⟩).val + 1)) =
        ∑ k ∈ Finset.range rem,
        (bgsCap (BGS_L - 1 - (h0 + (k + 1))) + (cw ⟨BGS_L - 1 - (h0 + (k + 1)), by unfold BGS_L; omega⟩).val + 1) := by
      apply Finset.sum_congr rfl; intro k _
      have heq : h0 + 1 + k = h0 + (k + 1) := by omega
      simp only [heq]
    rw [hshift]; omega

/-- `wireBgsLeaf` blocks on the verifier side. -/
def childLeafBlocks (_childRoot : Option (BitVec 256)) : Nat := 1

theorem compBlocks_bgsVerifyLayerM (h : Hash) (pos layer owner leaf : Nat)
    (k : Fin BGS_NP) (childRoot : Option (BitVec 256)) (sigLayer : List Node) :
    compBlocks h (bgsVerifyLayerM pos layer owner leaf (d180Unrank k) childRoot sigLayer) =
      48 + childLeafBlocks childRoot := by
  unfold bgsVerifyLayerM
  have hleaf : ∀ g : Node, compBlocks h (bgsVerifyLeafNodeM pos layer owner leaf g childRoot) =
      childLeafBlocks childRoot := by
    intro g
    simp only [childLeafBlocks, bgsVerifyLeafNodeM]
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsLeaf, compBlocks_pure]
  rw [compBlocks_bind, compBlocks_bgsGuardChainM, compBlocks_bind, hleaf, compBlocks_bind,
    compBlocks_bgsVerifyOwnerClimbM _ _ _ _ _ _ BGS_L 0 _ _ (by omega), compBlocks_pure]
  have hsum : (d180Unrank k ⟨0, by decide⟩).val + (d180Unrank k ⟨1, by decide⟩).val +
      (d180Unrank k ⟨2, by decide⟩).val + (d180Unrank k ⟨3, by decide⟩).val +
      (d180Unrank k ⟨4, by decide⟩).val + (d180Unrank k ⟨5, by decide⟩).val = 14 := by
    have h0 : (∑ j : Fin 6, (d180Unrank k j).val) = BGS_E := bgsUnrank_sum _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one] at h0
    have h0' : (d180Unrank k ⟨0, by decide⟩).val + ((d180Unrank k ⟨1, by decide⟩).val +
        ((d180Unrank k ⟨2, by decide⟩).val + ((d180Unrank k ⟨3, by decide⟩).val +
        ((d180Unrank k ⟨4, by decide⟩).val + (d180Unrank k ⟨5, by decide⟩).val)))) = 14 := h0
    omega
  simp only [BGS_L, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceSub, bgsCap]
  omega

theorem compBlocks_bgsVerifyLayersM_some (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ rem cr, rem ≤ BGS_R →
      compBlocks h (bgsVerifyLayersM gd nodes rem (some cr)) = 49 * rem := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [bgsVerifyLayersM]
  | succ rem ih =>
    intro cr hrem
    unfold bgsVerifyLayersM
    dsimp only
    have hcw : layerCw gd rem = d180Unrank (gd.ranks ⟨rem, by omega⟩) := by
      simp [layerCw, show rem < BGS_R by omega]
    rw [hcw, compBlocks_bind, compBlocks_bgsVerifyLayerM, ih _ (by omega)]
    simp only [childLeafBlocks]
    omega

theorem compBlocks_bgsVerifyLayersM (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    compBlocks h (bgsVerifyLayersM gd nodes BGS_R none) = 441 := by
  rw [show BGS_R = 8 + 1 from rfl]
  unfold bgsVerifyLayersM
  dsimp only
  have hcw : layerCw gd 8 = d180Unrank (gd.ranks ⟨8, by decide⟩) := by simp [layerCw, BGS_R]
  rw [hcw, compBlocks_bind, compBlocks_bgsVerifyLayerM, compBlocks_bgsVerifyLayersM_some _ _ _ 8 _ (by decide)]
  simp [childLeafBlocks]

theorem compBlocks_bgsVerifyMerkleM (h : Hash) (pos : Nat) :
    ∀ auth height idx cur, compBlocks h (bgsVerifyMerkleM pos height idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [bgsVerifyMerkleM]
  | cons sib rest ih =>
    intro height idx cur
    unfold bgsVerifyMerkleM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerkle, ih]
    simp; omega

theorem compBlocks_bgsVerifyFtsM (h : Hash) (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    compBlocks h (bgsVerifyFtsM gd nodes) = BGS_VERIFY_BLOCKS := by
  unfold bgsVerifyFtsM
  rw [compBlocks_bind, compBlocks_bgsVerifyLayersM, compBlocks_bind, compBlocks_bgsVerifyMerkleM, compBlocks_pure]
  simp [sliceNodes, BGS_U, BGS_VERIFY_BLOCKS]

theorem compBlocks_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, compBlocks h (chainM layer tree leaf chain start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireF, evalWithAnswerFn_hQuery, ih]
    omega

theorem compBlocks_authClimbM (h : Hash) (layer tree : Nat) :
    ∀ auth height idx cur, compBlocks h (authClimbM layer tree height idx auth cur) = auth.length := by
  intro auth
  induction auth with
  | nil => intro _ _ _; simp [authClimbM]
  | cons sib rest ih =>
    intro height idx cur
    unfold authClimbM
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireH, ih]
    simp; omega

theorem compBlocks_verifyLeafM (h : Hash) (layer tree leaf : Nat) (vf : Nat → Nat) (chains : List Node) :
    compBlocks h (verifyLeafM layer tree leaf vf chains) =
      (∑ i ∈ Finset.range chains.length, vf i) + htWotsLeafBlocks layer := by
  unfold verifyLeafM
  rw [compBlocks_bind]
  have hgo : ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      compBlocks h (verifyLeafM.goChains layer tree leaf vf (htW layer - 1) ci cs acc) =
        ∑ i ∈ Finset.range cs.length, vf (ci + i) := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [verifyLeafM.goChains]
    | cons c rest ih =>
      intro ci acc
      unfold verifyLeafM.goChains
      rw [compBlocks_bind, compBlocks_chainM, ih (ci + 1), List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ i ∈ Finset.range rest.length, vf (ci + 1 + i)) =
          ∑ i ∈ Finset.range rest.length, vf (ci + (i + 1)) := by
        apply Finset.sum_congr rfl; intro i _; congr 1; omega
      rw [hshift]; omega
  rw [hgo chains 0 []]
  simp only [Nat.zero_add]
  rw [compBlocks_hQuery, blocks_wireWotsLeaf]

private theorem sum_range_dite_fin {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]
  simp

theorem htVf_sum_range24 (v : WotsDigits) : ∑ i ∈ Finset.range 24, htVf v i = wotsSum v := by
  unfold htVf wotsSum
  exact sum_range_dite_fin (fun i : Fin 24 => (v i).val)

private theorem sum_range_eq_of_zero_above (f : Nat → Nat) {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ i, m ≤ i → i < n → f i = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range n, f i := by
  have hsplit : n = m + (n - m) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range (n - m), f (m + i) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    exact hz (m + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
  rw [h0, Nat.add_zero]

theorem htVf_sum {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    ∑ i ∈ Finset.range (htL l), htVf v i = htV l := by
  obtain ⟨_, hz, hs⟩ := hv
  rw [← hs, ← htVf_sum_range24]
  have hle : htL l ≤ 24 := by unfold htL; split <;> decide
  refine sum_range_eq_of_zero_above (htVf v) hle fun i hi1 hi2 => ?_
  simp only [htVf, hi2, ↓reduceDIte]
  exact hz ⟨i, hi2⟩ hi1

theorem htVf_le {l : Nat} {v : WotsDigits} (hv : wotsValid l v) (ci : Nat) (hci : ci < htL l) :
    htVf v ci ≤ htW l - 1 := by
  have h24 : ci < 24 := by unfold htL at hci; split at hci <;> omega
  have := hv.1 ⟨ci, h24⟩
  simp only [htVf, h24, ↓reduceDIte]
  omega

/-- Cumulative verify blocks of the top `rem` HT layers
    (`1 + htV l + htWotsLeafBlocks l + htHeight l - [l < 3]` per layer, top first: `418, 418, 539, 539`). -/
def htVerBound : Nat → Nat
  | 0 => 0
  | 1 => 418
  | 2 => 836
  | 3 => 1373
  | _ => 1910

theorem length_htOthersOf (p : ParsedSig) (l : Nat) : (htOthersOf p l).length = htL l - 1 := by
  simp [htOthersOf]

theorem length_htAuthOf (p : ParsedSig) (l : Nat) : (htAuthOf p l).length = htHeight l := by
  simp [htAuthOf]

theorem length_reconstructWotsChains (l : Nat) (v : WotsDigits) (s1 : Node) {o : List Node}
    (ho : o.length = htL l - 1) : (reconstructWotsChains l v s1 o).length = htL l := by
  have h1 := step1Idx_lt l v
  have h2 := htL_pos l
  unfold reconstructWotsChains insertAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem compBlocks_verifyHtLoop_le (h : Hash) (p : ParsedSig) :
    ∀ rem remPos cur, rem ≤ D_LAYERS →
      compBlocks h (verifyHtLoop p rem remPos cur) ≤ htVerBound rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [verifyHtLoop, htVerBound]
  | succ rem ih =>
    intro remPos cur hrem
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    simp only [verifyHtLoop]
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots, evalWithAnswerFn_hQuery]
    split
    · simp only [compBlocks_pure]; rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · rename_i vHt carry hw
      split
      · simp only [compBlocks_pure]; rcases hcases with rfl | rfl | rfl | rfl <;> decide
      · rename_i auth0 ha0
        have hlenA : (auth0 :: (htAuthOf p (D_LAYERS - (rem + 1))).tail).length =
            htHeight (D_LAYERS - (rem + 1)) := by
          simp only [List.length_cons, List.length_tail, length_htAuthOf]
          rcases hcases with rfl | rfl | rfl | rfl <;> decide
        rw [compBlocks_bind, compBlocks_verifyLeafM,
          length_reconstructWotsChains _ _ _ (length_htOthersOf p _),
          htVf_sum (decodeHWotsCarry_valid hw)]
        split
        · rename_i hm
          rw [compBlocks_bind, compBlocks_authClimbM, List.length_take, hlenA]
          have key : ∀ x, x ≤ htVerBound rem →
              1 + (htV (D_LAYERS - (rem + 1)) + htWotsLeafBlocks (D_LAYERS - (rem + 1)) +
                (min (htHeight (D_LAYERS - (rem + 1)) - 1) (htHeight (D_LAYERS - (rem + 1))) + x)) ≤
                htVerBound (rem + 1) := by
            intro x hx
            rcases hcases with rfl | rfl | rfl | rfl <;>
              simp_all [htMerged, D_LAYERS, htV, htWotsLeafBlocks, htHeight, htVerBound] <;> omega
          exact key _ (ih _ _ (by omega))
        · rename_i hm
          rw [compBlocks_bind, compBlocks_authClimbM, hlenA, compBlocks_pure]
          rcases hcases with rfl | rfl | rfl | rfl <;> simp_all [htMerged, D_LAYERS] <;> decide

theorem compBlocks_verifyIdeal_le (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, sig⟩
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none => dsimp only; simp
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgCarry (h (wireHMsg p.r msg)) with
    | none => simp [VERIFY_MAX_BLOCKS]
    | some pair =>
      rcases pair with ⟨gd, carryMsg⟩
      dsimp only
      cases ha38 : auth38Reconstruct (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩) carryMsg with
      | none => simp [VERIFY_MAX_BLOCKS]
      | some a38 =>
        dsimp only
        rw [compBlocks_bind, compBlocks_bgsVerifyFtsM, compBlocks_bind]
        have hht4 := compBlocks_verifyHtLoop_le h (withAuth38 p a38) D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsVerifyFtsM gd (bgsNodesOf (withAuth38 p a38)))) le_rfl
        have hend : ∀ res : Option (BitVec 256), compBlocks h (match res with
            | none => pure none
            | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none) = 0 := by
          intro res; cases res with | none => rfl | some tr => dsimp only; split_ifs <;> rfl
        rw [hend]
        simp only [D_LAYERS, BGS_VERIFY_BLOCKS, VERIFY_MAX_BLOCKS, htVerBound] at hht4 ⊢
        omega

/-! ### Exact Block Counts for `leafM`, `treehashM`, `keygenIdeal` -/

def validSaveV (layer : Nat) (saveV : Option (Nat → Nat)) : Prop :=
  match saveV with
  | none => True
  | some vf => ∀ i < htL layer, vf i ≤ htW layer - 1

/-- Exact compressions of one HT leaf: layers 0, 1: `10 + 20·64 + 6 = 1296`; layers 2, 3: `11 + 22·42 + 6 = 941`. -/
def htLeafBlocks : Nat → Nat
  | 0 => 1296
  | 1 => 1296
  | 2 => 941
  | _ => 941

theorem htVf_validSaveV {l : Nat} {v : WotsDigits} (hv : wotsValid l v) :
    validSaveV l (some (htVf v)) :=
  fun ci hci => htVf_le hv ci hci

theorem compBlocks_chainWithSave (h : Hash) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node)
    (hle : ∀ vf, saveV = some vf → vf ci ≤ maxStep) :
    compBlocks h (chainWithSave layer tree leaf ci maxStep saveV s) = maxStep := by
  unfold chainWithSave
  cases saveV with
  | none => rw [compBlocks_bind, compBlocks_chainM, compBlocks_pure]; omega
  | some vf =>
    have hv := hle vf rfl
    rw [compBlocks_bind, compBlocks_chainM, compBlocks_bind, compBlocks_chainM, compBlocks_pure]
    omega

theorem compBlocks_leafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    compBlocks h (leafM skSeed layer tree leaf saveV) = htLeafBlocks layer := by
  unfold leafM
  dsimp only
  set L := htL layer
  set maxStep := htW layer - 1
  have hleOf : ∀ ci, ci < L → ∀ vf, saveV = some vf → vf ci ≤ maxStep := by
    intro ci hci vf hvf; subst hvf; exact hsv ci hci
  have hgo : ∀ rem pair ends saved,
      pair + rem = (L + 1) / 2 →
      compBlocks h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved) =
        rem + (L - 2 * pair) * maxStep := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends saved hsum
      have hge : L ≤ 2 * pair := by omega
      simp [leafM.goPairs, Nat.sub_eq_zero_of_le hge]
    | succ rem ih =>
      intro pair ends saved hsum
      unfold leafM.goPairs
      have h0lt : 2 * pair < L := by omega
      rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt,
        compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair) h0lt)]
      dsimp only
      by_cases h1lt : 2 * pair + 1 < L
      · simp only [h1lt, ↓reduceIte]
        rw [compBlocks_bind, compBlocks_chainWithSave _ _ _ _ _ _ _ _ (hleOf (2 * pair + 1) h1lt)]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub : L - 2 * pair = (L - 2 * (pair + 1)) + 2 := by omega
        rw [hsub]; ring
      · simp only [h1lt, ↓reduceIte]
        rw [ih (pair + 1) _ _ (by omega)]
        have hsub1 : L - 2 * pair = 1 := by omega
        have hsub2 : L - 2 * (pair + 1) = 0 := by omega
        rw [hsub1, hsub2]; omega
  rw [compBlocks_bind, hgo ((L + 1) / 2) 0 [] [] (by omega),
    compBlocks_bind, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_pure]
  simp only [L, maxStep, Nat.mul_zero, Nat.sub_zero]
  match layer with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => simp only [htL, htW, htLeafBlocks, htWotsLeafBlocks]

/-- Present (non-zero) leaves of the height-`h` subtree `base` of layer `layer`. -/
def presentLeaves (layer h base : Nat) : Nat := min (2 ^ h) (htN layer - base * 2 ^ h)

/-- EXT-PAD secret pad leaves of the height-`h` subtree `base` of layer `layer`. -/
def padLeaves (layer h base : Nat) : Nat := 2 ^ h - presentLeaves layer h base

/-- Exact compressions of one EXT-PAD secret pad leaf: `1` PRF + `htWotsLeafBlocks layer`. -/
def htPadBlocks (layer : Nat) : Nat := 1 + htWotsLeafBlocks layer

theorem compBlocks_padLeafM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat) :
    compBlocks h (padLeafM skSeed layer tree leaf) = htPadBlocks layer := by
  unfold padLeafM htPadBlocks
  rw [compBlocks_bind, compBlocks_hQuery, blocks_wirePrfHt, compBlocks_hQuery, blocks_wireWotsLeaf]

/-- EXT-PAD keygen: `416 · 941` present leaves + `96 · 7` secret pad leaves + `511` internal nodes. -/
def KEYGEN_PAD_BLOCKS : Nat := 394507

theorem keygen_pad_blocks_le : KEYGEN_PAD_BLOCKS ≤ BUDGET_KEYGEN := by decide

theorem compBlocks_treehashM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    ∀ height base,
      compBlocks h (treehashM skSeed layer tree targetLeaf saveV height base) =
        presentLeaves layer height base * htLeafBlocks layer + padLeaves layer height base * htPadBlocks layer +
          (2 ^ height - 1) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    split
    · rename_i hb
      rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
      have hsv' : validSaveV layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          by_cases heq : tl = base
          · simp only [heq, ↓reduceIte]; exact hsv
          · simp only [heq, ↓reduceIte]; trivial
      rw [compBlocks_leafM h skSeed layer tree base _ hsv']
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN layer - base) = 1 by omega, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · rename_i hb
      rw [compBlocks_bind, compBlocks_padLeafM, compBlocks_pure, Nat.add_zero]
      simp only [padLeaves, presentLeaves, pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
      rw [show min 1 (htN layer - base) = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
  | succ height ih =>
    intro base
    unfold treehashM
    rw [compBlocks_bind, ih (2 * base), compBlocks_bind, ih (2 * base + 1),
      compBlocks_bind, compBlocks_hQuery, blocks_wireH]
    have htail : ∀ (root left right : BitVec 256) (authL svL authR svR : List Node),
        compBlocks h (match targetLeaf with
          | none => pure (root, [], [])
          | some tl =>
              if tl / 2 ^ height = 2 * base then pure (root, authL ++ [merkleNodeOf right], svL)
              else if tl / 2 ^ height = 2 * base + 1 then pure (root, authR ++ [merkleNodeOf left], svR)
              else pure (root, [], [])) = 0 := by
      intro _ _ _ _ _ _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [htail]
    have hP : presentLeaves layer (height + 1) base =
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
    have hPad : padLeaves layer (height + 1) base =
        padLeaves layer height (2 * base) + padLeaves layer height (2 * base + 1) := by
      have h1 : presentLeaves layer height (2 * base) ≤ 2 ^ height := by unfold presentLeaves; omega
      have h2 : presentLeaves layer height (2 * base + 1) ≤ 2 ^ height := by unfold presentLeaves; omega
      unfold padLeaves
      rw [hP, pow_succ]
      omega
    rw [hPad, hP, pow_succ]
    have hpos : 1 ≤ 2 ^ height := Nat.one_le_two_pow
    rw [Nat.add_mul, Nat.add_mul]
    omega

theorem compBlocks_keygenIdeal (h : Hash) (sk : SecretKey) :
    compBlocks h (keygenIdeal sk) = KEYGEN_PAD_BLOCKS := by
  unfold keygenIdeal
  rw [compBlocks_bind, compBlocks_treehashM h (skSeedOf sk) 3 0 none none trivial (htHeight 3) 0]
  generalize evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rcases res with ⟨root, a, s⟩
  simp only [compBlocks_pure, htHeight, htLeafBlocks, KEYGEN_PAD_BLOCKS, padLeaves, presentLeaves, htN,
    htPadBlocks, htWotsLeafBlocks]
  norm_num

theorem compBlocks_buildTreeCacheM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ height base,
      compBlocks h (buildTreeCacheM skSeed layer tree height base) =
        compBlocks h (treehashM skSeed layer tree none none height base) ∧
      (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree height base)).root =
        (evalWithAnswerFn h (treehashM skSeed layer tree none none height base)).1 := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold buildTreeCacheM treehashM
    by_cases hb : base < htN layer
    · rw [if_pos hb, if_pos hb]
      exact ⟨by simp only [compBlocks_bind, compBlocks_pure],
             by simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, MerkleTree.root]⟩
    · rw [if_neg hb, if_neg hb]
      exact ⟨by simp only [compBlocks_bind, compBlocks_pure],
             by simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, MerkleTree.root]⟩
  | succ height ih =>
    intro base
    unfold buildTreeCacheM treehashM
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    constructor
    · simp only [compBlocks_bind, compBlocks_hQuery, compBlocks_pure, ihL.1, ihR.1, ihL.2, ihR.2]
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [ihL.2, ihR.2]; rfl

theorem compBlocks_buildL3CacheM (h : Hash) (skSeed : BitVec 128) :
    compBlocks h (buildL3CacheM skSeed) = KEYGEN_PAD_BLOCKS := by
  unfold buildL3CacheM
  rw [(compBlocks_buildTreeCacheM h skSeed 3 0 (htHeight 3) 0).1,
    compBlocks_treehashM h skSeed 3 0 none none trivial (htHeight 3) 0]
  simp only [htHeight, htLeafBlocks, KEYGEN_PAD_BLOCKS, padLeaves, presentLeaves, htN,
    htPadBlocks, htWotsLeafBlocks]
  norm_num

theorem compBlocks_sibNodeM_l3 (h : Hash) (skSeed : BitVec 128) (l3Cache : MerkleTree) (tree leaf : Nat) :
    compBlocks h (sibNodeM skSeed l3Cache 3 tree leaf) = 0 := by
  simp [sibNodeM, htMerged]

/-! ### Functional Correctness (`signIdeal → verifyIdeal`) -/

theorem evalWithAnswerFn_searchLoop_some {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (ctr, v) →
      ctr0 ≤ ctr ∧ ctr < ctr0 + fuel ∧ decode (h (inputs ctr)) = some v := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 ctr v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 ctr v heq
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, hd⟩
    | none =>
      rw [hd] at heq
      obtain ⟨h1, h2, h3⟩ := ih (ctr0 + 1) ctr v heq
      exact ⟨by omega, by omega, h3⟩

/-- The search loop returns the first counter whose answer decodes. -/
theorem evalWithAnswerFn_searchLoop_first {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0 ctr v,
      evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (ctr, v) →
      ∀ c, ctr0 ≤ c → c < ctr → decode (h (inputs c)) = none := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 ctr v heq; simp [searchLoop] at heq
  | succ fuel ih =>
    intro ctr0 ctr v heq c hlo hhi
    unfold searchLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decode (h (inputs ctr0)) with
    | some v0 =>
      rw [hd] at heq
      simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      omega
    | none =>
      rw [hd] at heq
      by_cases hc : c = ctr0
      · rw [hc]; exact hd
      · exact ih (ctr0 + 1) ctr v heq c (by omega) hhi

theorem sliceNodes_eq (nodes : Fin TOTAL_NODES → Node) (start len : Nat) (xs : List Node)
    (hlen : xs.length = len) (hbound : start + len ≤ TOTAL_NODES)
    (hget : ∀ i (hi : i < len), nodes ⟨start + i, by omega⟩ = xs.getD i 0) :
    sliceNodes nodes start len = xs := by
  apply List.ext_getElem
  · simp [sliceNodes, hlen]
  · intro i hi1 hi2
    have hilt : i < len := by simp [sliceNodes] at hi1; exact hi1
    simp only [sliceNodes, List.getElem_map, List.getElem_range]
    have hlt : start + i < TOTAL_NODES := by omega
    rw [dif_pos hlt, hget i hilt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rfl

private theorem getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-! #### BGS-CC Functional Correctness -/

theorem evalWithAnswerFn_bgsGuardWithSave (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hle : ∀ v, saveE = some v → v ≤ cap) :
    let res := evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)
    res.1 = evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) ∧
    (∀ v, saveE = some v → ∃ mid, res.2 = some mid ∧
      evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid) = res.1) := by
  cases saveE with
  | none => simp [bgsGuardWithSave]
  | some v =>
    have hv := hle v rfl
    have hsplit : evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 (cap - v) nd))) =
        evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd) := by
      have h1 := congrArg (evalWithAnswerFn h) (bgsGuardChainM_add pos layer owner depth nodeIdx (cap - v) v 0 nd)
      rw [evalWithAnswerFn_bind] at h1
      simpa [Nat.zero_add, Nat.sub_add_cancel hv] using h1
    refine ⟨by simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]; exact hsplit,
      fun v' hv' => by
        injection hv' with hveq; subst hveq
        refine ⟨evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx 0 (cap - v) nd), ?_, ?_⟩
        · simp [bgsGuardWithSave]
        · simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]⟩

private theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hgt : 1 < 2 ^ (i + 1) := by have := @Nat.one_le_two_pow i; rw [pow_succ]; omega
      simp [Nat.div_eq_of_lt hgt]
    rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

private theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem evalWithAnswerFn_bgsVerifyOwnerClimbM_add (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) :
    ∀ r1 r2 h0 idx st,
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (r1 + r2) h0 idx st) =
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer r2 (h0 + r1) (idx / 2 ^ r1)
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer r1 h0 idx st))) := by
  intro r1
  induction r1 with
  | zero => intro r2 h0 idx st; simp [bgsVerifyOwnerClimbM]
  | succ r1 ih =>
    intro r2 h0 idx st
    rw [show r1 + 1 + r2 = (r1 + r2) + 1 by omega]
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [ih r2 (h0 + 1) (idx / 2), show h0 + 1 + r1 = h0 + (r1 + 1) by omega,
      Nat.div_div_eq_div_mul, show 2 * 2 ^ r1 = 2 ^ (r1 + 1) by rw [pow_succ]; ring]

/-- After at least one level the climb state is `(chainNodeOf ans, ans)`. -/
theorem evalWithAnswerFn_bgsVerifyOwnerClimbM_fst (h : Hash) (pos layer owner : Nat)
    (cw : BgsDigits) (sigLayer : List Node) (rem h0 idx : Nat) (st : Node × BitVec 256) :
    (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (rem + 1) h0 idx st)).1 =
      chainNodeOf (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner cw sigLayer (rem + 1) h0 idx st)).2 := by
  rw [evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner cw sigLayer rem 1]
  simp [bgsVerifyOwnerClimbM]

theorem evalWithAnswerFn_bgsLeafOneM_spec (h : Hash) (pos layer owner leaf : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) (sd : Node) :
    let res := evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd)
    res.1 = (evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext none none sd)).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl = leaf →
      ∃ mid, res.2 = some mid ∧
        evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf
          (bgsCap BGS_L - (d ⟨5, by decide⟩).val) (d ⟨5, by decide⟩).val mid) =
          evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L leaf 0 (bgsCap BGS_L) sd)) := by
  have hsvLe : ∀ v, (match targetLeaf, cw with
      | some tl, some d => if tl = leaf then some (d ⟨5, by decide⟩).val else none
      | _, _ => none) = some v → v ≤ bgsCap BGS_L := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, rfl⟩; exact hcw ⟨5, by decide⟩
  have hg := evalWithAnswerFn_bgsGuardWithSave h pos layer owner BGS_L leaf (bgsCap BGS_L) _ sd hsvLe
  have hgNone := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner BGS_L leaf (bgsCap BGS_L)
    none sd (by intro _ h'; cases h')).1
  unfold bgsLeafOneM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  refine ⟨by rw [hg.1, hgNone], fun tl d htl hcwEq hlf => ?_⟩
  subst htl hcwEq hlf
  obtain ⟨mid, hmid1, hmid2⟩ := hg.2 (d ⟨5, by decide⟩).val (by simp)
  exact ⟨mid, hmid1, hmid2.trans hg.1⟩

/-- `bgsMergeEdgeM` root is independent of `(targetLeaf, cw)` and matches 1 step of `bgsVerifyOwnerClimbM`. -/
private theorem evalWithAnswerFn_bgsMergeEdgeM_spec (h : Hash) (pos layer owner height base : Nat)
    (hh : height < BGS_L) (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node) :
    let res := evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)
    res.1 = (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base none none left right [] [])).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl / 2 ^ (height + 1) = base →
      res.2.length = (if tl / 2 ^ height = 2 * base then svL.length else svR.length) + 1 ∧
      (∀ i < (if tl / 2 ^ height = 2 * base then svL.length else svR.length),
        res.2.getD (i + 1) 0 = (if tl / 2 ^ height = 2 * base then svL else svR).getD i 0) ∧
      ∀ (sigLayer : List Node) (x : BitVec 256), sigLayer.getD (BGS_L - 1 - height) 0 = res.2.getD 0 0 →
        (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer 1 height (tl / 2 ^ height)
          ((if tl / 2 ^ height = 2 * base then left else right), x))).2 = res.1) := by
  have hj6 : BGS_L - 1 - height < 6 := by unfold BGS_L at hh ⊢; omega
  have hsaveL_le : ∀ v, (match targetLeaf, cw with
      | some tl, some d =>
          if hj : BGS_L - 1 - height < 6 then
            if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none
          else none
      | _, _ => none) = some v → v ≤ bgsCap (BGS_L - 1 - height) := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩; exact hcw ⟨BGS_L - 1 - height, hj⟩
  have hsaveR_le : ∀ v, (match targetLeaf, cw with
      | some tl, some d =>
          if hj : BGS_L - 1 - height < 6 then
            if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none
          else none
      | _, _ => none) = some v → v ≤ bgsCap (BGS_L - 1 - height) := by
    intro v hv
    cases targetLeaf <;> cases cw <;> simp at hv
    rcases hv with ⟨_, hj, rfl⟩; exact hcw ⟨BGS_L - 1 - height, hj⟩
  have hgL := evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base)
    (bgsCap (BGS_L - 1 - height)) _ left hsaveL_le
  have hgR := evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base + 1)
    (bgsCap (BGS_L - 1 - height)) _ right hsaveR_le
  have hgL0 := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base)
    (bgsCap (BGS_L - 1 - height)) none left (by intro _ h'; cases h')).1
  have hgR0 := (evalWithAnswerFn_bgsGuardWithSave h pos layer owner (BGS_L - 1 - height) (2 * base + 1)
    (bgsCap (BGS_L - 1 - height)) none right (by intro _ h'; cases h')).1
  have hrootEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)).1 =
      h (wireBgsNode pos 0 layer owner (BGS_L - 1 - height) base
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base) 0 (bgsCap (BGS_L - 1 - height)) left))
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - height)) right))) := by
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hf : ∀ (root : BitVec 256) (s1 s2 : List Node), (evalWithAnswerFn h (match targetLeaf with
        | none => pure (root, [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then pure (root, s1)
            else if tl / 2 ^ height = 2 * base + 1 then pure (root, s2)
            else pure (root, []))).1 = root := by
      intro root _ _; cases targetLeaf with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    rw [hf, hgL.1, hgR.1]
  have hrootNone : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base none none left right [] [])).1 =
      h (wireBgsNode pos 0 layer owner (BGS_L - 1 - height) base
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base) 0 (bgsCap (BGS_L - 1 - height)) left))
        (evalWithAnswerFn h (bgsGuardChainM pos layer owner (BGS_L - 1 - height) (2 * base + 1) 0 (bgsCap (BGS_L - 1 - height)) right))) := by
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rw [hgL0, hgR0]
  refine ⟨hrootEq.trans hrootNone.symm, fun tl d htl hcwEq hdiv => ?_⟩
  subst htl hcwEq
  have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
    have : tl / 2 ^ (height + 1) = (tl / 2 ^ height) / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  rcases hcases with heven | hodd
  · obtain ⟨midR, hmidR1, hmidR2⟩ := hgR.2 (d ⟨BGS_L - 1 - height, hj6⟩).val (by simp [hj6, heven])
    have hsvEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base (some tl) (some d) left right svL svR)).2 =
        midR :: svL := by
      unfold bgsMergeEdgeM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      rw [if_pos heven]
      simp only [evalWithAnswerFn_pure]
      rw [hmidR1]
    refine ⟨by simp [heven, hsvEq], fun i hi => by simp [heven, hsvEq], fun sigLayer x hsig => ?_⟩
    rw [hrootEq]
    unfold bgsVerifyOwnerClimbM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, bgsVerifyOwnerClimbM, evalWithAnswerFn_pure]
    rw [hsig, hsvEq, List.getD_cons_zero, heven, two_mul_xor_one,
      show (2 * base) / 2 = base by omega, show (2 * base) % 2 = 0 by omega,
      dif_pos hj6, if_pos rfl, if_pos rfl, if_pos rfl]
    rw [hmidR2, hgR.1]
  · have hne : tl / 2 ^ height ≠ 2 * base := by omega
    obtain ⟨midL, hmidL1, hmidL2⟩ := hgL.2 (d ⟨BGS_L - 1 - height, hj6⟩).val (by simp [hj6, hodd])
    have hsvEq : (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner height base (some tl) (some d) left right svL svR)).2 =
        midL :: svR := by
      unfold bgsMergeEdgeM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      rw [if_neg hne, if_pos hodd]
      simp only [evalWithAnswerFn_pure]
      rw [hmidL1]
    refine ⟨by simp [hne, hsvEq], fun i hi => by simp [hne, hsvEq], fun sigLayer x hsig => ?_⟩
    rw [hrootEq]
    unfold bgsVerifyOwnerClimbM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, bgsVerifyOwnerClimbM, evalWithAnswerFn_pure]
    rw [hsig, hsvEq, List.getD_cons_zero, hodd, two_mul_add_one_xor_one,
      show (2 * base + 1) / 2 = base by omega, dif_pos hj6,
      if_neg (show (2 * base + 1) % 2 ≠ 0 by omega),
      if_neg (show (2 * base + 1) % 2 ≠ 0 by omega),
      if_neg (show 2 * base + 1 ≠ 2 * base by omega)]
    rw [hmidL2, hgL.1]

/-- Leaf seed of leaf `tl` (2-in-1 `wireBgsPrf`). -/
def bgsLeafSeed (h : Hash) (skSeed : BitVec 128) (pos layer owner tl : Nat) : Node :=
  let prf := h (wireBgsPrf pos 0 layer owner (tl / 2) skSeed)
  if tl % 2 = 0 then seedNode (prf.extractLsb' 0 128) else seedNode (prf.extractLsb' 128 128)

theorem evalWithAnswerFn_bgsOwnerSubtreeM_spec (h : Hash) (skSeed : BitVec 128)
    (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    ∀ k base, k < BGS_L →
      let res := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)
      res.1 = (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext none none k base)).1 ∧
      (∀ tl d, targetLeaf = some tl → cw = some d → tl / 2 ^ (k + 1) = base →
        res.2.length = k + 2 ∧
        ∀ sigLayer : List Node,
          (∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = res.2.getD i 0) →
          let leafNd := (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
            (bgsLeafSeed h skSeed pos layer owner tl))).1
          (evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl (leafNd, 0))).2 = res.1) := by
  intro k
  induction k with
  | zero =>
    intro base _
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    set prf := h (wireBgsPrf pos 0 layer owner base skSeed)
    set s0 := seedNode (prf.extractLsb' 0 128)
    set s1 := seedNode (prf.extractLsb' 128 128)
    have hlSpec := evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base) rNext targetLeaf cw hcw s0
    have hrSpec := evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base + 1) rNext targetLeaf cw hcw s1
    set lRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base) rNext targetLeaf cw s0)
    set rRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base + 1) rNext targetLeaf cw s1)
    set svL := match lRes.2 with | some m => [m] | none => []
    set svR := match rRes.2 with | some m => [m] | none => []
    have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) targetLeaf cw hcw
      lRes.1 rRes.1 svL svR
    refine ⟨?_, fun tl d htl hcwEq hdiv => ?_⟩
    · rw [hm.1]
      dsimp only [lRes, rRes]
      rw [hlSpec.1, hrSpec.1]
      exact (evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) none none trivial _ _ _ _).1.symm
    · obtain ⟨hlen, htail, hver⟩ := hm.2 tl d htl hcwEq hdiv
      have hcases : tl = 2 * base ∨ tl = 2 * base + 1 := by simp at hdiv; omega
      have hsvLen : (if tl / 2 ^ 0 = 2 * base then svL.length else svR.length) = 1 := by
        rcases hcases with rfl | rfl
        · obtain ⟨mid, hmid, _⟩ := hlSpec.2 (2 * base) d htl hcwEq rfl
          simp [svL, hmid]
        · obtain ⟨mid, hmid, _⟩ := hrSpec.2 (2 * base + 1) d htl hcwEq rfl
          simp [svR, hmid]
      refine ⟨by rw [hlen, hsvLen], fun sigLayer hsig => ?_⟩
      have hsig0 : sigLayer.getD (BGS_L - 1 - 0) 0 =
          (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner 0 base targetLeaf cw lRes.1 rRes.1 svL svR)).2.getD 0 0 := by
        simpa using hsig 0 (by decide)
      have hver1 := hver sigLayer 0 hsig0
      rcases hcases with rfl | rfl
      · simp only [pow_zero, Nat.div_one, ↓reduceIte] at hver1
        have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base) = s0 := by
          unfold bgsLeafSeed; dsimp only
          rw [show 2 * base / 2 = base by omega, if_pos (show 2 * base % 2 = 0 by omega)]
        try dsimp only
        rw [hseed, ← hlSpec.1]; exact hver1
      · simp only [pow_zero, Nat.div_one, show 2 * base + 1 ≠ 2 * base by omega, ↓reduceIte] at hver1
        have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base + 1) = s1 := by
          unfold bgsLeafSeed; dsimp only
          rw [show (2 * base + 1) / 2 = base by omega, if_neg (show ¬ (2 * base + 1) % 2 = 0 by omega)]
        try dsimp only
        rw [hseed, ← hrSpec.1]; exact hver1
  | succ k ih =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    have hL := ih (2 * base) (by omega)
    have hR := ih (2 * base + 1) (by omega)
    set lRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base))
    set rRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k (2 * base + 1))
    have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk targetLeaf cw hcw
      (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2
    refine ⟨?_, fun tl d htl hcwEq hdiv => ?_⟩
    · rw [hm.1]
      dsimp only [lRes, rRes]
      rw [hL.1, hR.1]
      exact (evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk none none trivial _ _ _ _).1.symm
    · obtain ⟨hlenM, htailM, hverM⟩ := hm.2 tl d htl hcwEq hdiv
      have hcases : tl / 2 ^ (k + 1) = 2 * base ∨ tl / 2 ^ (k + 1) = 2 * base + 1 := by
        have h1 : tl / 2 ^ (k + 1 + 1) = (tl / 2 ^ (k + 1)) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hdiv] at h1; omega
      rcases hcases with heven | hodd
      · obtain ⟨hlenL, hverL⟩ := hL.2 tl d htl hcwEq heven
        refine ⟨by rw [hlenM, if_pos heven, hlenL], fun sigLayer hsig => ?_⟩
        have hsigL : ∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = lRes.2.getD i 0 := by
          intro i hi
          have h1 := hsig (i + 1) (by omega)
          have h2 := htailM i (by rw [if_pos heven, hlenL]; exact hi)
          rw [if_pos heven] at h2
          rw [show BGS_L - 1 - k + i = BGS_L - 1 - (k + 1) + (i + 1) by omega, h1, h2]
        have hstate : evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl
            ((evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
              (bgsLeafSeed h skSeed pos layer owner tl))).1, 0)) = (chainNodeOf lRes.1, lRes.1) := by
          apply Prod.ext
          · rw [evalWithAnswerFn_bgsVerifyOwnerClimbM_fst]; congr 1; exact hverL sigLayer hsigL
          · exact hverL sigLayer hsigL
        rw [show k + 1 + 1 = (k + 1) + 1 by omega,
          evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner d sigLayer (k + 1) 1 0 tl _, hstate]
        simp only [Nat.zero_add]
        have hsig0 : sigLayer.getD (BGS_L - 1 - (k + 1)) 0 =
            (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw
              (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2)).2.getD 0 0 := by
          simpa using hsig 0 (by omega)
        simpa [heven] using hverM sigLayer lRes.1 hsig0
      · have hne : tl / 2 ^ (k + 1) ≠ 2 * base := by omega
        obtain ⟨hlenR, hverR⟩ := hR.2 tl d htl hcwEq hodd
        refine ⟨by rw [hlenM, if_neg hne, hlenR], fun sigLayer hsig => ?_⟩
        have hsigR : ∀ i < k + 2, sigLayer.getD (BGS_L - 1 - k + i) 0 = rRes.2.getD i 0 := by
          intro i hi
          have h1 := hsig (i + 1) (by omega)
          have h2 := htailM i (by rw [if_neg hne, hlenR]; exact hi)
          rw [if_neg hne] at h2
          rw [show BGS_L - 1 - k + i = BGS_L - 1 - (k + 1) + (i + 1) by omega, h1, h2]
        have hstate : evalWithAnswerFn h (bgsVerifyOwnerClimbM pos layer owner d sigLayer (k + 1) 0 tl
            ((evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
              (bgsLeafSeed h skSeed pos layer owner tl))).1, 0)) = (chainNodeOf rRes.1, rRes.1) := by
          apply Prod.ext
          · rw [evalWithAnswerFn_bgsVerifyOwnerClimbM_fst]; congr 1; exact hverR sigLayer hsigR
          · exact hverR sigLayer hsigR
        rw [show k + 1 + 1 = (k + 1) + 1 by omega,
          evalWithAnswerFn_bgsVerifyOwnerClimbM_add h pos layer owner d sigLayer (k + 1) 1 0 tl _, hstate]
        simp only [Nat.zero_add]
        have hsig0 : sigLayer.getD (BGS_L - 1 - (k + 1)) 0 =
            (evalWithAnswerFn h (bgsMergeEdgeM pos layer owner (k + 1) base targetLeaf cw
              (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2)).2.getD 0 0 := by
          simpa using hsig 0 (by omega)
        simpa [hne] using hverM sigLayer rRes.1 hsig0

/-- Full BGS owner tree correctness: root is independent of `(targetLeaf, cw)`, saved list has
    length `6`, and `bgsVerifyLayerM` recovers the exact owner root. -/
theorem evalWithAnswerFn_bgsOwnerTreeM_spec (h : Hash) (skSeed : BitVec 128)
    (pos layer owner : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    let res := evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)
    res.1 = (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext none none)).1 ∧
    (∀ tl d, targetLeaf = some tl → cw = some d → tl < BGS_T →
      res.2.length = 6 ∧
      evalWithAnswerFn h (bgsVerifyLayerM pos layer owner tl d
        (rNext.map fun rs => rs.getD (tl + 32 * (owner % 4)) 0) res.2) = res.1) := by
  have hsub := evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext targetLeaf cw hcw 4 0 (by decide)
  refine ⟨hsub.1, fun tl d htl hcwEq htlLt => ?_⟩
  have hdiv : tl / 2 ^ 5 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using htlLt)
  obtain ⟨hlen, hver⟩ := hsub.2 tl d htl hcwEq hdiv
  refine ⟨hlen, ?_⟩
  have hleafMid : evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl
      (bgsCap BGS_L - (d ⟨5, by decide⟩).val) (d ⟨5, by decide⟩).val
      ((evalWithAnswerFn h (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw)).2.getD BGS_L 0)) =
      evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl 0 (bgsCap BGS_L)
        (bgsLeafSeed h skSeed pos layer owner tl)) := by
    have aux : ∀ k base, k < BGS_L → tl / 2 ^ (k + 1) = base →
        (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k base)).2.getD (k + 1) 0 =
        (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext (some tl) (some d)
          (bgsLeafSeed h skSeed pos layer owner tl))).2.getD 0 := by
      intro k
      induction k with
      | zero =>
        intro base _ hbd
        unfold bgsOwnerSubtreeM
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        set prf := h (wireBgsPrf pos 0 layer owner base skSeed)
        set s0 := seedNode (prf.extractLsb' 0 128)
        set s1 := seedNode (prf.extractLsb' 128 128)
        set lRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base) rNext (some tl) (some d) s0)
        set rRes := evalWithAnswerFn h (bgsLeafOneM pos layer owner (2 * base + 1) rNext (some tl) (some d) s1)
        set svL := match lRes.2 with | some m => [m] | none => []
        set svR := match rRes.2 with | some m => [m] | none => []
        have hcases : tl = 2 * base ∨ tl = 2 * base + 1 := by simp at hbd; omega
        have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner 0 base (by decide) (some tl) (some d)
          (by simpa [hcwEq] using hcw) lRes.1 rRes.1 svL svR
        obtain ⟨_, htail, _⟩ := hm.2 tl d rfl rfl hbd
        rcases hcases with rfl | rfl
        · have hl := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base) rNext (some (2 * base)) (some d)
            (by simpa [hcwEq] using hcw) s0).2 (2 * base) d rfl rfl rfl
          obtain ⟨mid, hmid, _⟩ := hl
          have ht0 := htail 0 (by simp [svL, lRes, hmid])
          rw [ht0]
          have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base) = s0 := by
            unfold bgsLeafSeed; dsimp only
            rw [show 2 * base / 2 = base by omega, if_pos (show 2 * base % 2 = 0 by omega)]
          rw [hseed]
          simp [svL, lRes, hmid]
        · have hr := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner (2 * base + 1) rNext (some (2 * base + 1)) (some d)
            (by simpa [hcwEq] using hcw) s1).2 (2 * base + 1) d rfl rfl rfl
          obtain ⟨mid, hmid, _⟩ := hr
          have ht0 := htail 0 (by simp [svR, rRes, hmid])
          rw [ht0]
          have hseed : bgsLeafSeed h skSeed pos layer owner (2 * base + 1) = s1 := by
            unfold bgsLeafSeed; dsimp only
            rw [show (2 * base + 1) / 2 = base by omega, if_neg (show ¬ (2 * base + 1) % 2 = 0 by omega)]
          rw [hseed]
          simp [svR, rRes, hmid]
      | succ k ihk =>
        intro base hk hbd
        unfold bgsOwnerSubtreeM
        simp only [evalWithAnswerFn_bind]
        set lRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k (2 * base))
        set rRes := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext (some tl) (some d) k (2 * base + 1))
        have hcases : tl / 2 ^ (k + 1) = 2 * base ∨ tl / 2 ^ (k + 1) = 2 * base + 1 := by
          have h1 : tl / 2 ^ (k + 1 + 1) = (tl / 2 ^ (k + 1)) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
          rw [hbd] at h1; omega
        have hm := evalWithAnswerFn_bgsMergeEdgeM_spec h pos layer owner (k + 1) base hk (some tl) (some d)
          (by simpa [hcwEq] using hcw) (chainNodeOf lRes.1) (chainNodeOf rRes.1) lRes.2 rRes.2
        obtain ⟨_, htail, _⟩ := hm.2 tl d rfl rfl hbd
        rcases hcases with heven | hodd
        · have hlenL := ((evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext (some tl) (some d)
            (by simpa [hcwEq] using hcw) k (2 * base) (by omega)).2 tl d rfl rfl heven).1
          have ht := htail (k + 1) (by rw [if_pos heven]; exact lt_of_lt_of_eq (by omega) hlenL.symm)
          rw [if_pos heven] at ht
          exact ht.trans (ihk (2 * base) (by omega) heven)
        · have hne : tl / 2 ^ (k + 1) ≠ 2 * base := by omega
          have hlenR := ((evalWithAnswerFn_bgsOwnerSubtreeM_spec h skSeed pos layer owner rNext (some tl) (some d)
            (by simpa [hcwEq] using hcw) k (2 * base + 1) (by omega)).2 tl d rfl rfl hodd).1
          have ht := htail (k + 1) (by rw [if_neg hne]; exact lt_of_lt_of_eq (by omega) hlenR.symm)
          rw [if_neg hne] at ht
          exact ht.trans (ihk (2 * base + 1) (by omega) hodd)
    subst htl hcwEq
    rw [bgsOwnerTreeM, BGS_L, aux 4 0 (by decide) hdiv]
    obtain ⟨mid, hmid1, hmid2⟩ := (evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner tl rNext (some tl) (some d)
      hcw _).2 tl d rfl rfl rfl
    rw [hmid1]; exact hmid2
  unfold bgsVerifyLayerM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [hleafMid]
  have hleafEq : evalWithAnswerFn h (bgsVerifyLeafNodeM pos layer owner tl
      (evalWithAnswerFn h (bgsGuardChainM pos layer owner BGS_L tl 0 (bgsCap BGS_L)
        (bgsLeafSeed h skSeed pos layer owner tl))) (rNext.map fun rs => rs.getD (tl + 32 * (owner % 4)) 0)) =
      (evalWithAnswerFn h (bgsLeafOneM pos layer owner tl rNext none none
        (bgsLeafSeed h skSeed pos layer owner tl))).1 := by
    cases rNext <;>
      simp [bgsVerifyLeafNodeM, bgsLeafOneM, bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure]
  rw [hleafEq]
  exact hver _ (fun i _ => by simp only [BGS_L, Nat.reduceSub, Nat.zero_add]; rfl)

/-! #### FRAC range invariants of the saved BGS signature nodes -/

/-- Saved BGS nodes: all but the last are chain-range (edge-guard mids), all are step-1-range (the last is
    the leaf-guard mid: a seed, a step-1 node or a chain node). -/
def SavedOK (xs : List Node) : Prop :=
  (∀ j, j + 1 < xs.length → InChain (xs.getD j 0)) ∧ ∀ j < xs.length, InStep1 (xs.getD j 0)

theorem savedOK_nil : SavedOK [] := ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩

theorem savedOK_single {m : Node} (hm : InStep1 m) : SavedOK [m] :=
  ⟨fun j hj => by simp at hj, fun j hj => by
    have : j = 0 := by simpa using hj
    subst this; simpa using hm⟩

theorem savedOK_cons {m : Node} {xs : List Node} (hm : InChain m) (hx : SavedOK xs) : SavedOK (m :: xs) :=
  ⟨fun j hj => by
    cases j with
    | zero => simpa using hm
    | succ j => simpa using hx.1 j (by simp at hj; omega),
   fun j hj => by
    cases j with
    | zero => simpa using inStep1_of_inChain hm
    | succ j => simpa using hx.2 j (by simp at hj; omega)⟩

theorem inStep1_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, InStep1 nd →
      InStep1 (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd hnd; simpa [bgsGuardChainM] using hnd
  | succ steps ih =>
    intro start nd _
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    unfold guardRed; split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

theorem inChain_bgsGuardChainM (h : Hash) (pos layer owner depth nodeIdx : Nat) (hd : depth ≠ BGS_L) :
    ∀ steps start nd, InChain nd →
      InChain (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd hnd; simpa [bgsGuardChainM] using hnd
  | succ steps ih =>
    intro start nd _
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    simp only [guardRed, hd, false_and, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- Guard steps with index `≥ 1` are chain-type on every depth. -/
theorem inChain_bgsGuardChainM_pos (h : Hash) (pos layer owner depth nodeIdx : Nat) :
    ∀ steps start nd, 1 ≤ start → InChain nd →
      InChain (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd _ hnd; simpa [bgsGuardChainM] using hnd
  | succ steps ih =>
    intro start nd hs _
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih (start + 1) _ (by omega)
    simp only [guardRed, show start ≠ 0 by omega, and_false, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- A guard chain of `≥ 1` steps whose step indices are all `≥ 1` ends chain-range, whatever its input. -/
theorem inChain_bgsGuardChainM_succ_pos (h : Hash) (pos layer owner depth nodeIdx : Nat)
    (steps start : Nat) (nd : Node) (hs : 1 ≤ start) :
    InChain (evalWithAnswerFn h (bgsGuardChainM pos layer owner depth nodeIdx start (steps + 1) nd)) := by
  simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  apply inChain_bgsGuardChainM_pos h pos layer owner depth nodeIdx steps (start + 1) _ (by omega)
  simp only [guardRed, show start ≠ 0 by omega, and_false, ↓reduceIte]
  exact inChain_chainNodeOf _

theorem inStep1_bgsGuardWithSave_snd (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hnd : InStep1 nd) :
    ∀ m, (evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)).2 = some m →
      InStep1 m := by
  intro m hm
  cases saveE with
  | none => simp [bgsGuardWithSave] at hm
  | some v =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at hm
    rw [← hm]
    exact inStep1_bgsGuardChainM h pos layer owner depth nodeIdx _ _ _ hnd

theorem inChain_bgsGuardWithSave_snd (h : Hash) (pos layer owner depth nodeIdx cap : Nat)
    (saveE : Option Nat) (nd : Node) (hd : depth ≠ BGS_L) (hnd : InChain nd) :
    ∀ m, (evalWithAnswerFn h (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)).2 = some m →
      InChain m := by
  intro m hm
  cases saveE with
  | none => simp [bgsGuardWithSave] at hm
  | some v =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at hm
    rw [← hm]
    exact inChain_bgsGuardChainM h pos layer owner depth nodeIdx hd _ _ _ hnd

/-- Every BGS leaf node is chain-range (the bottom-layer guard top's last step is `chainNodeOf`). -/
theorem inChain_bgsLeafOneM_fst (h : Hash) (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) (sd : Node) :
    InChain (evalWithAnswerFn h (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd)).1 := by
  rw [(evalWithAnswerFn_bgsLeafOneM_spec h pos layer owner leaf rNext targetLeaf cw hcw sd).1]
  unfold bgsLeafOneM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  exact inChain_chainNodeOf _

theorem savedOK_bgsMergeEdgeM (h : Hash) (pos layer owner height base : Nat) (hh : height < BGS_L)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (left right : Node) (svL svR : List Node)
    (hlc : InChain left) (hrc : InChain right) (hL : SavedOK svL) (hR : SavedOK svR) :
    SavedOK (evalWithAnswerFn h
      (bgsMergeEdgeM pos layer owner height base targetLeaf cw left right svL svR)).2 := by
  have hj : BGS_L - 1 - height ≠ BGS_L := by unfold BGS_L at *; omega
  unfold bgsMergeEdgeM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  cases targetLeaf with
  | none => exact savedOK_nil
  | some tl =>
    dsimp only
    by_cases h1 : tl / 2 ^ height = 2 * base
    · simp only [if_pos h1, evalWithAnswerFn_pure]
      split
      · next m hm =>
        exact savedOK_cons (inChain_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hj hrc m hm) hL
      · exact hL
    · by_cases h2 : tl / 2 ^ height = 2 * base + 1
      · simp only [if_neg h1, if_pos h2, evalWithAnswerFn_pure]
        split
        · next m hm =>
          exact savedOK_cons (inChain_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hj hlc m hm) hR
        · exact hR
      · simp only [if_neg h1, if_neg h2, evalWithAnswerFn_pure]
        exact savedOK_nil

theorem savedOK_bgsOwnerSubtreeM (h : Hash) (skSeed : BitVec 128) (pos layer owner : Nat)
    (rNext : Option (List (BitVec 256))) (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (hcw : validBgsCw cw) :
    ∀ k base, k < BGS_L →
      SavedOK (evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos layer owner rNext targetLeaf cw k base)).2 := by
  intro k
  induction k with
  | zero =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hleafSv : ∀ (lf : Nat) (sd : Node), InStep1 sd →
        SavedOK (match (evalWithAnswerFn h (bgsLeafOneM pos layer owner lf rNext targetLeaf cw sd)).2 with
          | some m => [m] | none => []) := by
      intro lf sd hsd
      split
      · next m hm =>
        apply savedOK_single
        unfold bgsLeafOneM at hm
        cases rNext with
        | none =>
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hm
          exact inStep1_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hsd m hm
        | some rs =>
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hm
          exact inStep1_bgsGuardWithSave_snd h _ _ _ _ _ _ _ _ hsd m hm
      · exact savedOK_nil
    apply savedOK_bgsMergeEdgeM h _ _ _ 0 _ hk
    · exact inChain_bgsLeafOneM_fst h _ _ _ _ _ _ _ hcw _
    · exact inChain_bgsLeafOneM_fst h _ _ _ _ _ _ _ hcw _
    · exact hleafSv _ _ (inStep1_seedNode _)
    · exact hleafSv _ _ (inStep1_seedNode _)
  | succ k ih =>
    intro base hk
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    exact savedOK_bgsMergeEdgeM h _ _ _ _ _ hk _ _ _ _ _ _ (inChain_chainNodeOf _) (inChain_chainNodeOf _)
      (ih _ (by omega)) (ih _ (by omega))

theorem savedOK_bgsBuildLayerOwnersM (h : Hash) (skSeed : BitVec 128) (pos layer : Nat)
    (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat) (cw : BgsDigits) (nOwners : Nat)
    (hcw : validBgsCw (some cw)) :
    ∀ rem roots saved, SavedOK saved →
      SavedOK (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw
        nOwners rem roots saved)).2 := by
  intro rem
  induction rem with
  | zero => intro roots saved hs; simpa [bgsBuildLayerOwnersM] using hs
  | succ rem ih =>
    intro roots saved hs
    unfold bgsBuildLayerOwnersM
    simp only [evalWithAnswerFn_bind]
    apply ih
    split_ifs
    · exact savedOK_bgsOwnerSubtreeM h skSeed pos layer _ rNext _ _ (by simpa using hcw) 4 0 (by decide)
    · exact hs

private theorem evalWithAnswerFn_bgsMerklePairM_getD (h : Hash) (pos height : Nat) :
    ∀ idx cur acc i, i < cur.length / 2 →
      (evalWithAnswerFn h (bgsMerklePairM pos height idx cur acc)).getD (acc.length + i) 0 =
        h (wireBgsMerkle pos 0 height (idx + i) (merkleNodeOf (cur.getD (2 * i) 0))
          (merkleNodeOf (cur.getD (2 * i + 1) 0))) := by
  intro idx cur
  induction cur using List.twoStepInduction generalizing idx with
  | nil => intro _ _ hi; simp at hi
  | singleton a => intro _ _ hi; simp at hi
  | cons_cons a b rest ih =>
    intro acc i hi
    unfold bgsMerklePairM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases i with
    | zero =>
      have hpres : ∀ (idx' : Nat) (ys acc' : List (BitVec 256)) (k : Nat), k < acc'.length →
          (evalWithAnswerFn h (bgsMerklePairM pos height idx' ys acc')).getD k 0 =
            acc'.reverse.getD k 0 := by
        intro idx' ys
        induction ys using List.twoStepInduction generalizing idx' with
        | nil => intro _ _ _; simp [bgsMerklePairM]
        | singleton _ => intro _ _ _; simp [bgsMerklePairM]
        | cons_cons x y zs ihy =>
          intro acc' k hk
          unfold bgsMerklePairM
          rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ihy (idx' + 1) _ k (by simp; omega)]
          rw [List.reverse_cons, getD_append_left _ _ _ _ (by simp; omega)]
      simp only [Nat.add_zero]
      rw [hpres (idx + 1) rest _ acc.length (by simp)]
      rw [List.reverse_cons, getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_reverse, Nat.sub_self, List.getD_cons_zero, Nat.mul_zero]
      rfl
    | succ i' =>
      have h1 := ih (idx + 1) (h (wireBgsMerkle pos 0 height idx (merkleNodeOf a) (merkleNodeOf b)) :: acc) i'
        (by simp at hi; omega)
      simp only [List.length_cons] at h1
      rw [show acc.length + (i' + 1) = acc.length + 1 + i' by omega, h1]
      rw [show idx + 1 + i' = idx + (i' + 1) by omega,
        show 2 * (i' + 1) = 2 * i' + 1 + 1 by omega]
      rfl

/-- One verify step of the layer-0 Merkle climb reproduces the signer's paired node. -/
theorem bgsMergePair_node_eq (h : Hash) (pos height : Nat) (cur : List (BitVec 256)) (idx : Nat)
    (hidx : idx / 2 < cur.length / 2) :
    (evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])).getD (idx / 2) 0 =
      h (wireBgsMerkle pos 0 height (idx / 2)
        (if idx % 2 = 0 then merkleNodeOf (cur.getD idx 0) else merkleNodeOf (cur.getD (idx ^^^ 1) 0))
        (if idx % 2 = 0 then merkleNodeOf (cur.getD (idx ^^^ 1) 0) else merkleNodeOf (cur.getD idx 0))) := by
  have hpair := evalWithAnswerFn_bgsMerklePairM_getD h pos height 0 cur [] (idx / 2) hidx
  simp only [List.length_nil, Nat.zero_add] at hpair
  have hL : (if idx % 2 = 0 then merkleNodeOf (cur.getD idx 0) else merkleNodeOf (cur.getD (idx ^^^ 1) 0)) =
      merkleNodeOf (cur.getD (2 * (idx / 2)) 0) := by
    by_cases hev : idx % 2 = 0
    · rw [if_pos hev, show 2 * (idx / 2) = idx by omega]
    · have h2 : 2 * (idx / 2) + 1 = idx := by omega
      have h1 : idx ^^^ 1 = 2 * (idx / 2) := by
        calc idx ^^^ 1 = (2 * (idx / 2) + 1) ^^^ 1 := by rw [h2]
          _ = 2 * (idx / 2) := two_mul_add_one_xor_one _
      rw [if_neg hev, h1]
  have hR : (if idx % 2 = 0 then merkleNodeOf (cur.getD (idx ^^^ 1) 0) else merkleNodeOf (cur.getD idx 0)) =
      merkleNodeOf (cur.getD (2 * (idx / 2) + 1) 0) := by
    by_cases hev : idx % 2 = 0
    · have h1 : 2 * (idx / 2) = idx := by omega
      have h2 : idx ^^^ 1 = 2 * (idx / 2) + 1 := by
        calc idx ^^^ 1 = (2 * (idx / 2)) ^^^ 1 := by rw [h1]
          _ = 2 * (idx / 2) + 1 := two_mul_xor_one _
      rw [if_pos hev, h2]
    · rw [if_neg hev, show 2 * (idx / 2) + 1 = idx by omega]
  rw [hL, hR, hpair, Nat.zero_add]

/-- Merged-root Merkle reduction: `rem` hashed levels from `2^(rem+1)` answers down to the root's `2`
    children (raw), and the verifier's climb over the `rem` saved siblings lands on child `idx / 2^rem`. -/
theorem evalWithAnswerFn_bgsMerkleReduceM_spec (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, cur.length = 2 ^ (rem + 1) → idx < 2 ^ (rem + 1) →
      let res := evalWithAnswerFn h (bgsMerkleReduceM pos rem height idx cur auth)
      res.1 = (evalWithAnswerFn h (bgsMerkleReduceM pos rem height 0 cur [])).1 ∧
      res.1.length = 2 ∧
      res.2.length = auth.length + rem ∧
      (∀ i < auth.length, res.2.getD i 0 = auth.reverse.getD i 0) ∧
      evalWithAnswerFn h (bgsVerifyMerkleM pos height idx (res.2.drop auth.length) (cur.getD idx 0)) =
        res.1.getD (idx / 2 ^ rem) 0 := by
  intro rem
  induction rem with
  | zero =>
    intro height idx cur auth hlen hidx
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_pure]
    have hdrop : auth.reverse.drop auth.length = [] := by
      rw [List.drop_eq_nil_iff, List.length_reverse]
    refine ⟨trivial, by simpa using hlen, by simp, fun _ _ => trivial, ?_⟩
    rw [hdrop]; simp [bgsVerifyMerkleM]
  | succ rem ih =>
    intro height idx cur auth hlen hidx
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    set nxt := evalWithAnswerFn h (bgsMerklePairM pos height 0 cur [])
    have hnxtLen : nxt.length = 2 ^ (rem + 1) := by
      rw [length_bgsMerklePairM, List.length_nil, Nat.zero_add, hlen, pow_succ]; omega
    have hidx2 : idx / 2 < 2 ^ (rem + 1) := by rw [pow_succ] at hidx; omega
    have hih := ih (height + 1) (idx / 2) nxt (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth) hnxtLen hidx2
    have hih0 := (ih (height + 1) 0 nxt [merkleNodeOf (cur.getD (0 ^^^ 1) 0)] hnxtLen (by positivity)).1
    have hlenRes : (evalWithAnswerFn h (bgsMerkleReduceM pos rem (height + 1) (idx / 2) nxt
        (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth))).2.length =
        auth.length + (rem + 1) := by
      have hlen2 := hih.2.2.1; simp only [List.length_cons] at hlen2; omega
    refine ⟨hih.1.trans hih0.symm, hih.2.1, hlenRes, fun i hi => ?_, ?_⟩
    · rw [hih.2.2.2.1 i (by simp; omega), List.reverse_cons, getD_append_left _ _ _ _ (by simp; omega)]
    · set res := evalWithAnswerFn h (bgsMerkleReduceM pos rem (height + 1) (idx / 2) nxt
        (merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: auth))
      have hhead : res.2.drop auth.length = merkleNodeOf (cur.getD (idx ^^^ 1) 0) :: res.2.drop (auth.length + 1) := by
        have hlt : auth.length < res.2.length := by rw [hih.2.2.1]; simp; omega
        rw [List.drop_eq_getElem_cons hlt]
        congr 1
        have hget := hih.2.2.2.1 auth.length (by simp)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
        simpa [List.reverse_cons, getD_append_right] using hget
      rw [hhead]
      unfold bgsVerifyMerkleM
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hnodeEq : h (wireBgsMerkle pos 0 height (idx / 2)
          (if idx % 2 = 0 then merkleNodeOf (cur.getD idx 0) else merkleNodeOf (cur.getD (idx ^^^ 1) 0))
          (if idx % 2 = 0 then merkleNodeOf (cur.getD (idx ^^^ 1) 0) else merkleNodeOf (cur.getD idx 0))) =
          nxt.getD (idx / 2) 0 := by
        exact (bgsMergePair_node_eq h pos height cur idx (by rw [hlen, pow_succ]; omega)).symm
      rw [hnodeEq]
      have hv := hih.2.2.2.2
      simp only [List.length_cons] at hv
      rw [hv, Nat.div_div_eq_div_mul, show 2 * 2 ^ rem = 2 ^ (rem + 1) by rw [pow_succ]; ring]

theorem inMerkle_bgsMerkleReduceM_auth (h : Hash) (pos : Nat) :
    ∀ rem height idx cur auth, (∀ x ∈ auth, InMerkle x) →
      ∀ x ∈ (evalWithAnswerFn h (bgsMerkleReduceM pos rem height idx cur auth)).2, InMerkle x := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ auth ha x hx
    simp only [bgsMerkleReduceM, evalWithAnswerFn_pure, List.mem_reverse] at hx
    exact ha x hx
  | succ rem ih =>
    intro height idx cur auth ha
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    apply ih
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact inMerkle_merkleNodeOf _
    · exact ha x hx

/-- Canonical BGS owner roots of layer `8 - k` (depends only on `skSeed, pos` and tags `0, 1`). -/
def canonBgsLayerRoots (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Nat → List (BitVec 256)
  | 0 => (List.range BGS_O_MID).map fun owner =>
      (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos 8 owner none none none)).1
  | k + 1 =>
      let prev := canonBgsLayerRoots h skSeed pos k
      (List.range (bgsLayerOwners (8 - (k + 1)))).map fun owner =>
        (evalWithAnswerFn h (bgsOwnerTreeM skSeed pos (8 - (k + 1)) owner (some prev) none none)).1

/-- Canonical top two forest nodes (raw answers at height `u - 1`). -/
def canonForestTop (h : Hash) (skSeed : BitVec 128) (pos : Nat) : List (BitVec 256) :=
  (evalWithAnswerFn h (bgsMerkleReduceM pos (BGS_U - 1) 0 0 (canonBgsLayerRoots h skSeed pos 8) [])).1

/-- Canonical children of the (merged, never hashed) forest root at global position `pos`. -/
def canonForestChildren (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Node × Node :=
  (merkleNodeOf ((canonForestTop h skSeed pos).getD 0 0), merkleNodeOf ((canonForestTop h skSeed pos).getD 1 0))

theorem evalWithAnswerFn_bgsSignFtsM_spec (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    let res := evalWithAnswerFn h (bgsSignFtsM skSeed gd)
    res.1 = canonForestChildren h skSeed gd.pos.toNat ∧
    res.2.length = FTS_NODES ∧
    (∀ i < 54, i % 6 < 5 → InChain (res.2.getD i 0)) ∧
    (∀ i < 54, InStep1 (res.2.getD i 0)) ∧
    (∀ i, 54 ≤ i → i < 58 → InMerkle (res.2.getD i 0)) ∧
    ∀ nodes : Fin TOTAL_NODES → Node,
      (∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → nodes k = res.2.getD k.val 0) →
      evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = res.1 := by
  have hbuild : ∀ (layer : Nat) (rNext : Option (List (BitVec 256))) (openOwner targetLeaf : Nat)
      (cw : BgsDigits) (nOwn : Nat) (hcw : validBgsCw (some cw)) (ho : openOwner < nOwn) (htl : targetLeaf < BGS_T),
      let res := evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed gd.pos.toNat layer rNext openOwner targetLeaf cw nOwn nOwn [] [])
      res.1 = (List.range nOwn).map (fun owner =>
        (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer owner rNext none none)).1) ∧
      res.2.length = 6 ∧
      evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
        (rNext.map fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) res.2) = res.1.getD openOwner 0 := by
    intro layer rNext openOwner targetLeaf cw nOwn hcw ho htl
    have hinv : ∀ rem roots saved, rem ≤ nOwn →
        roots.length = nOwn - rem →
        (∀ i < roots.length, roots.reverse.getD i 0 =
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer i rNext none none)).1) →
        (openOwner < nOwn - rem → saved.length = 6 ∧
          evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
            (rNext.map fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) saved) =
            (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer openOwner rNext none none)).1) →
        let res := evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed gd.pos.toNat layer rNext openOwner targetLeaf cw nOwn rem roots saved)
        res.1 = (List.range nOwn).map (fun owner =>
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer owner rNext none none)).1) ∧
        res.2.length = 6 ∧
        evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat layer openOwner targetLeaf cw
          (rNext.map fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) res.2) =
          (evalWithAnswerFn h (bgsOwnerTreeM skSeed gd.pos.toNat layer openOwner rNext none none)).1 := by
      intro rem
      induction rem with
      | zero =>
        intro roots saved _ hlen hroots hsaved
        simp only [bgsBuildLayerOwnersM, evalWithAnswerFn_pure, Nat.sub_zero] at hlen hsaved ⊢
        refine ⟨?_, (hsaved ho).1, (hsaved ho).2⟩
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          have hilt : i < roots.length := by simpa using hi1
          have hg := hroots i hilt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at hg
          simpa using hg
      | succ rem ih =>
        intro roots saved hrem hlen hroots hsaved
        unfold bgsBuildLayerOwnersM
        simp only [evalWithAnswerFn_bind]
        set own := nOwn - (rem + 1)
        have hspec := evalWithAnswerFn_bgsOwnerTreeM_spec h skSeed gd.pos.toNat layer own rNext
          (if own = openOwner then some targetLeaf else none)
          (if own = openOwner then some cw else none)
          (by split_ifs; exact hcw; trivial)
        apply ih _ _ (by omega) (by simp [hlen]; omega)
        · intro i hi
          rw [List.reverse_cons]
          by_cases hlt : i < roots.length
          · rw [getD_append_left _ _ _ _ (by simpa using hlt)]
            exact hroots i hlt
          · have hiEq : i = own := by simp only [List.length_cons] at hi; omega
            rw [getD_append_right _ _ _ _ (by simp; omega)]
            have hsub0 : i - roots.reverse.length = 0 := by simp [hlen, own]; omega
            rw [hsub0, List.getD_cons_zero, hiEq, hspec.1]
        · intro hlt
          by_cases heq : own = openOwner
          · simp only [heq, ↓reduceIte]
            have hspec' := evalWithAnswerFn_bgsOwnerTreeM_spec h skSeed gd.pos.toNat layer openOwner rNext
              (some targetLeaf) (some cw) hcw
            obtain ⟨hl6, hv⟩ := hspec'.2 targetLeaf cw rfl rfl htl
            exact ⟨hl6, hv.trans hspec'.1⟩
          · simp only [heq, ↓reduceIte]
            exact hsaved (by omega)
    have h0 := hinv nOwn [] [] le_rfl (by simp) (by intro _ hi; simp at hi) (by intro h'; omega)
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [h0.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact ho)]
    simpa using h0.2.2
  -- Induction over the 9 BGS layers `rem = 9` down to `0`
  have hlayers : ∀ rem rNext accSig, rem ≤ BGS_R →
      accSig.length = (BGS_R - rem) * 6 →
      (rem = BGS_R → rNext = none) →
      (∀ (hremLt : rem < BGS_R), rNext = some (canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem))) →
      let res := evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext accSig)
      res.1 = canonBgsLayerRoots h skSeed gd.pos.toNat 8 ∧
      res.2.length = 54 ∧
      (∀ i < accSig.length, res.2.getD i 0 = accSig.getD i 0) ∧
      ((∀ i < accSig.length, i % 6 < 5 → InChain (accSig.getD i 0)) →
        ∀ i < 54, i % 6 < 5 → InChain (res.2.getD i 0)) ∧
      ((∀ i < accSig.length, InStep1 (accSig.getD i 0)) →
        ∀ i < 54, InStep1 (res.2.getD i 0)) ∧
      (∀ (nodes : Fin TOTAL_NODES → Node) (childOpt : Option (BitVec 256)),
        (∀ k : Fin TOTAL_NODES, k.val < 54 → nodes k = res.2.getD k.val 0) →
        (rem = BGS_R → childOpt = none) →
        (∀ (hremLt : rem < BGS_R),
          childOpt = some ((canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem)).getD
            (openOwnerNat gd rem) 0)) →
        evalWithAnswerFn h (bgsVerifyLayersM gd nodes rem childOpt) =
          (canonBgsLayerRoots h skSeed gd.pos.toNat 8).getD gd.uIdx.val 0) := by
    intro rem
    induction rem with
    | zero =>
      intro rNext accSig _ hlen _ hrSome
      have h8 : BGS_R - 1 - 0 = 8 := by decide
      have hr8 := hrSome (by decide)
      rw [h8] at hr8
      unfold bgsSignLayersM
      simp only [evalWithAnswerFn_pure, hr8, Option.getD_some]
      refine ⟨trivial, by simpa [BGS_R] using hlen, fun _ _ => trivial,
        fun hacc i hi hi6 => hacc i (by simp [BGS_R] at hlen; omega) hi6,
        fun hacc i hi => hacc i (by simp [BGS_R] at hlen; omega), fun nodes childOpt _ _ hch => ?_⟩
      have hch0 := hch (by decide)
      rw [h8] at hch0
      simp only [bgsVerifyLayersM, evalWithAnswerFn_pure, hch0, Option.getD_some]
      rfl
    | succ rem ih =>
      intro rNext accSig hrem hlen hrTop hrSome
      unfold bgsSignLayersM
      dsimp only
      have hsLt : rem < BGS_R := by omega
      set openOwner := openOwnerNat gd rem
      set targetLeaf := (gd.leaves ⟨rem, hsLt⟩).val
      set cw := layerCw gd rem
      have hoLt : openOwner < bgsLayerOwners rem := by
        dsimp only [openOwner]
        cases rem with
        | zero => simpa [openOwnerNat, bgsLayerOwners] using gd.uIdx.isLt
        | succ rem' => simpa [bgsLayerOwners] using openOwnerNat_lt gd (rem' + 1)
      have htlLt : targetLeaf < BGS_T := (gd.leaves ⟨rem, hsLt⟩).isLt
      simp only [hsLt, ↓reduceDIte]
      rw [evalWithAnswerFn_bind]
      have hb := hbuild rem rNext openOwner targetLeaf cw (bgsLayerOwners rem) (validBgsCw_layerCw gd rem) hoLt htlLt
      generalize hbEq : evalWithAnswerFn h
        (bgsBuildLayerOwnersM skSeed gd.pos.toNat rem rNext openOwner targetLeaf cw
          (bgsLayerOwners rem) (bgsLayerOwners rem) [] []) = bRes at hb ⊢
      rcases bRes with ⟨roots, layerSaved⟩
      obtain ⟨hrootsEq, hsavedLen, hverLayer⟩ := hb
      dsimp only at hrootsEq hsavedLen hverLayer
      have hrootsCanon : roots = canonBgsLayerRoots h skSeed gd.pos.toNat (BGS_R - 1 - rem) := by
        rw [hrootsEq]
        by_cases htop : rem + 1 = BGS_R
        · have hrem8 : rem = 8 := by unfold BGS_R at htop; omega
          have hrNone : rNext = none := hrTop htop
          subst hrem8 hrNone
          rfl
        · have hremLt : rem + 1 < BGS_R := by omega
          have hrPrev := hrSome hremLt
          have hsub : BGS_R - 1 - rem = (BGS_R - 1 - (rem + 1)) + 1 := by unfold BGS_R at hrem hremLt ⊢; omega
          have h8sub : 8 - ((BGS_R - 1 - (rem + 1)) + 1) = rem := by unfold BGS_R at hrem hremLt ⊢; omega
          rw [hsub, canonBgsLayerRoots, h8sub, hrPrev]
      have hih := ih (some roots) (accSig ++ layerSaved) (by omega)
        (by rw [List.length_append, hlen, hsavedLen]; omega)
        (by intro hcon; omega)
        (by intro _; rw [hrootsCanon])
      have hSav : SavedOK layerSaved := by
        have := savedOK_bgsBuildLayerOwnersM h skSeed gd.pos.toNat rem rNext openOwner targetLeaf cw
          (bgsLayerOwners rem) (validBgsCw_layerCw gd rem) (bgsLayerOwners rem) [] [] savedOK_nil
        rw [hbEq] at this; exact this
      refine ⟨hih.1, hih.2.1, fun i hi => ?_, fun hacc => hih.2.2.2.1 (fun i hi hi6 => ?_),
        fun hacc => hih.2.2.2.2.1 (fun i hi => ?_), fun nodes childOpt hnodes hcTop hcSome => ?_⟩
      · rw [hih.2.2.1 i (by rw [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · by_cases hia : i < accSig.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia hi6
        · rw [List.length_append, hsavedLen] at hi
          rw [getD_append_right _ _ i 0 (by omega)]
          apply hSav.1
          rw [hsavedLen]
          unfold BGS_R at hlen
          omega
      · by_cases hia : i < accSig.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · rw [List.length_append, hsavedLen] at hi
          rw [getD_append_right _ _ i 0 (by omega)]
          apply hSav.2
          rw [hsavedLen]
          omega
      · unfold bgsVerifyLayersM
        dsimp only
        rw [evalWithAnswerFn_bind]
        have hslice : sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1) = layerSaved := by
          apply sliceNodes_eq nodes (bgsLayerSigBase rem) (BGS_L + 1) layerSaved
            (by simpa [BGS_L] using hsavedLen)
            (by unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES; omega)
          intro i hi
          have hbase : bgsLayerSigBase rem = accSig.length := by
            rw [hlen]; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hlt54 : bgsLayerSigBase rem + i < 54 := by
            unfold BGS_L at hi; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hn := hnodes ⟨bgsLayerSigBase rem + i, by unfold TOTAL_NODES; omega⟩ hlt54
          dsimp only at hn
          rw [hn, hih.2.2.1 (bgsLayerSigBase rem + i) (by rw [List.length_append, hbase, hsavedLen]; unfold BGS_L at hi; omega)]
          rw [getD_append_right accSig layerSaved (bgsLayerSigBase rem + i) 0 (by omega)]
          rw [show bgsLayerSigBase rem + i - accSig.length = i by omega]
        have hchEq : childOpt = rNext.map (fun rs => rs.getD (targetLeaf + 32 * (openOwner % 4)) 0) := by
          by_cases htop : rem + 1 = BGS_R
          · rw [hcTop htop, hrTop htop]; rfl
          · have hremLt : rem + 1 < BGS_R := by omega
            rw [hcSome hremLt, hrSome hremLt]
            simp only [Option.map_some, openOwnerNat, hsLt, ↓reduceDIte, targetLeaf, openOwner]
        have hleafEq : (if hsLt : rem < BGS_R then (gd.leaves ⟨rem, hsLt⟩).val else 0) = targetLeaf := by
          simp [hsLt, targetLeaf]
        rw [hleafEq, hslice, hchEq, hverLayer, hrootsCanon]
        apply hih.2.2.2.2.2 nodes _ hnodes (by intro hcon; omega)
        intro _
        rfl
  unfold bgsSignFtsM bgsVerifyFtsM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hL := hlayers BGS_R none [] le_rfl (by simp) (fun _ => rfl) (fun h => by omega)
  set lRes := evalWithAnswerFn h (bgsSignLayersM skSeed gd BGS_R none [])
  have hlen16 : lRes.1.length = 2 ^ (BGS_U - 1 + 1) := by
    have := length_bgsSignLayersM_fst h skSeed gd BGS_R none [] (by decide)
    simpa [BGS_O, BGS_U] using this
  have huLt : gd.uIdx.val < 2 ^ (BGS_U - 1 + 1) := by simpa [BGS_U, BGS_O] using gd.uIdx.isLt
  have hM := evalWithAnswerFn_bgsMerkleReduceM_spec h gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val lRes.1 [] hlen16 huLt
  set mRes := evalWithAnswerFn h (bgsMerkleReduceM gd.pos.toNat (BGS_U - 1) 0 gd.uIdx.val lRes.1 [])
  have hlenM : mRes.2.length = 3 := by have := hM.2.2.1; simpa [BGS_U] using this
  have hidx2 : gd.uIdx.val / 2 ^ (BGS_U - 1) < 2 := by
    have h16 : gd.uIdx.val < 16 := gd.uIdx.isLt
    rw [show (2 : Nat) ^ (BGS_U - 1) = 8 from rfl]; omega
  set idx2 := gd.uIdx.val / 2 ^ (BGS_U - 1)
  have hLlen : lRes.2.length = 54 := hL.2.1
  refine ⟨?_, ?_, fun i hi hi6 => ?_, fun i hi => ?_, fun i h54 h58 => ?_, fun nodes hnodes => ?_⟩
  · unfold canonForestChildren canonForestTop; rw [hM.1, hL.1]
  · simp only [List.length_append, hLlen, hlenM, List.length_singleton]; decide
  · rw [List.append_assoc, getD_append_left lRes.2 _ i 0 (by rw [hLlen]; exact hi)]
    exact hL.2.2.2.1 (fun j hj => absurd hj (by simp)) i hi hi6
  · rw [List.append_assoc, getD_append_left lRes.2 _ i 0 (by rw [hLlen]; exact hi)]
    exact hL.2.2.2.2.1 (fun j hj => absurd hj (by simp)) i hi
  · rw [List.append_assoc, getD_append_right lRes.2 _ i 0 (by rw [hLlen]; exact h54)]
    rw [hLlen]
    by_cases h57 : i < 57
    · rw [getD_append_left _ _ _ 0 (by rw [hlenM]; omega)]
      have hmem : mRes.2.getD (i - 54) 0 ∈ mRes.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenM]; omega)]
        exact List.getElem_mem _
      exact inMerkle_bgsMerkleReduceM_auth h _ _ _ _ _ [] (fun _ hx => absurd hx (by simp)) _ hmem
    · rw [getD_append_right _ _ _ 0 (by rw [hlenM]; omega), hlenM, show i - 54 - 3 = 0 by omega]
      exact inMerkle_merkleNodeOf _
  · have hnodes54 : ∀ k : Fin TOTAL_NODES, k.val < 54 → nodes k = lRes.2.getD k.val 0 := by
      intro k hk
      rw [hnodes k (by unfold FTS_NODES; omega), List.append_assoc]
      exact getD_append_left lRes.2 _ k.val 0 (by rw [hLlen]; exact hk)
    have hlayersVer := hL.2.2.2.2.2 nodes none hnodes54 (fun _ => rfl) (fun h => by omega)
    rw [hlayersVer, ← hL.1]
    have huAuth : sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U =
        mRes.2 ++ [merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0)] := by
      apply sliceNodes_eq nodes BGS_OTREE_SIG_BASE BGS_U _ (by simp [hlenM, BGS_U]) (by decide)
      intro i hi
      have hn := hnodes ⟨BGS_OTREE_SIG_BASE + i, by unfold BGS_U at hi; unfold BGS_OTREE_SIG_BASE TOTAL_NODES; omega⟩
        (by dsimp only; unfold BGS_U at hi; unfold BGS_OTREE_SIG_BASE FTS_NODES; omega)
      dsimp only at hn
      rw [hn, List.append_assoc, getD_append_right lRes.2 _ (BGS_OTREE_SIG_BASE + i) 0
        (by rw [hLlen]; unfold BGS_OTREE_SIG_BASE; omega)]
      rw [show BGS_OTREE_SIG_BASE + i - lRes.2.length = i by rw [hLlen]; unfold BGS_OTREE_SIG_BASE; omega]
    rw [huAuth]
    have htake : (mRes.2 ++ [merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0)]).take (BGS_U - 1) = mRes.2 := by
      rw [List.take_append_of_le_length (by rw [hlenM]; decide), List.take_of_length_le (by rw [hlenM]; decide)]
    have hsib : (mRes.2 ++ [merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0)]).getD (BGS_U - 1) 0 =
        merkleNodeOf (mRes.1.getD (idx2 ^^^ 1) 0) := by
      rw [getD_append_right _ _ _ 0 (by rw [hlenM]; decide), hlenM]; rfl
    rw [htake, hsib]
    have hclimb := hM.2.2.2.2
    simp only [List.length_nil, List.drop_zero] at hclimb
    rw [hclimb]
    unfold mergedChildren
    have hc : idx2 = 0 ∨ idx2 = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hidx2)
    rcases hc with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

/-! ### HT Functional Correctness (`leafM`, `treehashM`, `honest_correct`) -/

private theorem evalWithAnswerFn_authClimbM_append (h : Hash) (layer tree : Nat) :
    ∀ auth1 auth2 lvl nidx cur,
      evalWithAnswerFn h (authClimbM layer tree lvl nidx (auth1 ++ auth2) cur) =
        evalWithAnswerFn h (authClimbM layer tree (lvl + auth1.length) (nidx / 2 ^ auth1.length)
          auth2 (evalWithAnswerFn h (authClimbM layer tree lvl nidx auth1 cur))) := by
  intro auth1
  induction auth1 with
  | nil => intro auth2 lvl nidx cur; simp [authClimbM]
  | cons sib rest ih =>
    intro auth2 lvl nidx cur
    simp only [List.cons_append, authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, List.length_cons]
    rw [ih auth2 (lvl + 1) (nidx / 2)]
    rw [show lvl + 1 + rest.length = lvl + (rest.length + 1) by omega]
    rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ rest.length = 2 ^ (rest.length + 1) by rw [pow_succ]; ring]

private theorem evalWithAnswerFn_goChains_append (h : Hash) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ cs1 cs2 ci acc,
      evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep ci (cs1 ++ cs2) acc) =
        evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep (ci + cs1.length) cs2
          ((evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep ci cs1 acc)).reverse)) := by
  intro cs1
  induction cs1 with
  | nil => intro cs2 ci acc; simp [verifyLeafM.goChains]
  | cons nd rest ih =>
    intro cs2 ci acc
    simp only [List.cons_append, verifyLeafM.goChains, evalWithAnswerFn_bind, List.length_cons]
    rw [ih cs2 (ci + 1), show ci + 1 + rest.length = ci + (rest.length + 1) by omega]

/-! #### FRAC range invariants of the saved HT chain nodes -/

theorem inChain_chainM_pos (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, 1 ≤ start → InChain nd →
      InChain (evalWithAnswerFn h (chainM layer tree leaf chain start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd _ hnd; simpa [chainM] using hnd
  | succ steps ih =>
    intro start nd hs _
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih (start + 1) _ (by omega)
    simp only [chainRed, show start ≠ 0 by omega, ↓reduceIte]
    exact inChain_chainNodeOf _

/-- A chain started at step `0` is chain-range after `n ≠ 1` steps (`n = 1` is the step-1 node). -/
theorem inChain_chainM_zero (h : Hash) (layer tree leaf chain n : Nat) (hn : n ≠ 1) (nd : Node)
    (hnd : InChain nd) : InChain (evalWithAnswerFn h (chainM layer tree leaf chain 0 n nd)) := by
  rcases n with _ | _ | k
  · simpa [chainM] using hnd
  · exact absurd rfl hn
  · simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    exact inChain_chainM_pos h layer tree leaf chain k 2 _ (by omega)
      (by simp only [chainRed, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; exact inChain_chainNodeOf _)

/-- Every chain value is step-1-range (seed, step-1 node or chain node). -/
theorem inStep1_chainM (h : Hash) (layer tree leaf chain : Nat) :
    ∀ steps start nd, InStep1 nd → InStep1 (evalWithAnswerFn h (chainM layer tree leaf chain start steps nd)) := by
  intro steps
  induction steps with
  | zero => intro start nd hnd; simpa [chainM] using hnd
  | succ steps ih =>
    intro start nd _
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    apply ih
    unfold chainRed; split_ifs
    · exact inStep1_step1NodeOf _
    · exact inStep1_of_inChain (inChain_chainNodeOf _)

private theorem rev_cons_getD {m : Node} {xs : List Node} {i : Nat} :
    (m :: xs).reverse.getD i 0 = if i < xs.length then xs.reverse.getD i 0 else if i = xs.length then m else 0 := by
  rw [List.reverse_cons]
  split_ifs with h1 h2
  · exact getD_append_left _ _ _ _ (by simpa using h1)
  · rw [getD_append_right _ _ _ _ (by simp; omega)]; simp [h2]
  · rw [getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_reverse]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private theorem inMerkle_append_merkleNodeOf {xs : List Node}
    (hx : ∀ i < xs.length, InMerkle (xs.getD i 0)) (a : BitVec 256) :
    ∀ i < (xs ++ [merkleNodeOf a]).length, InMerkle ((xs ++ [merkleNodeOf a]).getD i 0) := by
  intro i hi
  by_cases hil : i < xs.length
  · rw [getD_append_left _ _ _ _ hil]; exact hx i hil
  · simp only [List.length_append, List.length_singleton] at hi
    rw [getD_append_right _ _ _ _ (by omega), show i - xs.length = 0 by omega]
    exact inMerkle_merkleNodeOf a

theorem evalWithAnswerFn_leafM_spec (h : Hash) (skSeed : BitVec 128)
    (layer tree leaf : Nat) (saveV : Option (Nat → Nat)) (hsv : validSaveV layer saveV) :
    let res := evalWithAnswerFn h (leafM skSeed layer tree leaf saveV)
    res.1 = (evalWithAnswerFn h (leafM skSeed layer tree leaf none)).1 ∧
    (∀ vf, saveV = some vf →
      res.2.length = htL layer ∧
      evalWithAnswerFn h (verifyLeafM layer tree leaf vf res.2) = res.1 ∧
      (∀ ci < htL layer, vf ci ≠ htW layer - 2 → InChain (res.2.getD ci 0)) ∧
      (∀ ci < htL layer, InStep1 (res.2.getD ci 0))) := by
  set L := htL layer
  set maxStep := htW layer - 1
  have hsplit : ∀ (vf : Nat → Nat) ci s, ci < L → vf ci ≤ maxStep →
      let mid := evalWithAnswerFn h (chainM layer tree leaf ci 0 (maxStep - vf ci) s)
      let e := evalWithAnswerFn h (chainM layer tree leaf ci (maxStep - vf ci) (vf ci) mid)
      e = evalWithAnswerFn h (chainM layer tree leaf ci 0 maxStep s) := by
    intro vf ci s _ hvle
    have hadd := congrArg (evalWithAnswerFn h) (chainM_add layer tree leaf ci (maxStep - vf ci) (vf ci) 0 s)
    rw [evalWithAnswerFn_bind, Nat.zero_add, show maxStep - vf ci + vf ci = maxStep by omega] at hadd
    exact hadd
  have hgo : ∀ rem pair ends endsN saved,
      ends = endsN →
      2 * pair ≤ L → L ≤ 2 * (pair + rem) → 2 * (pair + rem) ≤ L + 1 →
      (∀ vf, saveV = some vf →
        saved.length = 2 * pair ∧
        evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 saved.reverse []) = ends.reverse ∧
        (∀ i < saved.length, vf i ≠ maxStep - 1 → InChain (saved.reverse.getD i 0)) ∧
        (∀ i < saved.length, InStep1 (saved.reverse.getD i 0))) →
      let r1 := evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf saveV L maxStep pair rem ends saved)
      let r0 := evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf none L maxStep pair rem endsN [])
      r1.1 = r0.1 ∧
      (∀ vf, saveV = some vf →
        r1.2.length = L ∧
        evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 r1.2 []) = r1.1 ∧
        (∀ i < L, vf i ≠ maxStep - 1 → InChain (r1.2.getD i 0)) ∧
        (∀ i < L, InStep1 (r1.2.getD i 0))) := by
    intro rem
    induction rem with
    | zero =>
      intro pair ends endsN saved heq h1 h2 _ hinv
      simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
      intro vf hvf
      obtain ⟨hlen, hch, hrng, hrng1⟩ := hinv vf hvf
      have hp : 2 * pair = L := by omega
      exact ⟨by simp [hlen, hp], by rw [hch, heq], fun i hi hv => hrng i (by omega) hv,
        fun i hi => hrng1 i (by omega)⟩
    | succ rem ih =>
      intro pair ends endsN saved heq h1 h2 h3 hinv
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      set ans := h (wirePrfHt layer tree leaf pair skSeed)
      set s0 := seedNode (ans.extractLsb' 0 128)
      set s1 := seedNode (ans.extractLsb' 128 128)
      cases saveV with
      | none =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun _ hc => by cases hc)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp [leafM.goPairs, heq]
      | some vf =>
        simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have he0 : evalWithAnswerFn h (chainM layer tree leaf (2 * pair) (maxStep - vf (2 * pair)) (vf (2 * pair))
            (evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0))) =
            evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 maxStep s0) :=
          hsplit vf (2 * pair) s0 (by omega) (hsv (2 * pair) (by omega))
        set mid0 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 (maxStep - vf (2 * pair)) s0)
        set e0 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair) 0 maxStep s0)
        rw [he0]
        obtain ⟨hlen, hch, hrng, hrng1⟩ := hinv vf rfl
        have hmid0 : vf (2 * pair) ≠ maxStep - 1 → InChain mid0 := fun hv =>
          inChain_chainM_zero h _ _ _ _ _
            (by have := hsv (2 * pair) (by omega); have hms : maxStep = htW layer - 1 := rfl; omega) _
            (inChain_seedNode _)
        have hmid0' : InStep1 mid0 := inStep1_chainM h _ _ _ _ _ _ _ (inStep1_seedNode _)
        have hch1 : evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 (mid0 :: saved).reverse []) =
            (e0 :: ends).reverse := by
          rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch, List.length_reverse, hlen]
          simp only [Nat.zero_add, verifyLeafM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            List.reverse_cons, List.reverse_reverse, he0]
        by_cases hci1 : 2 * pair + 1 < L
        · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          have he1 : evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) (maxStep - vf (2 * pair + 1)) (vf (2 * pair + 1))
              (evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1))) =
              evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1) :=
            hsplit vf (2 * pair + 1) s1 hci1 (hsv (2 * pair + 1) hci1)
          set mid1 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 (maxStep - vf (2 * pair + 1)) s1)
          set e1 := evalWithAnswerFn h (chainM layer tree leaf (2 * pair + 1) 0 maxStep s1)
          rw [he1]
          have hmid1 : vf (2 * pair + 1) ≠ maxStep - 1 → InChain mid1 := fun hv =>
            inChain_chainM_zero h _ _ _ _ _
              (by have := hsv (2 * pair + 1) hci1; have hms : maxStep = htW layer - 1 := rfl; omega) _
              (inChain_seedNode _)
          have hmid1' : InStep1 mid1 := inStep1_chainM h _ _ _ _ _ _ _ (inStep1_seedNode _)
          have hch2 : evalWithAnswerFn h (verifyLeafM.goChains layer tree leaf vf maxStep 0 (mid1 :: mid0 :: saved).reverse []) =
              (e1 :: e0 :: ends).reverse := by
            rw [List.reverse_cons, evalWithAnswerFn_goChains_append, hch1, List.length_reverse, List.length_cons, hlen]
            simp only [Nat.zero_add, verifyLeafM.goChains, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
              List.reverse_cons, List.reverse_reverse, he1]
          exact ih (pair + 1) _ _ _ (by simp [heq]) (by omega) (by omega) (by omega) (fun vf' hvf' => by
            injection hvf' with hEq; subst hEq
            refine ⟨by simp [hlen]; omega, hch2, fun i hi hv => ?_, fun i hi => ?_⟩
            · rw [rev_cons_getD]
              simp only [List.length_cons] at hi
              split_ifs with hA hB
              · rw [rev_cons_getD]
                split_ifs with hC hD
                · exact hrng i hC hv
                · subst hD; rw [hlen] at hv; exact hmid0 hv
                · simp only [List.length_cons] at hA; omega
              · rw [hB] at hv; simp only [List.length_cons, hlen] at hv; exact hmid1 hv
              · simp only [List.length_cons] at hA hB; omega
            · rw [rev_cons_getD]
              simp only [List.length_cons] at hi
              split_ifs with hA hB
              · rw [rev_cons_getD]
                split_ifs with hC hD
                · exact hrng1 i hC
                · exact hmid0'
                · simp only [List.length_cons] at hA; omega
              · exact hmid1'
              · simp only [List.length_cons] at hA hB; omega)
        · simp only [hci1, ↓reduceIte]
          have hrem0 : rem = 0 := by omega
          subst hrem0
          have hL : 2 * pair + 1 = L := by omega
          simp only [leafM.goPairs, evalWithAnswerFn_pure, heq, true_and]
          intro vf' hvf'
          injection hvf' with hEq; subst hEq
          refine ⟨by simp [hlen, hL], by rw [hch1, heq], fun i hi hv => ?_, fun i hi => ?_⟩
          · rw [rev_cons_getD]
            split_ifs with hA hB
            · exact hrng i hA hv
            · subst hB; rw [hlen] at hv; exact hmid0 hv
            · omega
          · rw [rev_cons_getD]
            split_ifs with hA hB
            · exact hrng1 i hA
            · exact hmid0'
            · omega
  have hres := hgo ((L + 1) / 2) 0 [] [] [] rfl (by omega) (by omega) (by omega)
    (fun vf _ => ⟨rfl, by simp [verifyLeafM.goChains], fun i hi => absurd hi (by simp),
      fun i hi => absurd hi (by simp)⟩)
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  constructor
  · rw [hres.1]
  · intro vf hvf
    obtain ⟨hlen, hch, hrng, hrng1⟩ := hres.2 vf hvf
    refine ⟨hlen, ?_, fun ci hci hv => hrng ci hci (by have hms : maxStep = htW layer - 1 := rfl; omega), hrng1⟩
    unfold verifyLeafM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rw [hch]

/-- The `skip_top` leaf saves exactly the chains `leafM` saves. -/
theorem evalWithAnswerFn_leafSkipM (h : Hash) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (vf : Nat → Nat) :
    evalWithAnswerFn h (leafSkipM skSeed layer tree leaf vf) =
      (evalWithAnswerFn h (leafM skSeed layer tree leaf (some vf))).2 := by
  set L := htL layer
  set maxStep := htW layer - 1
  have hgo : ∀ rem pair ends saved,
      evalWithAnswerFn h (leafSkipM.goPairs skSeed layer tree leaf vf L maxStep pair rem saved) =
        (evalWithAnswerFn h (leafM.goPairs skSeed layer tree leaf (some vf) L maxStep pair rem ends saved)).2 := by
    intro rem
    induction rem with
    | zero => intro pair ends saved; simp [leafSkipM.goPairs, leafM.goPairs]
    | succ rem ih =>
      intro pair ends saved
      unfold leafSkipM.goPairs leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, chainWithSave, evalWithAnswerFn_pure]
      split_ifs
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; exact ih _ _ _
      · exact ih _ _ _
  unfold leafSkipM leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  exact hgo _ _ _ _

theorem evalWithAnswerFn_treehashM_spec (h : Hash) (skSeed : BitVec 128)
    (layer tree : Nat) (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hsv : validSaveV layer saveV) :
    ∀ height base,
      let res := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height base)
      res.1 = (evalWithAnswerFn h (treehashM skSeed layer tree none none height base)).1 ∧
      (∀ tl vf, targetLeaf = some tl → saveV = some vf → tl / 2 ^ height = base → tl < htN layer →
        res.2.2.length = htL layer ∧
        res.2.1.length = height ∧
        evalWithAnswerFn h (authClimbM layer tree 0 tl res.2.1
          (evalWithAnswerFn h (verifyLeafM layer tree tl vf res.2.2))) = res.1 ∧
        (∀ ci < htL layer, vf ci ≠ htW layer - 2 → InChain (res.2.2.getD ci 0)) ∧
        (∀ ci < htL layer, InStep1 (res.2.2.getD ci 0)) ∧
        (∀ i < res.2.1.length, InMerkle (res.2.1.getD i 0))) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    by_cases hb : base < htN layer
    · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      have hsv' : validSaveV layer (match targetLeaf with | some tl => if tl = base then saveV else none | none => none) := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          by_cases heq : tl = base
          · simp only [heq, ↓reduceIte]; exact hsv
          · simp only [heq, ↓reduceIte]; trivial
      have hlf := evalWithAnswerFn_leafM_spec h skSeed layer tree base _ hsv'
      refine ⟨hlf.1, fun tl vf htl hvf hdiv _ => ?_⟩
      subst htl hvf
      simp only [pow_zero, Nat.div_one] at hdiv
      subst hdiv
      simp only [↓reduceIte] at hlf ⊢
      obtain ⟨hlen, hv, hrng, hrng1⟩ := hlf.2 vf rfl
      refine ⟨hlen, rfl, ?_, hrng, hrng1, fun i hi => absurd hi (by simp)⟩
      simp only [authClimbM, evalWithAnswerFn_pure]; exact hv
    · simp only [hb, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      refine ⟨trivial, fun tl vf _ _ hdiv htlN => ?_⟩
      simp only [pow_zero, Nat.div_one] at hdiv
      omega
  | succ height ih =>
    intro base
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have ihL := ih (2 * base)
    have ihR := ih (2 * base + 1)
    set resL := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height (2 * base))
    set resR := evalWithAnswerFn h (treehashM skSeed layer tree targetLeaf saveV height (2 * base + 1))
    set root := h (wireH layer tree base height (merkleNodeOf resL.1) (merkleNodeOf resR.1))
    refine ⟨?_, fun tl vf htl hvf hdiv htlN => ?_⟩
    · cases targetLeaf with
      | none => simp only [evalWithAnswerFn_pure, root]; rw [ihL.1, ihR.1]
      | some tl =>
        dsimp only
        split_ifs <;> (simp only [evalWithAnswerFn_pure, root]; rw [ihL.1, ihR.1])
    · subst htl hvf
      dsimp only
      have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
        have h2 : (tl / 2 ^ height) / 2 = base := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
        omega
      rcases hcases with hL | hR
      · simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvL, hlenL, hverL, hrngL, hrngL1, hauL⟩ := ihL.2 tl vf rfl rfl hL htlN
        refine ⟨hsvL, by simp [hlenL], ?_, hrngL, hrngL1, inMerkle_append_merkleNodeOf hauL _⟩
        rw [evalWithAnswerFn_authClimbM_append, hverL, hlenL, Nat.zero_add, hL]
        simp only [authClimbM, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root]
      · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
        simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
        obtain ⟨hsvR, hlenR, hverR, hrngR, hrngR1, hauR⟩ := ihR.2 tl vf rfl rfl hR htlN
        refine ⟨hsvR, by simp [hlenR], ?_, hrngR, hrngR1, inMerkle_append_merkleNodeOf hauR _⟩
        rw [evalWithAnswerFn_authClimbM_append, hverR, hlenR, Nat.zero_add, hR]
        have hmod : (2 * base + 1) % 2 ≠ 0 := by omega
        have hdv : (2 * base + 1) / 2 = base := by omega
        simp only [authClimbM, hmod, ↓reduceIte, hdv,
          evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, root]

/-- Canonical children of a merged tree's (never hashed) root. -/
def canonTreeChildren (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) : Node × Node :=
  (merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree none none (htHeight layer - 1) 0)).1,
   merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree none none (htHeight layer - 1) 1)).1)

theorem evalWithAnswerFn_treeTopM_spec (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) (hhl : 1 ≤ htHeight layer)
    (htl : tl < 2 ^ htHeight layer) (htlN : tl < htN layer) :
    let res := evalWithAnswerFn h (treeTopM skSeed layer tree (some tl) (some vf))
    res.1 = canonTreeChildren h skSeed layer tree ∧
    res.2.2.length = htL layer ∧
    res.2.1.length = htHeight layer ∧
    mergedChildren (tl / 2 ^ (htHeight layer - 1))
      (evalWithAnswerFn h (authClimbM layer tree 0 tl (res.2.1.take (htHeight layer - 1))
        (evalWithAnswerFn h (verifyLeafM layer tree tl vf res.2.2))))
      (res.2.1.getD (htHeight layer - 1) 0) = res.1 ∧
    (∀ ci < htL layer, vf ci ≠ htW layer - 2 → InChain (res.2.2.getD ci 0)) ∧
    (∀ ci < htL layer, InStep1 (res.2.2.getD ci 0)) ∧
    (∀ i < res.2.1.length, InMerkle (res.2.1.getD i 0)) := by
  unfold treeTopM
  simp only [evalWithAnswerFn_bind]
  set hl := htHeight layer
  have ihL := evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv (hl - 1) 0
  have ihR := evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv (hl - 1) 1
  set resL := evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (hl - 1) 0)
  set resR := evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (hl - 1) 1)
  have hcanon : (merkleNodeOf resL.1, merkleNodeOf resR.1) = canonTreeChildren h skSeed layer tree := by
    unfold canonTreeChildren; rw [ihL.1, ihR.1]
  have hpow : 2 ^ hl = 2 * 2 ^ (hl - 1) := by rw [← pow_succ']; congr 1; omega
  have hc : tl / 2 ^ (hl - 1) = 0 ∨ tl / 2 ^ (hl - 1) = 1 := by
    have h2 : tl / 2 ^ (hl - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact htl)
    exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp h2)
  rcases hc with h0 | h1
  · simp only [h0, ↓reduceIte, evalWithAnswerFn_pure]
    obtain ⟨hsvL, hlenL, hverL, hrngL, hrngL1, hauL⟩ := ihL.2 tl vf rfl rfl h0 htlN
    refine ⟨hcanon, hsvL, by simp [hlenL]; omega, ?_, hrngL, hrngL1, inMerkle_append_merkleNodeOf hauL _⟩
    rw [List.take_append_of_le_length (by rw [hlenL]), List.take_of_length_le (by rw [hlenL]),
      getD_append_right _ _ _ 0 (by rw [hlenL]), hlenL, Nat.sub_self, List.getD_cons_zero, hverL]
    simp [mergedChildren]
  · have hne : tl / 2 ^ (hl - 1) ≠ 0 := by rw [h1]; decide
    simp only [hne, ↓reduceIte, evalWithAnswerFn_pure]
    obtain ⟨hsvR, hlenR, hverR, hrngR, hrngR1, hauR⟩ := ihR.2 tl vf rfl rfl h1 htlN
    refine ⟨hcanon, hsvR, by simp [hlenR]; omega, ?_, hrngR, hrngR1, inMerkle_append_merkleNodeOf hauR _⟩
    rw [List.take_append_of_le_length (by rw [hlenR]), List.take_of_length_le (by rw [hlenR]),
      getD_append_right _ _ _ 0 (by rw [hlenR]), hlenR, Nat.sub_self, List.getD_cons_zero, hverR, h1]
    simp [mergedChildren]

/-- The `skip_top` signer tree returns exactly the auth path and saved chains of the full `treehashM`. -/
theorem evalWithAnswerFn_treehashSkipM (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) :
    ∀ height base, tl / 2 ^ height = base → tl < htN layer →
      evalWithAnswerFn h (treehashSkipM skSeed layer tree tl vf height base) =
        ((evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.1,
         (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.2) := by
  intro height
  induction height with
  | zero =>
    intro base hdiv htlN
    simp only [pow_zero, Nat.div_one] at hdiv
    subst hdiv
    unfold treehashSkipM treehashM
    simp only [htlN, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [evalWithAnswerFn_leafSkipM]
  | succ height ih =>
    intro base hdiv htlN
    have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    simp only [treehashSkipM, treehashM]
    rcases hcases with hL | hR
    · simp only [hL, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      rw [ih (2 * base) hL htlN]
      have hR1 := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv height (2 * base + 1)).1
      rw [← hR1]
    · have hne : tl / 2 ^ height ≠ 2 * base := by omega
      simp only [hne, hR, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
        show ¬ (2 * base + 1 = 2 * base) by omega]
      rw [ih (2 * base + 1) hR htlN]
      have hL1 := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv height (2 * base)).1
      rw [← hL1]

/-- `buildTreeCacheM` authPath matches `treehashM`'s auth path identically. -/
theorem evalWithAnswerFn_buildTreeCacheM_authPath (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) :
    ∀ height base, tl / 2 ^ height = base → tl < htN layer →
      (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree height base)).authPath height tl =
        (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.1 := by
  intro height
  induction height with
  | zero =>
    intro base hdiv htlN
    have hbase : tl = base := by simpa using hdiv
    subst hbase
    unfold buildTreeCacheM treehashM
    rw [if_pos htlN, if_pos htlN]
    simp [evalWithAnswerFn_bind, evalWithAnswerFn_pure, MerkleTree.authPath]
  | succ height ih =>
    intro base hdiv htlN
    have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    have hLroot := (compBlocks_buildTreeCacheM h skSeed layer tree height (2 * base)).2
    have hRroot := (compBlocks_buildTreeCacheM h skSeed layer tree height (2 * base + 1)).2
    have hL1 := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv height (2 * base)).1
    have hR1 := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv height (2 * base + 1)).1
    unfold buildTreeCacheM treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, MerkleTree.authPath]
    rcases hcases with hL | hR
    · have hmod : (tl / 2 ^ height) % 2 = 0 := by omega
      rw [if_pos hmod, if_pos hL, evalWithAnswerFn_pure]
      dsimp only
      rw [ih (2 * base) hL htlN, hRroot, ← hR1]
    · have hmod : (tl / 2 ^ height) % 2 ≠ 0 := by omega
      have hne : tl / 2 ^ height ≠ 2 * base := by omega
      rw [if_neg hmod, if_neg hne, if_pos hR, evalWithAnswerFn_pure]
      dsimp only
      rw [ih (2 * base + 1) hR htlN, hLroot, ← hL1]

/-- `buildTreeCacheM` leafAt returns the exact honest leaf answer. -/
theorem evalWithAnswerFn_buildTreeCacheM_leafAt (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat) :
    ∀ height base, tl / 2 ^ height = base → tl < htN layer →
      (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree height base)).leafAt height tl =
        (evalWithAnswerFn h (leafM skSeed layer tree tl none)).1 := by
  intro height
  induction height with
  | zero =>
    intro base hdiv htlN
    have hbase : tl = base := by simpa using hdiv
    subst hbase
    unfold buildTreeCacheM
    rw [if_pos htlN]
    simp [evalWithAnswerFn_bind, evalWithAnswerFn_pure, MerkleTree.leafAt, MerkleTree.root]
  | succ height ih =>
    intro base hdiv htlN
    have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    unfold buildTreeCacheM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, MerkleTree.leafAt]
    rcases hcases with hL | hR
    · rw [if_pos (by omega)]; exact ih (2 * base) hL htlN
    · rw [if_neg (by omega)]; exact ih (2 * base + 1) hR htlN

/-- `leafSkipM` returns the exact saved chains of `treehashM`. -/
theorem evalWithAnswerFn_leafSkipM_eq_treehashM (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) :
    ∀ height base, tl / 2 ^ height = base → tl < htN layer →
      evalWithAnswerFn h (leafSkipM skSeed layer tree tl vf) =
        (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.2 := by
  intro height
  induction height with
  | zero =>
    intro base hdiv htlN
    have hbase : tl = base := by simpa using hdiv
    subst hbase
    unfold treehashM
    rw [if_pos htlN]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ↓reduceIte]
    exact evalWithAnswerFn_leafSkipM h skSeed layer tree tl vf
  | succ height ih =>
    intro base hdiv htlN
    have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    rcases hcases with hL | hR
    · rw [if_pos hL]; exact ih (2 * base) hL htlN
    · rw [if_neg (by omega), if_pos hR]; exact ih (2 * base + 1) hR htlN

private theorem eq_three_of_htMerged_false {l : Nat} (hl4 : l < D_LAYERS) (hm : htMerged l ≠ true) : l = 3 := by
  have hnot : ¬ l < 3 := by
    intro h3; exact hm (by unfold htMerged; exact decide_eq_true h3)
  unfold D_LAYERS at hl4; omega

private theorem evalWithAnswerFn_buildTreeCacheM_succ (h : Hash) (skSeed : BitVec 128)
    (layer tree n base : Nat) :
    evalWithAnswerFn h (buildTreeCacheM skSeed layer tree (n + 1) base) =
      MerkleTree.node
        (h (wireH layer tree base n
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree n (2 * base))).root)
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree n (2 * base + 1))).root)))
        (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree n (2 * base)))
        (evalWithAnswerFn h (buildTreeCacheM skSeed layer tree n (2 * base + 1))) := by
  conv_lhs => unfold buildTreeCacheM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

private theorem authPath_node_getD_last (v : BitVec 256) (tL tR : MerkleTree) (n leaf : Nat)
    (hlenL : (leaf / 2 ^ n) % 2 = 0 → (tL.authPath n leaf).length = n)
    (hlenR : (leaf / 2 ^ n) % 2 ≠ 0 → (tR.authPath n leaf).length = n) :
    ((MerkleTree.node v tL tR).authPath (n + 1) leaf).getD n 0 =
      if (leaf / 2 ^ n) % 2 = 0 then merkleNodeOf tR.root else merkleNodeOf tL.root := by
  unfold MerkleTree.authPath
  by_cases hmod : (leaf / 2 ^ n) % 2 = 0
  · rw [if_pos hmod, if_pos hmod, getD_append_right _ _ n 0 (by rw [hlenL hmod]), hlenL hmod,
      Nat.sub_self, List.getD_cons_zero]
  · rw [if_neg hmod, if_neg hmod, getD_append_right _ _ n 0 (by rw [hlenR hmod]), hlenR hmod,
      Nat.sub_self, List.getD_cons_zero]

/-- Height-8 element `auth[3][8]` of `l3Cache.authPath 9 leaf` is `L3_top[1 - leaf/256]`, and is `InMerkle`. -/
theorem evalWithAnswerFn_buildL3CacheM_auth8 (h : Hash) (skSeed : BitVec 128) {leaf : Nat} (hlf : leaf < htN 3) :
    let t := evalWithAnswerFn h (buildL3CacheM skSeed)
    (t.authPath (htHeight 3) leaf).getD 8 0 = (if leaf < 256 then t.rightChild else t.leftChild) ∧
    InMerkle (if leaf < 256 then t.rightChild else t.leftChild) := by
  dsimp only
  have htEq : evalWithAnswerFn h (buildL3CacheM skSeed) =
      MerkleTree.node
        (h (wireH 3 0 0 8
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 0)).root)
          (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 1)).root)))
        (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 0))
        (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 1)) := by
    have h1 := evalWithAnswerFn_buildTreeCacheM_succ h skSeed 3 0 8 0
    simpa only [buildL3CacheM, htHeight, Nat.mul_zero, Nat.zero_add] using h1
  rw [htEq]
  have hlt512 : leaf < 512 := by change leaf < 418 at hlf; omega
  have hlen8 : ∀ b, leaf / 2 ^ 8 = b →
      ((evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 b)).authPath 8 leaf).length = 8 := by
    intro b hdiv
    rw [evalWithAnswerFn_buildTreeCacheM_authPath h skSeed 3 0 leaf (fun _ => 0) (fun _ _ => Nat.zero_le _) 8 b hdiv hlf]
    exact ((evalWithAnswerFn_treehashM_spec h skSeed 3 0 (some leaf) (some (fun _ => 0))
      (fun _ _ => Nat.zero_le _) 8 b).2 leaf (fun _ => 0) rfl rfl hdiv hlf).2.1
  have hget := authPath_node_getD_last
    (h (wireH 3 0 0 8
      (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 0)).root)
      (merkleNodeOf (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 1)).root)))
    (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 0))
    (evalWithAnswerFn h (buildTreeCacheM skSeed 3 0 8 1))
    8 leaf
    (fun hmod => hlen8 0 (by omega))
    (fun hmod => hlen8 1 (by omega))
  simp only [MerkleTree.leftChild, MerkleTree.rightChild]
  have hcond : ((leaf / 2 ^ 8) % 2 = 0) ↔ leaf < 256 := by omega
  constructor
  · change ((MerkleTree.node _ _ _).authPath (8 + 1) leaf).getD 8 0 = _
    rw [hget]
    by_cases h256 : leaf < 256
    · rw [if_pos (hcond.mpr h256), if_pos h256]
    · rw [if_neg (fun hm => h256 (hcond.mp hm)), if_neg h256]
  · split_ifs <;> exact inMerkle_merkleNodeOf _

/-- One signer layer with upfront `l3Cache`: merged layers hand back the root's children; layer 3 yields the
    cached auth path and `leafSkipM` chains whose verifier climb reaches the full tree's root. -/
theorem evalWithAnswerFn_htLayerSignM_spec (h : Hash) (seed : BitVec 128) (l3Cache : MerkleTree)
    (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM seed)) (l tree leaf : Nat)
    (vf : Nat → Nat) (hsv : validSaveV l (some vf)) (hl1 : 1 ≤ htHeight l)
    (hleaf : leaf < 2 ^ htHeight l) (hleafN : leaf < htN l) (htree3 : l = 3 → tree = 0) (hl4 : l < D_LAYERS) :
    let res := evalWithAnswerFn h (htLayerSignM seed l3Cache l tree leaf vf)
    res.2.2.length = htL l ∧ res.2.1.length = htHeight l ∧
    (∀ ci < htL l, vf ci ≠ htW l - 2 → InChain (res.2.2.getD ci 0)) ∧
    (∀ ci < htL l, InStep1 (res.2.2.getD ci 0)) ∧
    (∀ i < res.2.1.length, InMerkle (res.2.1.getD i 0)) ∧
    (htMerged l = true → mergedChildren (leaf / 2 ^ (htHeight l - 1))
      (evalWithAnswerFn h (authClimbM l tree 0 leaf (res.2.1.take (htHeight l - 1))
        (evalWithAnswerFn h (verifyLeafM l tree leaf vf res.2.2))))
      (res.2.1.getD (htHeight l - 1) 0) = res.1) ∧
    (htMerged l = false → evalWithAnswerFn h (authClimbM l tree 0 leaf res.2.1
        (evalWithAnswerFn h (verifyLeafM l tree leaf vf res.2.2))) =
      (evalWithAnswerFn h (treehashM seed l tree none none (htHeight l) 0)).1) := by
  unfold htLayerSignM
  by_cases hm : htMerged l = true
  · simp only [hm, ↓reduceIte]
    obtain ⟨_, hlc, hla, hv, hr1, hr2, hr3⟩ := evalWithAnswerFn_treeTopM_spec h seed l tree leaf vf hsv hl1 hleaf hleafN
    exact ⟨hlc, hla, hr1, hr2, hr3, fun _ => hv, fun hf => by simp [hm] at hf⟩
  · have hmf : htMerged l = false := by simpa using hm
    have hlEq3 : l = 3 := eq_three_of_htMerged_false hl4 hm
    subst hlEq3
    have htree0 : tree = 0 := htree3 rfl
    subst htree0
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hdiv : leaf / 2 ^ htHeight 3 = 0 := Nat.div_eq_of_lt hleaf
    rw [hl3, buildL3CacheM,
      evalWithAnswerFn_buildTreeCacheM_authPath h seed 3 0 leaf vf hsv (htHeight 3) 0 hdiv hleafN,
      evalWithAnswerFn_leafSkipM_eq_treehashM h seed 3 0 leaf vf hsv (htHeight 3) 0 hdiv hleafN]
    have hsp := evalWithAnswerFn_treehashM_spec h seed 3 0 (some leaf) (some vf) hsv (htHeight 3) 0
    obtain ⟨hlc, hla, hv, hr1, hr2, hr3⟩ := hsp.2 leaf vf rfl rfl hdiv hleafN
    exact ⟨hlc, hla, hr1, hr2, hr3, fun ht => by simp [hmf] at ht, fun _ => hv.trans hsp.1⟩

private theorem xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  have h1 : n ^^^ 1 = (n / 2) * 2 + ((n % 2) ^^^ 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_xor, Nat.testBit_zero, Nat.mul_add_mod_self_right, Nat.testBit_mod_two_pow]
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h2 with h | h <;> simp [h]
    | succ i =>
      have h1tb : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
      rw [Nat.testBit_xor, h1tb, Bool.xor_false]
      have hlt : (n % 2) ^^^ 1 < 2 := by
        have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h2 with h | h <;> simp [h]
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.mul_comm (n / 2) 2,
        Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
  rw [h1]
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h | h <;> simp [h] <;> omega

private theorem sib_lt_htN {l leaf : Nat} (hleafN : leaf < htN l) : leaf ^^^ 1 < htN l := by
  rw [xor_one_eq]
  have heven : htN l % 2 = 0 := by
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htN]
  split_ifs <;> omega

theorem evalWithAnswerFn_sibNodeM (h : Hash) (seed : BitVec 128) (l3Cache : MerkleTree)
    (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM seed)) (l tree leaf : Nat)
    (hleaf : leaf < 2 ^ htHeight l) (hleafN : leaf < htN l) (htree3 : l = 3 → tree = 0) (hl4 : l < D_LAYERS) :
    evalWithAnswerFn h (sibNodeM seed l3Cache l tree (leaf ^^^ 1)) =
      merkleNodeOf (evalWithAnswerFn h (leafM seed l tree (leaf ^^^ 1) none)).1 := by
  unfold sibNodeM
  by_cases hm : htMerged l = true
  · simp only [hm, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, sibLeafM_def]
  · have hlEq3 : l = 3 := eq_three_of_htMerged_false hl4 hm
    subst hlEq3
    have htree0 : tree = 0 := htree3 rfl
    subst htree0
    have hsibN := sib_lt_htN hleafN
    have hsibPow : leaf ^^^ 1 < 2 ^ htHeight 3 := by
      have : htN 3 ≤ 2 ^ htHeight 3 := by decide
      omega
    have hmf : htMerged 3 = false := rfl
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure, hl3, buildL3CacheM]
    rw [evalWithAnswerFn_buildTreeCacheM_leafAt h seed 3 0 (leaf ^^^ 1) (htHeight 3) 0
      (Nat.div_eq_of_lt hsibPow) hsibN]

/-- Height-0 sibling `auth[0]` returned by `treehashM` at height `≥ 1` is the leaf `tl ^^^ 1`. -/
theorem evalWithAnswerFn_treehashM_auth0 (h : Hash) (skSeed : BitVec 128) (layer tree tl : Nat)
    (vf : Nat → Nat) (hsv : validSaveV layer (some vf)) :
    ∀ height base, 1 ≤ height → tl / 2 ^ height = base → tl < htN layer →
      (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) height base)).2.1.getD 0 0 =
        merkleNodeOf (evalWithAnswerFn h (leafM skSeed layer tree (tl ^^^ 1) none)).1 := by
  intro height
  induction height with
  | zero => intro _ h1; omega
  | succ height ih =>
    intro base _ hdiv htlN
    have hcases : tl / 2 ^ height = 2 * base ∨ tl / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    cases height with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hcases
      have hsibN := sib_lt_htN htlN
      rcases hcases with hL | hR
      · have hmod : tl % 2 = 0 := by omega
        have hsib : 2 * base + 1 = tl ^^^ 1 := by rw [xor_one_eq, if_pos hmod]; omega
        have hstep : (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 1 base)).2.1 =
            (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 0 (2 * base))).2.1 ++
            [merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 0 (2 * base + 1))).1] := by
          conv_lhs => unfold treehashM
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
            pow_zero, Nat.div_one, hL, ↓reduceIte]
        have hnil : (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 0 (2 * base))).2.1 = [] := by
          unfold treehashM; split_ifs <;> simp [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hleaf := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv 0 (2 * base + 1)).1
        rw [hstep, hnil, List.nil_append, List.getD_cons_zero, hleaf, hsib]
        unfold treehashM; simp only [hsibN, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      · have hmod : tl % 2 ≠ 0 := by omega
        have hsib : 2 * base = tl ^^^ 1 := by rw [xor_one_eq, if_neg hmod]; omega
        have hstep : (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 1 base)).2.1 =
            (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 0 (2 * base + 1))).2.1 ++
            [merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 0 (2 * base))).1] := by
          conv_lhs => unfold treehashM
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
            pow_zero, Nat.div_one, hR, show ¬(2 * base + 1 = 2 * base) by omega, ↓reduceIte]
        have hnil : (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) 0 (2 * base + 1))).2.1 = [] := by
          unfold treehashM; split_ifs <;> simp [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        have hleaf := (evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv 0 (2 * base)).1
        rw [hstep, hnil, List.nil_append, List.getD_cons_zero, hleaf, hsib]
        unfold treehashM; simp only [hsibN, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    | succ h' =>
      have h1 : 1 ≤ h' + 1 := by omega
      rcases hcases with hL | hR
      · have hlen := ((evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv (h' + 1)
            (2 * base)).2 tl vf rfl rfl hL htlN).2.1
        have hstep : (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (h' + 2) base)).2.1 =
            (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (h' + 1) (2 * base))).2.1 ++
            [merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (h' + 1) (2 * base + 1))).1] := by
          conv_lhs => unfold treehashM
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hL, ↓reduceIte]
        rw [hstep, getD_append_left _ _ 0 0 (by rw [hlen]; omega)]
        exact ih (2 * base) h1 hL htlN
      · have hlen := ((evalWithAnswerFn_treehashM_spec h skSeed layer tree (some tl) (some vf) hsv (h' + 1)
            (2 * base + 1)).2 tl vf rfl rfl hR htlN).2.1
        have hstep : (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (h' + 2) base)).2.1 =
            (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (h' + 1) (2 * base + 1))).2.1 ++
            [merkleNodeOf (evalWithAnswerFn h (treehashM skSeed layer tree (some tl) (some vf) (h' + 1) (2 * base))).1] := by
          conv_lhs => unfold treehashM
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hR,
            show ¬(2 * base + 1 = 2 * base) by omega, ↓reduceIte]
        rw [hstep, getD_append_left _ _ 0 0 (by rw [hlen]; omega)]
        exact ih (2 * base + 1) h1 hR htlN

theorem evalWithAnswerFn_htLayerSignM_auth0 (h : Hash) (seed : BitVec 128) (l3Cache : MerkleTree)
    (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM seed)) (l tree leaf : Nat)
    (vf : Nat → Nat) (hsv : validSaveV l (some vf)) (hl2 : 2 ≤ htHeight l)
    (hleaf : leaf < 2 ^ htHeight l) (hleafN : leaf < htN l) (htree3 : l = 3 → tree = 0) (hl4 : l < D_LAYERS) :
    (evalWithAnswerFn h (htLayerSignM seed l3Cache l tree leaf vf)).2.1.getD 0 0 =
      merkleNodeOf (evalWithAnswerFn h (leafM seed l tree (leaf ^^^ 1) none)).1 := by
  unfold htLayerSignM
  by_cases hm : htMerged l = true
  · simp only [hm, ↓reduceIte]
    have hpow : 2 ^ htHeight l = 2 ^ (htHeight l - 1) * 2 := by
      rw [← pow_succ, show htHeight l - 1 + 1 = htHeight l by omega]
    have hlt2 : leaf / 2 ^ (htHeight l - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [Nat.mul_comm, ← hpow]; exact hleaf)
    have hdiv : leaf / 2 ^ (htHeight l - 1) = 0 ∨ leaf / 2 ^ (htHeight l - 1) = 1 := by
      generalize leaf / 2 ^ (htHeight l - 1) = q at hlt2 ⊢; omega
    rcases hdiv with h0 | h1
    · have hstep : (evalWithAnswerFn h (treeTopM seed l tree (some leaf) (some vf))).2.1 =
          (evalWithAnswerFn h (treehashM seed l tree (some leaf) (some vf) (htHeight l - 1) 0)).2.1 ++
          [merkleNodeOf (evalWithAnswerFn h (treehashM seed l tree (some leaf) (some vf) (htHeight l - 1) 1)).1] := by
        unfold treeTopM; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, h0, ↓reduceIte]
      have hlen := ((evalWithAnswerFn_treehashM_spec h seed l tree (some leaf) (some vf) hsv
        (htHeight l - 1) 0).2 leaf vf rfl rfl h0 hleafN).2.1
      rw [hstep, getD_append_left _ _ 0 0 (by rw [hlen]; omega)]
      exact evalWithAnswerFn_treehashM_auth0 h seed l tree leaf vf hsv (htHeight l - 1) 0 (by omega) h0 hleafN
    · have hstep : (evalWithAnswerFn h (treeTopM seed l tree (some leaf) (some vf))).2.1 =
          (evalWithAnswerFn h (treehashM seed l tree (some leaf) (some vf) (htHeight l - 1) 1)).2.1 ++
          [merkleNodeOf (evalWithAnswerFn h (treehashM seed l tree (some leaf) (some vf) (htHeight l - 1) 0)).1] := by
        unfold treeTopM; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, show leaf / 2 ^ (htHeight l - 1) ≠ 0 by omega, ↓reduceIte]
      have hlen := ((evalWithAnswerFn_treehashM_spec h seed l tree (some leaf) (some vf) hsv
        (htHeight l - 1) 1).2 leaf vf rfl rfl h1 hleafN).2.1
      rw [hstep, getD_append_left _ _ 0 0 (by rw [hlen]; omega)]
      exact evalWithAnswerFn_treehashM_auth0 h seed l tree leaf vf hsv (htHeight l - 1) 1 (by omega) h1 hleafN
  · have hlEq3 : l = 3 := eq_three_of_htMerged_false hl4 hm
    subst hlEq3
    have htree0 : tree = 0 := htree3 rfl
    subst htree0
    have hmf : htMerged 3 = false := rfl
    simp only [hmf, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hl3, buildL3CacheM]
    have hdiv : leaf / 2 ^ htHeight 3 = 0 := Nat.div_eq_of_lt hleaf
    rw [evalWithAnswerFn_buildTreeCacheM_authPath h seed 3 0 leaf vf hsv (htHeight 3) 0 hdiv hleafN]
    exact evalWithAnswerFn_treehashM_auth0 h seed 3 0 leaf vf hsv (htHeight 3) 0 (by decide) hdiv hleafN

private theorem length_htAuthStrip (l : Nat) (xs : List Node) : (htAuthStrip l xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons a0 rest =>
    unfold htAuthStrip; dsimp only
    split_ifs
    · cases hdrop : rest.drop 7 with
      | nil =>
        have hle : rest.length ≤ 7 := List.drop_eq_nil_iff.mp hdrop
        simp only [List.length_cons, List.length_append, List.length_take, List.length_nil]
        omega
      | cons a8 tail =>
        have hlen := congrArg List.length (List.take_append_drop 7 rest)
        rw [hdrop, List.length_append, List.length_cons] at hlen
        simp only [List.length_cons, List.length_append, List.length_take] at hlen ⊢
        omega
    · rfl

private theorem getD_htAuthStrip (l : Nat) (xs : List Node) (j : Nat) (hlen : xs.length = htHeight l) :
    (htAuthStrip l xs).getD j 0 =
      if j = 0 then auth0Strip l (xs.getD 0 0)
      else if l = 3 ∧ j = 8 then auth38Strip (xs.getD 8 0)
      else xs.getD j 0 := by
  cases xs with
  | nil =>
    have : 0 < htHeight l := by match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htHeight]
    simp at hlen; omega
  | cons a0 rest =>
    unfold htAuthStrip; dsimp only
    by_cases hl3 : l = 3
    · subst hl3
      rw [if_pos rfl]
      have hrestLen : rest.length = 8 := by simp [htHeight] at hlen; omega
      have hdrop : rest.drop 7 = [rest[7]'(by omega)] := by
        apply List.ext_getElem (by simp [hrestLen])
        intro i hi1 hi2
        simp [show i = 0 by simp at hi2; omega]
      rw [hdrop]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte, true_and]
        by_cases hj7 : j' < 7
        · rw [if_neg (by omega), getD_append_left _ _ j' 0 (by simp [List.length_take, hrestLen]; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj7]
        · by_cases hj7eq : j' = 7
          · subst hj7eq
            rw [if_pos rfl, getD_append_right _ _ 7 0 (by simp [List.length_take, hrestLen])]
            simp [List.length_take, hrestLen, List.getD_eq_getElem?_getD]
          · rw [if_neg (by omega), getD_append_right _ _ j' 0 (by simp [List.length_take, hrestLen]; omega)]
            simp [List.length_take, hrestLen, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp; omega : [auth38Strip (rest[7]'(by omega))].length ≤ j' - 7),
              List.getElem?_eq_none (by omega : rest.length ≤ j')]
    · rw [if_neg hl3]
      cases j with
      | zero => simp
      | succ j' => simp [hl3]

private theorem merkleCarryLayer_htAuthBase_add (l j : Nat) (hl : l < D_LAYERS) (hj : j < htHeight l) :
    merkleCarryLayer (htAuthBase l + j) = if j = 0 then some l else none := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (simp only [htHeight, htAuthBase] at hj ⊢;
     by_cases hj0 : j = 0
     · subst hj0; rfl
     · rw [if_neg hj0]; unfold merkleCarryLayer; split <;> first | rfl | omega)

private theorem htAuthBase_add_eq_40 (l j : Nat) (hl : l < D_LAYERS) (hj : j < htHeight l) :
    htAuthBase l + j = HMSG_CARRY_SLOT ↔ l = 3 ∧ j = 8 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [htAuthBase, htHeight, HMSG_CARRY_SLOT] at hj ⊢
  · exact ⟨fun h' => by omega, fun ⟨h1, _⟩ => by omega⟩
  · exact ⟨fun h' => by omega, fun ⟨h1, _⟩ => by omega⟩
  · exact ⟨fun h' => by omega, fun ⟨h1, _⟩ => by omega⟩
  · exact ⟨fun h' => ⟨trivial, by omega⟩, fun ⟨_, h2⟩ => by omega⟩

/-- Bound on the remaining position bits before HT layer `D_LAYERS - rem` (`pos < 416·2^28`). -/
private def remPosBound : Nat → Nat
  | 0 => 1
  | 1 => 418
  | 2 => 418 * 2 ^ 10
  | 3 => 418 * 2 ^ 19
  | _ => 418 * 2 ^ 28

/-- Layer-`l` agreement of a verifier-reconstructed `ParsedSig` (with `auth[3][8]` = `a38` unstripped)
    with the signer's accumulated HT lists `res = (s1s, oths, auths, ctrs)`. -/
def HtAgree (p : ParsedSig) (res : List Node × List Node × List Node × List Nat) (a38 : Node) (l : Nat) : Prop :=
  htStep1Of p l = res.1.getD l 0 ∧
  (∀ hl : l < D_LAYERS, p.ctrsHt ⟨l, hl⟩ = res.2.2.2.getD l 0) ∧
  htOthersOf p l = (List.range (htL l - 1)).map (fun i => res.2.1.getD (htOthBase l - 45 + i) 0) ∧
  htAuthOf p l =
    if l = 3 then (List.range 8).map (fun i => res.2.2.1.getD (htAuthBase 3 - 4 + i) 0) ++ [a38]
    else (List.range (htHeight l)).map (fun i => res.2.2.1.getD (htAuthBase l - 4 + i) 0)

private theorem htOthBase_ge (l : Nat) (hl : l < D_LAYERS) : 45 ≤ htOthBase l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem htAuthBase_ge (l : Nat) (hl : l < D_LAYERS) : 4 ≤ htAuthBase l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem slice_eq {xs ys : List Node} {b n : Nat} (hlen : ys.length = n)
    (h : ∀ i < n, xs.getD (b + i) 0 = ys.getD i 0) :
    (List.range n).map (fun i => xs.getD (b + i) 0) = ys := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < n := by simpa using h1
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

/-- Hypertree signing/verification invariant with upfront `l3Cache` and `auth[3][8]` carry. -/
theorem signHtLoop_spec (h : Hash) (seed : BitVec 128) (l3Cache : MerkleTree)
    (hl3 : l3Cache = evalWithAnswerFn h (buildL3CacheM seed))
    (topRoot : BitVec 256)
    (htop : topRoot = (evalWithAnswerFn h (treehashM seed 3 0 none none (htHeight 3) 0)).1) :
    ∀ rem remPos (cur : Node × Node) (as1 aoth aauth : List Node) (actr : List Nat) res,
      rem ≤ D_LAYERS → remPos < remPosBound rem →
      as1.length = D_LAYERS - rem →
      aoth.length = htOthBase (D_LAYERS - rem) - 45 →
      aauth.length = htAuthBase (D_LAYERS - rem) - 4 →
      actr.length = D_LAYERS - rem →
      evalWithAnswerFn h (signHtLoop seed l3Cache rem remPos cur as1 aoth aauth actr) = some res →
      let leaf3 := if rem = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem))
      let a38 := if leaf3 < 256 then l3Cache.rightChild else l3Cache.leftChild
      (∀ i < as1.length, res.1.getD i 0 = as1.getD i 0) ∧
      (∀ i < aoth.length, res.2.1.getD i 0 = aoth.getD i 0) ∧
      (∀ i < aauth.length, res.2.2.1.getD i 0 = aauth.getD i 0) ∧
      (∀ i < actr.length, res.2.2.2.getD i 0 = actr.reverse.getD i 0) ∧
      res.1.length = D_LAYERS ∧ res.2.1.length = 80 ∧ res.2.2.1.length = 37 ∧
      res.2.2.2.length = D_LAYERS ∧
      ((∀ i < as1.length, InStep1 (as1.getD i 0)) → ∀ i < D_LAYERS, InStep1 (res.1.getD i 0)) ∧
      ((∀ i < aoth.length, InChain (aoth.getD i 0)) → ∀ i < 80, InChain (res.2.1.getD i 0)) ∧
      ((∀ i < aauth.length, InMerkleSlot (4 + i) (aauth.getD i 0)) →
        ∀ i < 37, InMerkleSlot (4 + i) (res.2.2.1.getD i 0)) ∧
      ((∀ i < actr.length, actr.reverse.getD i 0 < htMaxCtr i) →
        ∀ i < D_LAYERS, res.2.2.2.getD i 0 < htMaxCtr i) ∧
      (0 < rem → res.2.2.1.getD 36 0 = auth38Strip a38) ∧
      (∀ p : ParsedSig, (∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → HtAgree p res a38 l) → 0 < rem →
        evalWithAnswerFn h (verifyHtLoop p rem remPos cur) = some topRoot) := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur as1 aoth aauth actr res _ _ hl1 hlo hla hlc hEq
    simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq] at hEq
    subst hEq
    simp only [Nat.sub_zero] at hl1 hlo hla hlc
    have hlo' : aoth.length = 80 := by rw [hlo]; decide
    have hla' : aauth.length = 37 := by rw [hla]; decide
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hl1, hlo', hla',
      by simp [hlc], fun hacc i hi => hacc i (by omega), fun hacc i hi => hacc i (by omega),
      fun hacc i hi => hacc i (by omega),
      fun hacc i hi => hacc i (by unfold D_LAYERS at hi hlc; omega),
      fun h0 => absurd h0 (by omega), fun p _ h0 => absurd h0 (by omega)⟩
  | succ rem ih =>
    intro remPos cur as1 aoth aauth actr res hrem hposB hl1 hlo hla hlc hEq
    unfold signHtLoop at hEq
    rw [evalWithAnswerFn_bind] at hEq
    set l := D_LAYERS - (rem + 1) with hldef
    set hl := htHeight l
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hlLt : l < D_LAYERS := by rw [hldef]; unfold D_LAYERS at *; omega
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    have hh1 : 1 ≤ hl := by
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [hl, l, htHeight, D_LAYERS]
    have hleafPow : leaf < 2 ^ hl := Nat.mod_lt _ (by positivity)
    have hleafN : leaf < htN l := by
      rcases hcases with rfl | rfl | rfl | rfl
      · have hpb : remPos < 418 := by simpa [remPosBound] using hposB
        have : leaf = remPos := Nat.mod_eq_of_lt (by simp [hl, l, htHeight, D_LAYERS]; omega)
        rw [this]; simpa [l, htN, D_LAYERS] using hpb
      all_goals (simpa [l, htN, hl, htHeight, D_LAYERS] using hleafPow)
    have htreeB : tree < remPosBound rem := by
      have hle : remPosBound (rem + 1) ≤ 2 ^ hl * remPosBound rem := by
        rcases hcases with rfl | rfl | rfl | rfl <;>
          (simp only [remPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hposB hle)
    have htree3 : l = 3 → tree = 0 := by
      intro hl3
      have hr0 : rem = 0 := by rw [hldef] at hl3; unfold D_LAYERS at hl3; omega
      have hb := htreeB; rw [hr0] at hb; simpa [remPosBound] using hb
    have hh2 : 2 ≤ hl := by
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [hl, l, htHeight, D_LAYERS]
    have hsibEq := evalWithAnswerFn_sibNodeM h seed l3Cache hl3 l tree leaf hleafPow hleafN htree3 hlLt
    rw [hsibEq] at hEq
    set sibAns := evalWithAnswerFn h (leafM seed l tree (leaf ^^^ 1) none) with hsibDef
    set targetCarry := auth0Carry l (merkleNodeOf sibAns.1) with htcDef
    dsimp only at hEq
    rw [evalWithAnswerFn_bind] at hEq
    cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsTarget l targetCarry) (htMaxCtr l) 0) with
    | none => rw [hs] at hEq; simp at hEq
    | some pW =>
      rw [hs] at hEq
      rcases pW with ⟨ctrL, vHt⟩
      obtain ⟨_, hctrLt, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctrL vHt hs
      dsimp only at hEq
      rw [evalWithAnswerFn_bind] at hEq
      have hvx := decodeHWotsTarget_validX hdecW
      set vf : Nat → Nat := htVf vHt
      have hsv : validSaveV l (some vf) := htVf_validSaveV hvx.1
      have hlay := evalWithAnswerFn_htLayerSignM_spec h seed l3Cache hl3 l tree leaf vf hsv hh1 hleafPow hleafN htree3 hlLt
      have hauth0Eq := evalWithAnswerFn_htLayerSignM_auth0 h seed l3Cache hl3 l tree leaf vf hsv hh2 hleafPow hleafN htree3 hlLt
      generalize hlayEq : evalWithAnswerFn h (htLayerSignM seed l3Cache l tree leaf vf) = lay at hEq hlay hauth0Eq
      rcases lay with ⟨next, authL, chainsL⟩
      obtain ⟨hlenCh, hlenAuth, hrngCh, hrngCh1, hrngAu, hverM, hverT⟩ := hlay
      dsimp only at hlenCh hlenAuth hrngCh hrngCh1 hrngAu hverM hverT hEq hauth0Eq
      have hi1 : step1Idx l vHt < htL l := step1Idx_lt l vHt
      have hLpos := htL_pos l
      have hsucc : l + 1 = D_LAYERS - rem := by rw [hldef]; unfold D_LAYERS at *; omega
      have hl1' : (as1 ++ [chainsL.getD (step1Idx l vHt) 0]).length = D_LAYERS - rem := by
        simp only [List.length_append, List.length_singleton, hl1]; unfold D_LAYERS at *; omega
      have hlo' : (aoth ++ removeAt (step1Idx l vHt) chainsL).length = htOthBase (D_LAYERS - rem) - 45 := by
        rw [List.length_append, length_removeAt (by omega), hlo, hlenCh, ← hsucc,
          ← htOthBase_step l hlLt]
        have := htOthBase_ge l hlLt
        omega
      have hla' : (aauth ++ htAuthStrip l authL).length = htAuthBase (D_LAYERS - rem) - 4 := by
        rw [List.length_append, length_htAuthStrip, hla, hlenAuth, ← hsucc, ← htAuthBase_step l hlLt]
        have := htAuthBase_ge l hlLt
        omega
      have hlc' : (ctrL :: actr).length = D_LAYERS - rem := by
        simp only [List.length_cons, hlc]; unfold D_LAYERS at *; omega
      obtain ⟨hp1, hpo, hpa, hpc, hL1, hLo, hLa, hLc, hR1, hRo, hRa, hRc, ha38_ih, hver⟩ :=
        ih tree next (as1 ++ [chainsL.getD (step1Idx l vHt) 0]) (aoth ++ removeAt (step1Idx l vHt) chainsL)
          (aauth ++ htAuthStrip l authL) (ctrL :: actr) res (by omega) htreeB hl1' hlo' hla' hlc' hEq
      have hleaf3Eq : 0 < rem →
          (if rem = 0 then 0 else tree / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem))) =
          (if rem + 1 = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - (rem + 1)))) := by
        intro hremPos
        rw [if_neg (by omega), if_neg (by omega)]
        rcases hcases with rfl | rfl | rfl | rfl
        · omega
        · simp [tree, hl, l, D_LAYERS, htHeight, htBitOffset]
        · simp [tree, hl, l, D_LAYERS, htHeight, htBitOffset, Nat.div_div_eq_div_mul]
        · simp [tree, hl, l, D_LAYERS, htHeight, htBitOffset, Nat.div_div_eq_div_mul]
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, hL1, hLo, hLa, hLc,
        fun hacc => hR1 (fun i hi => ?_), fun hacc => hRo (fun i hi => ?_), fun hacc => hRa (fun i hi => ?_),
        fun hacc => hRc (fun i hi => ?_), fun _ => ?_, fun p hagree _ => ?_⟩
      · rw [hp1 i (by simp; omega), getD_append_left _ _ i 0 hi]
      · rw [hpo i (by simp only [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · rw [hpa i (by simp only [List.length_append]; omega), getD_append_left _ _ i 0 hi]
      · rw [hpc i (by simp; omega), List.reverse_cons, getD_append_left _ _ i 0 (by simpa using hi)]
      · by_cases hia : i < as1.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · simp only [List.length_append, List.length_singleton] at hi
          rw [getD_append_right _ _ i 0 (by omega), show i - as1.length = 0 by omega, List.getD_cons_zero]
          exact hrngCh1 _ hi1
      · by_cases hia : i < aoth.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · have hlenR := length_removeAt (i := step1Idx l vHt) (xs := chainsL) (by omega)
          rw [List.length_append, hlenR] at hi
          rw [getD_append_right _ _ i 0 (by omega), getD_removeAt (by omega)]
          split_ifs with hji
          · exact hrngCh _ (by omega) (htVf_ne_of_ne_step1Idx hvx.2 (by omega) (by omega))
          · exact hrngCh _ (by omega) (htVf_ne_of_ne_step1Idx hvx.2 (by omega) (by omega))
      · by_cases hia : i < aauth.length
        · rw [getD_append_left _ _ i 0 hia]; exact hacc i hia
        · rw [List.length_append, length_htAuthStrip] at hi
          rw [getD_append_right _ _ i 0 (by omega), getD_htAuthStrip l authL _ hlenAuth]
          have hjlt : i - aauth.length < htHeight l := by omega
          have hslotEq : 4 + i = htAuthBase l + (i - aauth.length) := by
            have := htAuthBase_ge l hlLt; omega
          rw [hslotEq]
          have hcl := merkleCarryLayer_htAuthBase_add l (i - aauth.length) hlLt hjlt
          unfold InMerkleSlot; rw [hcl]
          by_cases hj0 : i - aauth.length = 0
          · simp only [hj0, ↓reduceIte]
            exact inCarried_auth0Strip (hrngAu 0 (by omega))
          · simp only [hj0, ↓reduceIte]
            by_cases h38 : l = 3 ∧ i - aauth.length = 8
            · rw [if_pos ((htAuthBase_add_eq_40 l (i - aauth.length) hlLt hjlt).mpr h38), if_pos h38]
              exact inHMsgCarried_auth38Strip (hrngAu 8 (by rw [hlenAuth, h38.1]; decide))
            · rw [if_neg (fun h => h38 ((htAuthBase_add_eq_40 l (i - aauth.length) hlLt hjlt).mp h)), if_neg h38]
              exact hrngAu _ (by omega)
      · rw [List.reverse_cons]
        by_cases hia : i < actr.length
        · rw [getD_append_left _ _ i 0 (by simpa using hia)]; exact hacc i hia
        · rw [getD_append_right _ _ i 0 (by simp; omega)]
          simp only [List.length_cons] at hi
          have hiEq : i = l := by rw [hlc] at hia hi; unfold D_LAYERS at *; omega
          rw [show i - actr.reverse.length = 0 by simp; omega, List.getD_cons_zero, hiEq]
          omega
      · -- `res.2.2.1.getD 36 0 = auth38Strip a38`
        by_cases hr0 : rem = 0
        · subst hr0
          have hlEq3 : l = 3 := rfl
          have htree0 : tree = 0 := htree3 rfl
          have hla28 : aauth.length = 28 := by rw [hla]; decide
          have hleafEq : remPos = leaf := by
            have hpb : remPos < 418 := by simpa [remPosBound] using hposB
            exact (Nat.mod_eq_of_lt (by simp [hl, l, htHeight, D_LAYERS]; omega)).symm
          have hlf3 : (if (0 + 1 : Nat) = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - (0 + 1)))) = leaf := by
            simp [D_LAYERS, htBitOffset, hleafEq]
          rw [hlf3]
          have hget36 := hpa 36 (by rw [List.length_append, length_htAuthStrip, hla28, hlenAuth]; simp [l, D_LAYERS, htHeight])
          rw [hget36, getD_append_right _ _ 36 0 (by omega), hla28, show 36 - 28 = 8 by decide,
            getD_htAuthStrip l authL 8 hlenAuth, if_neg (by decide), if_pos ⟨hlEq3, rfl⟩]
          have hauthL3 : authL = l3Cache.authPath (htHeight 3) leaf := by
            have h1 := congrArg (fun x => x.2.1) hlayEq
            have hmf3 : htMerged 3 = false := rfl
            simp only [hlEq3, htLayerSignM, hmf3, Bool.false_eq_true, ↓reduceIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h1
            exact h1.symm
          rw [hauthL3, hl3, (evalWithAnswerFn_buildL3CacheM_auth8 h seed (by simpa [l, D_LAYERS] using hleafN)).1, ← hl3]
        · have hremPos : 0 < rem := by omega
          rw [← hleaf3Eq hremPos]
          exact ha38_ih hremPos
      · -- verification of layer `l`
        simp only [verifyHtLoop]
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        obtain ⟨hs1, hct, hoth, hau⟩ := hagree l (by omega) hlLt
        have hctrEq : p.ctrsHt ⟨l, hlLt⟩ = ctrL := by
          rw [hct hlLt, hpc l (by simp; omega), List.reverse_cons,
            getD_append_right _ _ l 0 (by simp; omega)]
          simp [hlc, hldef]
        have hdec' : decodeHWotsCarry l (h (wireHWots l tree leaf (p.ctrsHt ⟨l, hlLt⟩) cur.1 cur.2)) =
            some (vHt, targetCarry) := by
          rw [hctrEq]; exact (decodeHWotsTarget_some_iff l targetCarry _ vHt).mp hdecW
        rw [hdec']
        dsimp only
        have hs1' : htStep1Of p l = chainsL.getD (step1Idx l vHt) 0 := by
          rw [hs1, hp1 l (by simp; omega), getD_append_right _ _ l 0 (by omega),
            show l - as1.length = 0 by omega, List.getD_cons_zero]
        have hoth' : htOthersOf p l = removeAt (step1Idx l vHt) chainsL := by
          rw [hoth]
          apply slice_eq (by rw [length_removeAt (by omega), hlenCh])
          intro i hi
          rw [hpo _ (by rw [List.length_append, length_removeAt (by omega)]; omega),
            getD_append_right _ _ _ 0 (by omega)]
          congr 1; omega
        by_cases hm : htMerged l = true
        · have hne3 : l ≠ 3 := by unfold htMerged at hm; have := of_decide_eq_true hm; omega
          have hau' : htAuthOf p l = htAuthStrip l authL := by
            rw [hau, if_neg hne3]
            apply slice_eq (by rw [length_htAuthStrip, hlenAuth])
            intro i hi
            rw [hpa _ (by rw [List.length_append, length_htAuthStrip]; omega),
              getD_append_right _ _ _ 0 (by omega)]
            congr 1; omega
          have hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) targetCarry = some (authL.getD 0 0) := by
            rw [hau', getD_htAuthStrip l authL 0 hlenAuth, if_pos rfl, htcDef, ← hauth0Eq]
            exact auth0Reconstruct_strip (hrngAu 0 (by omega))
          have hfull : authL.getD 0 0 :: (htAuthOf p l).tail = authL := by
            rw [hau']
            cases authL with
            | nil => simp at hlenAuth; omega
            | cons a0 rest => simp [htAuthStrip, hne3]
          rw [hrec]; dsimp only
          rw [hs1', hoth', reconstructWotsChains_split hlenCh, evalWithAnswerFn_bind, hfull, if_pos hm]
          simp only [evalWithAnswerFn_bind]
          rw [hverM hm]
          have hlt3 : l < 3 := by unfold htMerged at hm; exact of_decide_eq_true hm
          have hrem0 : 0 < rem := by rw [hldef] at hlt3; unfold D_LAYERS at hlt3; omega
          have hagree' : ∀ l', D_LAYERS - rem ≤ l' → l' < D_LAYERS →
              HtAgree p res (if (if rem = 0 then 0 else tree / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - rem))) < 256
                then l3Cache.rightChild else l3Cache.leftChild) l' := by
            intro l' h1 h2; rw [hleaf3Eq hrem0]; exact hagree l' (by omega) h2
          exact hver p hagree' hrem0
        · have hmf : htMerged l = false := by simpa using hm
          have hlEq3 : l = 3 := eq_three_of_htMerged_false hlLt hm
          have hrem0 : rem = 0 := by rw [hldef] at hlEq3; unfold D_LAYERS at hlEq3; omega
          have htree0 : tree = 0 := htree3 hlEq3
          have hleafEq : remPos = leaf := by
            have hpb : remPos < 418 := by rw [hrem0] at hposB; simpa [remPosBound] using hposB
            exact (Nat.mod_eq_of_lt (by simp [hl, hlEq3, htHeight]; omega)).symm
          have hlf3 : (if rem + 1 = 0 then 0 else remPos / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - (rem + 1)))) = leaf := by
            rw [hrem0]; simp [D_LAYERS, htBitOffset, hleafEq]
          have hauthL3 : authL = l3Cache.authPath (htHeight 3) leaf := by
            have h1 := congrArg (fun x => x.2.1) hlayEq
            have hmf3 : htMerged 3 = false := rfl
            simp only [hlEq3, htLayerSignM, hmf3, Bool.false_eq_true, ↓reduceIte,
              evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h1
            exact h1.symm
          have hau8 : authL.getD 8 0 = (if leaf < 256 then l3Cache.rightChild else l3Cache.leftChild) := by
            rw [hauthL3, hl3, (evalWithAnswerFn_buildL3CacheM_auth8 h seed (by simpa [hlEq3] using hleafN)).1, ← hl3]
          have hau' : htAuthOf p l = auth0Strip l (authL.getD 0 0) :: authL.tail := by
            rw [hau, if_pos hlEq3, hlf3, ← hau8]
            have hlen9 : authL.length = 9 := by rw [hlenAuth, hlEq3]; rfl
            apply List.ext_getElem
            · simp [hlen9]
            · intro i hi1 hi2
              have hi9 : i < 9 := by simpa [hlen9] using hi2
              by_cases hi8 : i < 8
              · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
                have hpa' := hpa (htAuthBase 3 - 4 + i) (by rw [List.length_append, length_htAuthStrip, hla, ← hlEq3, hlenAuth]; simp [hlEq3, htHeight]; omega)
                rw [hpa', getD_append_right _ _ _ 0 (by rw [hla, ← hlEq3]; omega),
                  show htAuthBase 3 - 4 + i - aauth.length = i by rw [hla, ← hlEq3]; omega,
                  getD_htAuthStrip l authL i hlenAuth]
                cases i with
                | zero => simp
                | succ i' =>
                  rw [if_neg (by omega), if_neg (by omega)]
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i' + 1 < authL.length)]
              · have hiEq8 : i = 8 := by omega
                subst hiEq8
                rw [List.getElem_append_right (by simp)]
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 8 < authL.length)]
          have hrec : auth0Reconstruct l ((htAuthOf p l).getD 0 0) targetCarry = some (authL.getD 0 0) := by
            rw [hau', List.getD_cons_zero, htcDef, ← hauth0Eq]
            exact auth0Reconstruct_strip (hrngAu 0 (by omega))
          have hfull : authL.getD 0 0 :: (htAuthOf p l).tail = authL := by
            rw [hau']
            cases authL with
            | nil => simp at hlenAuth; omega
            | cons a0 rest => rfl
          rw [hrec]; dsimp only
          rw [hs1', hoth', reconstructWotsChains_split hlenCh, evalWithAnswerFn_bind, hfull,
            if_neg (by rw [hmf]; decide)]
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
          rw [hverT hmf, htop, hlEq3, htree0]

/-- A successful path-rejection loop returns an accepted trial `R_j` with its forest and HT results. -/
theorem evalWithAnswerFn_signTryLoop_some (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) :
    ∀ fuel i res, evalWithAnswerFn h (signTryLoop skSeed r0 msg l3Cache fuel i) = some res →
      ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
        res.2.1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).2 ∧
        evalWithAnswerFn h (signHtLoop skSeed l3Cache D_LAYERS gd.pos.toNat
          (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = some res.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro i res heq; simp [signTryLoop] at heq
  | succ fuel ih =>
    intro i res heq
    unfold signTryLoop at heq
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    cases hd : decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 i) msg)) with
    | none => rw [hd] at heq; exact ih (i + 1) res heq
    | some gd =>
      rw [hd] at heq
      rw [evalWithAnswerFn_bind] at heq
      generalize hbf : evalWithAnswerFn h (bgsSignFtsM skSeed gd) = bf at heq ⊢
      rcases bf with ⟨children, fts⟩
      dsimp only at heq ⊢
      rw [evalWithAnswerFn_bind] at heq
      cases hht : evalWithAnswerFn h (signHtLoop skSeed l3Cache D_LAYERS gd.pos.toNat children [] [] [] []) with
      | none => rw [hht] at heq; exact ih (i + 1) res heq
      | some r =>
        rw [hht] at heq
        simp only [evalWithAnswerFn_pure, Option.some.injEq] at heq
        subst heq
        exact ⟨i, gd, rfl, hd, by rw [hbf], by rw [hbf]; exact hht⟩

/-! ### Memoized path rejection — determinism, equivalence with `signIdealPlain`, query sublist -/

def sumRight {α β : Type} : Sum α β → Option β
  | Sum.inl _ => none
  | Sum.inr b => some b

theorem signHtLoopE_map (skSeed : BitVec 128) (l3Cache : MerkleTree) :
    ∀ rem remPos cur s1s oths auths ctrs,
      sumRight <$> signHtLoopE skSeed l3Cache rem remPos cur s1s oths auths ctrs =
        signHtLoop skSeed l3Cache rem remPos cur s1s oths auths ctrs := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [signHtLoopE, signHtLoop, sumRight]
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs
    unfold signHtLoopE signHtLoop
    simp only [map_bind]
    congr 1; funext sibNd
    congr 1; funext found
    rcases found with _ | ⟨ctrL, vHt⟩
    · simp [sumRight]
    · simp only [map_bind]
      congr 1; funext x
      rcases x with ⟨next, authL, chainsL⟩
      exact ih _ _ _ _ _ _

def canonCur (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Node × Node :=
  if l = 0 then canonForestChildren h skSeed pos
  else canonTreeChildren h skSeed (l - 1) (pos / 2 ^ htBitOffset l)

def canonAuth0 (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Node :=
  merkleNodeOf (evalWithAnswerFn h (leafM skSeed l (htTree l pos) (htLeaf l pos ^^^ 1) none)).1

def canonCarry (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Nat :=
  auth0Carry l (canonAuth0 h skSeed l pos)

def canonSearchM (h : Hash) (skSeed : BitVec 128) (l pos : Nat) :
    OracleComp HashSpec (Option (Nat × WotsDigits)) :=
  searchLoop (fun c => wireHWots l (htTree l pos) (htLeaf l pos) c (canonCur h skSeed l pos).1
    (canonCur h skSeed l pos).2) (decodeHWotsTarget l (canonCarry h skSeed l pos)) (htMaxCtr l) 0

def layerFails (h : Hash) (skSeed : BitVec 128) (l pos : Nat) : Prop :=
  evalWithAnswerFn h (canonSearchM h skSeed l pos) = none

private theorem div_two_pow_add (n a b : Nat) : n / 2 ^ (a + b) = n / 2 ^ a / 2 ^ b := by
  rw [pow_add, Nat.div_div_eq_div_mul]

theorem htBitOffset_succ {l : Nat} (hl : l < D_LAYERS) : htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

theorem layerFails_congr (h : Hash) (skSeed : BitVec 128) {l pos pos' : Nat}
    (hx : pos / 2 ^ htBitOffset l = pos' / 2 ^ htBitOffset l) :
    layerFails h skSeed l pos ↔ layerFails h skSeed l pos' := by
  by_cases hl : l = 0
  · subst hl
    have hp : pos = pos' := by simpa [htBitOffset] using hx
    rw [hp]
  · have h1 : htTree l pos = htTree l pos' := by unfold htTree; rw [div_two_pow_add, div_two_pow_add, hx]
    have h2 : htLeaf l pos = htLeaf l pos' := by unfold htLeaf; rw [hx]
    have h3 : canonCur h skSeed l pos = canonCur h skSeed l pos' := by
      unfold canonCur; simp only [hl, ↓reduceIte, hx]
    have h4 : canonCarry h skSeed l pos = canonCarry h skSeed l pos' := by
      unfold canonCarry canonAuth0; rw [h1, h2]
    unfold layerFails canonSearchM; rw [h1, h2, h3, h4]

theorem evalWithAnswerFn_htLayerSignM_fst (h : Hash) (seed : BitVec 128) (l3Cache : MerkleTree)
    {l : Nat} (tree leaf : Nat) (vf : Nat → Nat) (hsv : validSaveV l (some vf))
    (hl3 : l < 3) (hleaf : leaf < 2 ^ htHeight l) :
    (evalWithAnswerFn h (htLayerSignM seed l3Cache l tree leaf vf)).1 = canonTreeChildren h seed l tree := by
  have hm : htMerged l = true := by unfold htMerged; exact decide_eq_true hl3
  have hN : htN l = 2 ^ htHeight l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  have h1 : 1 ≤ htHeight l := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  unfold htLayerSignM
  simp only [hm, ↓reduceIte]
  exact (evalWithAnswerFn_treeTopM_spec h seed l tree leaf vf hsv h1 hleaf (hN ▸ hleaf)).1

theorem evalWithAnswerFn_signHtLoopE_canon (h : Hash) (skSeed : BitVec 128) (l3Cache : MerkleTree)
    (hl3c : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed)) (pos : Nat) (hposLim : pos < POS_LIMIT) :
    ∀ rem remPos (cur : Node × Node) s1s oths auths ctrs, rem ≤ D_LAYERS →
      remPos = pos / 2 ^ htBitOffset (D_LAYERS - rem) →
      (0 < rem → cur = canonCur h skSeed (D_LAYERS - rem) pos) →
      match evalWithAnswerFn h (signHtLoopE skSeed l3Cache rem remPos cur s1s oths auths ctrs) with
      | Sum.inl l => D_LAYERS - rem ≤ l ∧ l < D_LAYERS ∧ layerFails h skSeed l pos
      | Sum.inr _ => ∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → ¬ layerFails h skSeed l pos := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur s1s oths auths ctrs _ _ _
    simp only [signHtLoopE, evalWithAnswerFn_pure]
    intro l h1 h2; omega
  | succ rem ih =>
    intro remPos cur s1s oths auths ctrs hrem hpos hcur
    have hl4 : D_LAYERS - (rem + 1) < D_LAYERS := by unfold D_LAYERS at *; omega
    have hcur' : cur = canonCur h skSeed (D_LAYERS - (rem + 1)) pos := hcur (by omega)
    have htree : remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = htTree (D_LAYERS - (rem + 1)) pos := by
      rw [hpos]; unfold htTree; rw [div_two_pow_add]
    have hleaf : remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) = htLeaf (D_LAYERS - (rem + 1)) pos := by
      rw [hpos]; rfl
    have hleafPow : remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) < 2 ^ htHeight (D_LAYERS - (rem + 1)) :=
      Nat.mod_lt _ (by positivity)
    have hleafN : remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) < htN (D_LAYERS - (rem + 1)) := by
      have hcases : D_LAYERS - (rem + 1) = 0 ∨ D_LAYERS - (rem + 1) = 1 ∨ D_LAYERS - (rem + 1) = 2 ∨
          D_LAYERS - (rem + 1) = 3 := by unfold D_LAYERS at hl4 ⊢; omega
      rcases hcases with h0 | h1 | h2 | h3
      · rw [h0] at hleafPow ⊢; exact hleafPow
      · rw [h1] at hleafPow ⊢; exact hleafPow
      · rw [h2] at hleafPow ⊢; exact hleafPow
      · rw [h3] at hpos ⊢; rw [hpos]
        unfold POS_LIMIT HT_INST at hposLim
        simp only [htBitOffset, htHeight, htN]; omega
    have htree3 : D_LAYERS - (rem + 1) = 3 → remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = 0 := by
      intro h3; rw [h3] at hpos ⊢; rw [hpos]
      unfold POS_LIMIT HT_INST at hposLim
      simp only [htBitOffset, htHeight]; omega
    unfold signHtLoopE
    rw [evalWithAnswerFn_bind,
      evalWithAnswerFn_sibNodeM h skSeed l3Cache hl3c _ _ _ hleafPow hleafN htree3 hl4,
      evalWithAnswerFn_bind]
    have hcarry : auth0Carry (D_LAYERS - (rem + 1)) (merkleNodeOf (evalWithAnswerFn h (leafM skSeed
        (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) ^^^ 1) none)).1) =
        canonCarry h skSeed (D_LAYERS - (rem + 1)) pos := by
      unfold canonCarry canonAuth0; rw [htree, hleaf]
    have hsearch : searchLoop (fun c => wireHWots (D_LAYERS - (rem + 1))
        (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) c cur.1 cur.2)
        (decodeHWotsTarget (D_LAYERS - (rem + 1)) (auth0Carry (D_LAYERS - (rem + 1)) (merkleNodeOf (evalWithAnswerFn h
          (leafM skSeed (D_LAYERS - (rem + 1)) (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
            (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)) ^^^ 1) none)).1)))
        (htMaxCtr (D_LAYERS - (rem + 1))) 0 =
        canonSearchM h skSeed (D_LAYERS - (rem + 1)) pos := by
      unfold canonSearchM; rw [hcarry, htree, hleaf, hcur']
    rw [hsearch]
    cases hf : evalWithAnswerFn h (canonSearchM h skSeed (D_LAYERS - (rem + 1)) pos) with
    | none =>
      simp only [evalWithAnswerFn_pure]
      exact ⟨le_rfl, hl4, hf⟩
    | some pW =>
      rcases pW with ⟨ctrL, vHt⟩
      simp only [evalWithAnswerFn_bind]
      have hsucc : D_LAYERS - (rem + 1) + 1 = D_LAYERS - rem := by unfold D_LAYERS at *; omega
      have hnextPos : remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)) = pos / 2 ^ htBitOffset (D_LAYERS - rem) := by
        rw [← hsucc, htBitOffset_succ hl4, div_two_pow_add, hpos]
      have hdecW : decodeHWotsTarget (D_LAYERS - (rem + 1)) (canonCarry h skSeed (D_LAYERS - (rem + 1)) pos)
          (h (wireHWots (D_LAYERS - (rem + 1)) (htTree (D_LAYERS - (rem + 1)) pos)
            (htLeaf (D_LAYERS - (rem + 1)) pos) ctrL (canonCur h skSeed (D_LAYERS - (rem + 1)) pos).1
            (canonCur h skSeed (D_LAYERS - (rem + 1)) pos).2)) = some vHt :=
        (evalWithAnswerFn_searchLoop_some h _ _ _ 0 ctrL vHt hf).2.2
      have hsv : validSaveV (D_LAYERS - (rem + 1)) (some (htVf vHt)) :=
        htVf_validSaveV (decodeHWotsTarget_valid hdecW)
      cases hlay : evalWithAnswerFn h (htLayerSignM skSeed l3Cache (D_LAYERS - (rem + 1))
        (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1))) (htVf vHt)) with
      | mk next restLay =>
      rcases restLay with ⟨authL, chainsL⟩
      have hfst : 0 < rem → next = canonCur h skSeed (D_LAYERS - rem) pos := by
        intro hr0
        have hl3 : D_LAYERS - (rem + 1) < 3 := by unfold D_LAYERS at *; omega
        have heq := evalWithAnswerFn_htLayerSignM_fst h skSeed l3Cache
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (htVf vHt) hsv hl3 hleafPow
        have h1 : next = canonTreeChildren h skSeed (D_LAYERS - (rem + 1))
            (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) := by
          rw [hlay] at heq; exact heq
        rw [h1, hnextPos]
        unfold canonCur
        rw [if_neg (by unfold D_LAYERS at *; omega), show D_LAYERS - rem - 1 = D_LAYERS - (rem + 1) by omega]
      have hih := ih (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) next
        (s1s ++ [chainsL.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
        (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) chainsL)
        (auths ++ htAuthStrip (D_LAYERS - (rem + 1)) authL) (ctrL :: ctrs)
        (by omega) hnextPos hfst
      cases hE : evalWithAnswerFn h (signHtLoopE skSeed l3Cache rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) next
          (s1s ++ [chainsL.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
          (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) chainsL)
          (auths ++ htAuthStrip (D_LAYERS - (rem + 1)) authL) (ctrL :: ctrs)) with
      | inl l =>
        rw [hE] at hih
        exact ⟨by omega, hih.2.1, hih.2.2⟩
      | inr r =>
        rw [hE] at hih
        intro l hl1 hl2 hfl
        by_cases hlEq : l = D_LAYERS - (rem + 1)
        · subst hlEq; rw [hfl] at hf; exact absurd hf (by simp)
        · exact hih l (by omega) hl2 hfl

theorem signHtLoopE_root_canon (h : Hash) (skSeed : BitVec 128) (l3Cache : MerkleTree)
    (hl3c : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed))
    (pos : Nat) (hposLim : pos < POS_LIMIT) (children : Node × Node)
    (hch : children = canonForestChildren h skSeed pos) :
    match evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS pos children [] [] [] []) with
    | Sum.inl l => l < D_LAYERS ∧ layerFails h skSeed l pos
    | Sum.inr _ => ∀ l, l < D_LAYERS → ¬ layerFails h skSeed l pos := by
  have hc := evalWithAnswerFn_signHtLoopE_canon h skSeed l3Cache hl3c pos hposLim D_LAYERS pos children [] [] [] [] le_rfl
    (by simp [htBitOffset]) (fun _ => by rw [hch]; simp [canonCur])
  cases hE : evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS pos children [] [] [] []) with
  | inl l => rw [hE] at hc; exact ⟨hc.2.1, hc.2.2⟩
  | inr r => rw [hE] at hc; exact fun l hl => hc l (Nat.zero_le _) hl

def MemoSound (h : Hash) (skSeed : BitVec 128) (m : MemoPR) : Prop :=
  ∀ pos, memoSkip m pos = true → ∃ l, l < D_LAYERS ∧ layerFails h skSeed l pos

theorem memoSound_empty (h : Hash) (skSeed : BitVec 128) : MemoSound h skSeed MemoPR.empty := by
  intro pos hp
  simp [memoSkip, MemoPR.empty] at hp

theorem memoSkip_memoAdd {m : MemoPR} {l pos pos' : Nat} (hp : memoSkip (memoAdd m l pos) pos' = true) :
    memoSkip m pos' = true ∨ memoIdx l pos' = memoIdx l pos := by
  unfold memoAdd at hp
  split_ifs at hp with h2 h3
  · subst h2
    unfold memoSkip at hp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hp ⊢
    tauto
  · subst h3
    unfold memoSkip at hp ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert] at hp ⊢
    tauto
  · exact Or.inl hp

theorem memoSound_add {h : Hash} {skSeed : BitVec 128} {m : MemoPR} (hm : MemoSound h skSeed m) {l pos : Nat}
    (hl : l < D_LAYERS) (hf : layerFails h skSeed l pos) : MemoSound h skSeed (memoAdd m l pos) := by
  intro pos' hp
  rcases memoSkip_memoAdd hp with hp' | hx
  · exact hm pos' hp'
  · exact ⟨l, hl, (layerFails_congr h skSeed hx).mpr hf⟩

private theorem signTryLoop_succ_eq (skSeed : BitVec 128) (r0 : RVal) (msg : Message) (l3Cache : MerkleTree)
    (fuel i : Nat) :
    signTryLoop skSeed r0 msg l3Cache (fuel + 1) i = (do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match decodeHMsgTarget (l3CarryFn l3Cache) ans with
      | none => signTryLoop skSeed r0 msg l3Cache fuel (i + 1)
      | some gd => do
          let (children, fts) ← bgsSignFtsM skSeed gd
          let htRes ← signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat children [] [] [] []
          match sumRight htRes with
          | none => signTryLoop skSeed r0 msg l3Cache fuel (i + 1)
          | some res => pure (some (rAt r0 i, fts, res))) := by
  rw [signTryLoop]
  apply congrArg (Bind.bind (hQuery (wireHMsg (rAt r0 i) msg)))
  funext ans
  cases decodeHMsgTarget (l3CarryFn l3Cache) ans with
  | none => rfl
  | some gd =>
    dsimp only
    apply congrArg (Bind.bind (bgsSignFtsM skSeed gd))
    funext x
    rcases x with ⟨children, fts⟩
    dsimp only
    rw [← signHtLoopE_map, bind_map_left]

theorem evalWithAnswerFn_signTryLoopMemo_eq (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) (hl3c : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed)) :
    ∀ fuel i m k, MemoSound h skSeed m →
      evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) = none ∨
      evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) =
        evalWithAnswerFn h (signTryLoop skSeed r0 msg l3Cache fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; exact Or.inr rfl
  | succ fuel ih =>
    intro i m k hm
    rw [signTryLoop_succ_eq]
    unfold signTryLoopMemo
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) m k hm
    | some gd =>
      dsimp only
      have hch := (evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd).1
      have hc := signHtLoopE_root_canon h skSeed l3Cache hl3c gd.pos.toNat gd.inRange _ hch
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs]
        obtain ⟨l, hl, hf⟩ := hm _ hs
        cases hE : evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
        | inl l' =>
          simp only [evalWithAnswerFn_bind, hE, sumRight]
          exact ih (i + 1) m k hm
        | inr r => rw [hE] at hc; exact absurd hf (hc l hl)
      · rw [if_neg hs]
        simp only [evalWithAnswerFn_bind]
        cases hE : evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
        | inl l =>
          rw [hE] at hc
          by_cases hk : k = REJ_CAP
          · left; simp [hk]
          · simp only [hk, ↓reduceIte, sumRight]
            exact ih (i + 1) (memoAdd m l gd.pos.toNat) (k + 1) (memoSound_add hm hc.1 hc.2)
        | inr r => exact Or.inr rfl

/-- Ordered list of oracle queries issued by `evalWithAnswerFn h p`. -/
def queryTrace (h : Hash) : {α : Type} → OracleComp HashSpec α → List Query
  | _, oa =>
    OracleComp.construct
      (fun _ => [])
      (fun q _ k => q :: k (h q))
      oa

@[simp] theorem queryTrace_pure (h : Hash) {α : Type} (a : α) :
    queryTrace h (pure a : OracleComp HashSpec α) = [] := rfl

theorem queryTrace_query_bind (h : Hash) {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    queryTrace h (hQuery q >>= k) = q :: queryTrace h (k (h q)) := rfl

theorem queryTrace_bind (h : Hash) {α β : Type} (oa : OracleComp HashSpec α) (ob : α → OracleComp HashSpec β) :
    queryTrace h (oa >>= ob) = queryTrace h oa ++ queryTrace h (ob (evalWithAnswerFn h oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: queryTrace h (k (h q) >>= ob) = q :: (queryTrace h (k (h q)) ++ queryTrace h (ob (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

/-- `buildTreeCacheM` issues the exact same ordered query trace as `treehashM … none none`. -/
theorem queryTrace_buildTreeCacheM (h : Hash) (skSeed : BitVec 128) (layer tree : Nat) :
    ∀ height base,
      queryTrace h (buildTreeCacheM skSeed layer tree height base) =
        queryTrace h (treehashM skSeed layer tree none none height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold buildTreeCacheM treehashM
    by_cases hb : base < htN layer
    · rw [if_pos hb, if_pos hb]; simp only [queryTrace_bind, queryTrace_pure, List.append_nil]
    · rw [if_neg hb, if_neg hb]; simp only [queryTrace_bind, queryTrace_pure, List.append_nil]
  | succ height ih =>
    intro base
    unfold buildTreeCacheM treehashM
    have hL := (compBlocks_buildTreeCacheM h skSeed layer tree height (2 * base)).2
    have hR := (compBlocks_buildTreeCacheM h skSeed layer tree height (2 * base + 1)).2
    simp only [queryTrace_bind, queryTrace_pure, ih (2 * base), ih (2 * base + 1), hL, hR]

theorem queryTrace_buildL3CacheM (h : Hash) (skSeed : BitVec 128) :
    queryTrace h (buildL3CacheM skSeed) =
      queryTrace h (treehashM skSeed 3 0 none none (htHeight 3) 0) :=
  queryTrace_buildTreeCacheM h skSeed 3 0 (htHeight 3) 0

theorem compBlocks_eq_sum_queryTrace (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    compBlocks h p = ((queryTrace h p).map Query.blocks).sum := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + compBlocks h (k (h q)) = q.blocks + ((queryTrace h (k (h q))).map Query.blocks).sum
    rw [ih (h q)]

private theorem sublist_sum_le : ∀ {l1 l2 : List Nat}, l1.Sublist l2 → l1.sum ≤ l2.sum
  | _, _, .slnil => le_rfl
  | _, _, .cons _ h => le_trans (sublist_sum_le h) (Nat.le_add_left _ _)
  | _, _, .cons_cons _ h => Nat.add_le_add_left (sublist_sum_le h) _

private theorem queryTrace_sublist_bind_right (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    (ob : α → OracleComp HashSpec β) {ts : List Query}
    (hs : ts.Sublist (queryTrace h (ob (evalWithAnswerFn h oa)))) :
    ts.Sublist (queryTrace h (oa >>= ob)) := by
  rw [queryTrace_bind]; exact hs.trans (List.sublist_append_right _ _)

private theorem queryTrace_bind_sublist (h : Hash) {α β : Type} (oa : OracleComp HashSpec α)
    {ob1 ob2 : α → OracleComp HashSpec β}
    (hs : (queryTrace h (ob1 (evalWithAnswerFn h oa))).Sublist (queryTrace h (ob2 (evalWithAnswerFn h oa)))) :
    (queryTrace h (oa >>= ob1)).Sublist (queryTrace h (oa >>= ob2)) := by
  rw [queryTrace_bind, queryTrace_bind]; exact (List.Sublist.refl _).append hs

theorem queryTrace_signTryLoopMemo_sublist (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) (hl3c : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed)) :
    ∀ fuel i m k, MemoSound h skSeed m →
      (queryTrace h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k)).Sublist
        (queryTrace h (signTryLoop skSeed r0 msg l3Cache fuel i)) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _; exact List.Sublist.slnil
  | succ fuel ih =>
    intro i m k hm
    rw [signTryLoop_succ_eq]
    unfold signTryLoopMemo
    rw [queryTrace_query_bind, queryTrace_query_bind]
    refine List.Sublist.cons_cons _ ?_
    cases hd : decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 i) msg)) with
    | none => exact ih (i + 1) m k hm
    | some gd =>
      dsimp only
      have hch := (evalWithAnswerFn_bgsSignFtsM_spec h skSeed gd).1
      have hc := signHtLoopE_root_canon h skSeed l3Cache hl3c gd.pos.toNat gd.inRange _ hch
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs]
        obtain ⟨l, hl, hf⟩ := hm _ hs
        refine List.Sublist.trans (ih (i + 1) m k hm) (queryTrace_sublist_bind_right h _ _ ?_)
        refine queryTrace_sublist_bind_right h _ _ ?_
        cases hE : evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
        | inl l' => exact List.Sublist.refl _
        | inr r => rw [hE] at hc; exact absurd hf (hc l hl)
      · rw [if_neg hs]
        refine queryTrace_bind_sublist h _ ?_
        refine queryTrace_bind_sublist h _ ?_
        cases hE : evalWithAnswerFn h (signHtLoopE skSeed l3Cache D_LAYERS gd.pos.toNat
            (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) with
        | inl l =>
          rw [hE] at hc
          by_cases hk : k = REJ_CAP
          · simp only [hk, ↓reduceIte, queryTrace_pure]; exact List.nil_sublist _
          · simp only [hk, ↓reduceIte]
            exact ih (i + 1) _ (k + 1) (memoSound_add hm hc.1 hc.2)
        | inr r => exact List.Sublist.refl _

theorem compBlocks_signTryLoopMemo_le (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) (hl3c : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed))
    (fuel i : Nat) (m : MemoPR) (k : Nat) (hm : MemoSound h skSeed m) :
    compBlocks h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) ≤
      compBlocks h (signTryLoop skSeed r0 msg l3Cache fuel i) := by
  rw [compBlocks_eq_sum_queryTrace, compBlocks_eq_sum_queryTrace]
  exact sublist_sum_le ((queryTrace_signTryLoopMemo_sublist h skSeed r0 msg l3Cache hl3c fuel i m k hm).map _)

theorem evalWithAnswerFn_signTryLoopMemo_some (h : Hash) (skSeed : BitVec 128) (r0 : RVal) (msg : Message)
    (l3Cache : MerkleTree) (hl3c : l3Cache = evalWithAnswerFn h (buildL3CacheM skSeed))
    (fuel i : Nat) (m : MemoPR) (k : Nat) (hm : MemoSound h skSeed m) (res : SignRes)
    (heq : evalWithAnswerFn h (signTryLoopMemo skSeed r0 msg l3Cache fuel i m k) = some res) :
    ∃ j gd, res.1 = rAt r0 j ∧ decodeHMsgTarget (l3CarryFn l3Cache) (h (wireHMsg (rAt r0 j) msg)) = some gd ∧
      res.2.1 = (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).2 ∧
      evalWithAnswerFn h (signHtLoop skSeed l3Cache D_LAYERS gd.pos.toNat
        (evalWithAnswerFn h (bgsSignFtsM skSeed gd)).1 [] [] [] []) = some res.2.2 := by
  rcases evalWithAnswerFn_signTryLoopMemo_eq h skSeed r0 msg l3Cache hl3c fuel i m k hm with h0 | he
  · rw [h0] at heq; cases heq
  · exact evalWithAnswerFn_signTryLoop_some h skSeed r0 msg l3Cache fuel i res (he.symm.trans heq)

theorem evalWithAnswerFn_signIdeal_eq_plain (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (signIdeal input) = none ∨
      evalWithAnswerFn h (signIdeal input) = evalWithAnswerFn h (signIdealPlain input) := by
  rcases input with ⟨sk, msg⟩
  unfold signIdeal signIdealPlain
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  rcases evalWithAnswerFn_signTryLoopMemo_eq h (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg
      (evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))) rfl M_FTS 0 MemoPR.empty 0 (memoSound_empty h _) with h0 | he
  · left; rw [h0]; rfl
  · right; rw [he]

theorem evalWithAnswerFn_signIdeal_some (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) :
    evalWithAnswerFn h (signIdealPlain input) = some sig := by
  rcases evalWithAnswerFn_signIdeal_eq_plain h input with h0 | he
  · rw [h0] at hs; cases hs
  · rw [← he]; exact hs

theorem compBlocks_signIdeal_le_plain (h : Hash) (input : SecretKey × Message) :
    compBlocks h (signIdeal input) ≤ compBlocks h (signIdealPlain input) := by
  rcases input with ⟨sk, msg⟩
  unfold signIdeal signIdealPlain
  simp only [compBlocks_bind, compBlocks_hQuery, evalWithAnswerFn_hQuery]
  set l3c := evalWithAnswerFn h (buildL3CacheM (skSeedOf sk))
  have := compBlocks_signTryLoopMemo_le h (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg
    l3c rfl M_FTS 0 MemoPR.empty 0 (memoSound_empty h _)
  generalize evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg l3c M_FTS 0
    MemoPR.empty 0) = a
  generalize evalWithAnswerFn h (signTryLoop (skSeedOf sk) (rOfAns (h (wirePrfMsg (skPrfOf sk) msg))) msg l3c M_FTS 0) = b
  rcases a with _ | ⟨_, _, _, _, _, _⟩ <;> rcases b with _ | ⟨_, _, _, _, _, _⟩ <;>
    simp only [compBlocks_pure] <;> omega

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some () := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = kgRes at hkg
  rcases kgRes with ⟨topRoot, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  replace hsg := evalWithAnswerFn_signIdeal_some h (sk, msg) sig hsg
  unfold signIdealPlain at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
  set l3Cache := evalWithAnswerFn h (buildL3CacheM (skSeedOf sk)) with hl3Def
  cases hf : evalWithAnswerFn h (signTryLoop (skSeedOf sk) r0 msg l3Cache M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some res =>
    rw [hf] at hsg
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
    obtain ⟨j, gd, hr, hdecHMsg, hfts, hht⟩ :=
      evalWithAnswerFn_signTryLoop_some h (skSeedOf sk) r0 msg l3Cache M_FTS 0 _ hf
    dsimp only at hr hfts hht
    set ftsRes := evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)
    set pSig := mkParsedSig r fts s1s oths auths ctrsHt with hpSig
    have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
    have htopEq0 : topRoot = (evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).1 := by
      rw [hkg_th]
    have hposB4 : gd.pos.toNat < remPosBound D_LAYERS := by
      have := gd.inRange
      simpa [remPosBound, D_LAYERS, POS_LIMIT, HT_INST] using this
    obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, hRc, ha38_eq, hver⟩ :=
      signHtLoop_spec h (skSeedOf sk) l3Cache rfl topRoot htopEq0 D_LAYERS gd.pos.toNat ftsRes.1 [] [] [] [] _ le_rfl
        hposB4 (by simp [D_LAYERS]) (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase])
        (by simp [D_LAYERS]) hht
    have hfits : Encodable pSig := by
      refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · exact hRc (fun i hi => absurd hi (by simp)) l.val l.isLt
      · show InStep1 (if k.val < 9 then fts.getD (bgsLayerSigBase k.val + 5) 0 else s1s.getD (k.val - 9) 0)
        have hk := k.isLt
        unfold STEP1_SLOTS at hk
        split_ifs with hk8
        · rw [hfts]
          exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
      · show InChain (if k.val < 45 then fts.getD (bgsLayerSigBase (k.val / 5) + k.val % 5) 0
          else oths.getD (k.val - 45) 0)
        have hk := k.isLt
        unfold CHAIN_SLOTS at hk
        split_ifs with hk48
        · rw [hfts]
          exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
            (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
      · show InMerkleSlot k.val (if k.val < 4 then fts.getD (54 + k.val) 0 else auths.getD (k.val - 4) 0)
        have hk := k.isLt
        unfold MERKLE_SLOTS at hk
        split_ifs with hk3
        · have hcl : merkleCarryLayer k.val = none := by
            unfold merkleCarryLayer; split <;> first | rfl | omega
          have hne39 : k.val ≠ HMSG_CARRY_SLOT := by unfold HMSG_CARRY_SLOT; omega
          unfold InMerkleSlot; rw [hcl, if_neg hne39, hfts]
          exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
        · have hres := hRa (fun i hi => absurd hi (by simp)) (k.val - 4) (by omega)
          rwa [show 4 + (k.val - 4) = k.val by omega] at hres
    rw [← hsg]
    unfold verifyIdeal
    simp only [decodeSig_encodeSig pSig hfits, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hlf3Eq : (if D_LAYERS = 0 then 0 else gd.pos.toNat / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - D_LAYERS))) =
        htLeaf 3 gd.pos.toNat := by
      rw [htLeaf3_of_goodDigest gd]; simp [D_LAYERS, htBitOffset]
    set a38 := if htLeaf 3 gd.pos.toNat < 256 then l3Cache.rightChild else l3Cache.leftChild
    have ha38InM : InMerkle a38 := by
      have hlfLt : htLeaf 3 gd.pos.toNat < htN 3 := by rw [htLeaf3_of_goodDigest]; exact goodDigest_leaf3_lt gd
      exact (evalWithAnswerFn_buildL3CacheM_auth8 h (skSeedOf sk) hlfLt).2
    have hdecHCarry : decodeHMsgCarry (h (wireHMsg pSig.r msg)) = some (gd, auth38Carry a38) := by
      show decodeHMsgCarry (h (wireHMsg r msg)) = some (gd, auth38Carry a38)
      rw [hr]
      have h1 := (decodeHMsgTarget_some_iff (l3CarryFn l3Cache) _ gd).mp hdecHMsg
      simpa only [l3CarryFn, l3TopCarryFn, a38] using h1
    rw [hdecHCarry]
    dsimp only
    have hp39 : pSig.merkle ⟨HMSG_CARRY_SLOT, by decide⟩ = auth38Strip a38 := by
      show (if HMSG_CARRY_SLOT < 4 then fts.getD (54 + HMSG_CARRY_SLOT) 0 else auths.getD (HMSG_CARRY_SLOT - 4) 0) =
        auth38Strip a38
      rw [if_neg (by decide : ¬ HMSG_CARRY_SLOT < 4)]
      have ha38' := ha38_eq (by decide)
      rw [hlf3Eq] at ha38'
      exact ha38'
    rw [hp39, auth38Reconstruct_strip ha38InM]
    dsimp only
    set p' := withAuth38 pSig a38
    rw [evalWithAnswerFn_bind]
    have hftsNodes : ∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → bgsNodesOf p' k = ftsRes.2.getD k.val 0 := by
      intro k hk
      rw [bgsNodesOf_withAuth38, ← hfts]
      exact bgsNodesOf_mk _ _ _ _ _ _ k (by unfold FTS_NODES at hk; exact hk)
    rw [hftsSpec.2.2.2.2.2 (bgsNodesOf p') hftsNodes]
    have hagree : ∀ l, D_LAYERS - D_LAYERS ≤ l → l < D_LAYERS →
        HtAgree p' (s1s, oths, auths, ctrsHt)
          (if (if D_LAYERS = 0 then 0 else gd.pos.toNat / 2 ^ (htBitOffset 3 - htBitOffset (D_LAYERS - D_LAYERS))) < 256
            then l3Cache.rightChild else l3Cache.leftChild) l := by
      intro l _ hl
      rw [hlf3Eq]
      refine ⟨by rw [htStep1Of_withAuth38, hpSig]; exact htStep1Of_mk _ _ _ _ _ _ hl, fun _ => rfl, ?_, ?_⟩
      · rw [htOthersOf_withAuth38]
        exact htOthersOf_mk _ _ _ _ _ _ hl (by simp) (fun i hi => by simp [hi])
      · by_cases hl3 : l = 3
        · subst hl3
          rw [if_pos rfl, htAuthOf_withAuth38_3]
          congr 1
        · rw [if_neg hl3, htAuthOf_withAuth38_lt3 pSig a38 (by unfold D_LAYERS at hl; omega)]
          exact htAuthOf_mk _ _ _ _ _ _ hl (by simp) (fun i hi => by simp [hi])
    rw [evalWithAnswerFn_bind, hver p' hagree (by decide)]
    simp only [evalWithAnswerFn_pure, hkg, ↓reduceIte]

end ShrincsGolfCandidate.Bgs4.Scheme
