import ShrincsGolfCandidate.S2795.Wire
import ShrincsGolfCandidate.S2795.Starts
import ShrincsGolfCandidate.S2795.Wots
import ShrincsGolfCandidate.S2795.Digest
import ShrincsGolfCandidate.S2795.Codec

/-!
# The scheme: ideal keygen, sign and verify (`Scheme.lean`)

`OracleComp HashSpec` programs. The RISC-V programs must give the same outputs and spend the same compressions; the order of
independent hash calls is free.

Loops use `seqM`. A signer needs chain values only on the opened path, but here every chain splits at the target's digit and
returns the middle value too; the caller picks the ones it needs. That costs no hash call.
-/

namespace ShrincsGolfCandidate.S2795.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open scoped BigOperators

/-! ### Core `OracleComp HashSpec` Primitives & Compression Counter -/

def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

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

/-! ### Repeated nodes

A repeated node is hashed `e + 1` times: the first call is the ordinary node query, each later call hashes the
full previous answer together with the node's address (`wireRep`). -/

/-- `n` further calls, numbered from `j`, starting from the answer `x`. -/
def repStepsM (rep : Nat → BitVec 256 → Query) : Nat → Nat → BitVec 256 → OracleComp HashSpec (BitVec 256)
  | 0, _, x => pure x
  | n + 1, j, x => do
      let y ← hQuery (rep j x)
      repStepsM rep n (j + 1) y

/-- First call `q`, then `e` repeat calls. -/
def repHashM (e : Nat) (q : Query) (rep : Nat → BitVec 256 → Query) : OracleComp HashSpec (BitVec 256) := do
  let x ← hQuery q
  repStepsM rep e 0 x

/-- Pure counterpart of `repStepsM rep · 0`: the value after `i` repeat calls. -/
def repVal (h : Hash) (rep : Nat → BitVec 256 → Query) : Nat → BitVec 256 → BitVec 256
  | 0, x => x
  | i + 1, x => h (rep i (repVal h rep i x))

@[simp] theorem repVal_zero (h : Hash) (rep : Nat → BitVec 256 → Query) (x : BitVec 256) :
    repVal h rep 0 x = x := rfl

theorem repVal_succ (h : Hash) (rep : Nat → BitVec 256 → Query) (i : Nat) (x : BitVec 256) :
    repVal h rep (i + 1) x = h (rep i (repVal h rep i x)) := rfl

theorem evalWithAnswerFn_repStepsM (h : Hash) (rep : Nat → BitVec 256 → Query) (x : BitVec 256) :
    ∀ n j, evalWithAnswerFn h (repStepsM rep n j (repVal h rep j x)) = repVal h rep (j + n) x := by
  intro n
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    rw [repStepsM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, ← repVal_succ h rep j x, ih (j + 1)]
    congr 1; omega

@[simp] theorem evalWithAnswerFn_repHashM (h : Hash) (e : Nat) (q : Query) (rep : Nat → BitVec 256 → Query) :
    evalWithAnswerFn h (repHashM e q rep) = repVal h rep e (h q) := by
  rw [repHashM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  simpa using evalWithAnswerFn_repStepsM h rep (h q) e 0

theorem compBlocks_repStepsM (h : Hash) (rep : Nat → BitVec 256 → Query) (hrep : ∀ j x, (rep j x).blocks = 1) :
    ∀ n j x, compBlocks h (repStepsM rep n j x) = n := by
  intro n
  induction n with
  | zero => intro j x; rfl
  | succ n ih =>
    intro j x
    rw [repStepsM, compBlocks_bind, compBlocks_hQuery, hrep, ih]; omega

theorem compBlocks_repHashM (h : Hash) (e : Nat) (q : Query) (rep : Nat → BitVec 256 → Query)
    (hrep : ∀ j x, (rep j x).blocks = 1) : compBlocks h (repHashM e q rep) = q.blocks + e := by
  rw [repHashM, compBlocks_bind, compBlocks_hQuery, compBlocks_repStepsM h rep hrep]

/-- Run `f i, f (i + 1), ..., f (i + n - 1)` and collect the results. -/
def seqM {α : Type} (f : Nat → OracleComp HashSpec α) : Nat → Nat → OracleComp HashSpec (List α)
  | 0, _ => pure []
  | n + 1, i => do
      let a ← f i
      let as ← seqM f n (i + 1)
      pure (a :: as)

theorem compBlocks_seqM (h : Hash) {α : Type} (f : Nat → OracleComp HashSpec α) :
    ∀ n i, compBlocks h (seqM f n i) = ∑ j ∈ Finset.range n, compBlocks h (f (i + j))
  | 0, _ => rfl
  | n + 1, i => by
    rw [seqM, compBlocks_bind, compBlocks_bind, compBlocks_pure, compBlocks_seqM h f n (i + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.zero_add, Nat.add_comm, Nat.add_left_comm]

theorem eval_seqM (h : Hash) {α : Type} (f : Nat → OracleComp HashSpec α) :
    ∀ n i, evalWithAnswerFn h (seqM f n i) = (List.range' i n).map fun j => evalWithAnswerFn h (f j)
  | 0, _ => rfl
  | n + 1, i => by
    rw [seqM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_seqM h f n (i + 1), List.range'_succ]; rfl

/-! ### Few-time layer -/

/-- Only the first guard step of the last round has the wide radix. -/
def ftsRed (r d st : Nat) (ans : BitVec 256) : Node := if r = 14 ∧ d = 2 ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

/-- `steps` chain steps from step `st`, at level `d`, node `idx` of owner `ow` in round `r`. -/
def ftsChainM (pos r ow d idx : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | st, steps + 1, nd => do
      let ans ← hQuery (wireBgsGuard pos r ow d idx st nd)
      ftsChainM pos r ow d idx (st + 1) steps (ftsRed r d st ans)

/-- Whole chain: its end, and the value `e` steps before the end. -/
def ftsChainSaveM (pos r ow d idx e : Nat) (nd : Node) : OracleComp HashSpec (Node × Node) := do
  let mid ← ftsChainM pos r ow d idx 0 (cap r d - e) nd
  let fin ← ftsChainM pos r ow d idx (cap r d - e) e mid
  pure (fin, mid)

/-- Parent of two chain ends at level `d`; the root of a round-0 owner is a Merkle node (doubled when `posSh pos = 0`). -/
def ftsNodeM (pos r ow d idx : Nat) (l r' : Node) : OracleComp HashSpec Node := do
  let e := bgsNodeExtra pos r d
  let ans ← repHashM e (wireBgsNode pos r ow d idx l r') (wireBgsNodeRep pos r ow d idx)
  pure (if r = 0 ∧ d = 0 then merkleNodeOf e ans else chainNodeOf ans)

/-- Leaves of an owner, and the guard values that a target with guard digit `e` opens (last round only).
Rounds 0 to 13: leaf `x` hashes the two chain ends on top of its child owner. -/
def ftsLeavesM (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) (e : Nat) : OracleComp HashSpec (List (Node × Node)) :=
  if r = 14 then do
    let a0 ← hQuery (wireBgsPrf pos 14 ow 0 seed)
    let a1 ← hQuery (wireBgsPrf pos 14 ow 1 seed)
    let s := [a0.extractLsb' 0 128, a0.extractLsb' 128 128, a1.extractLsb' 0 128, a1.extractLsb' 128 128]
    seqM (fun x => ftsChainSaveM pos 14 ow 2 x e (seedNode (s.getD x 0))) 4 0
  else seqM (fun x => do
    let t := tops.getD (child r ow x) 0
    let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
    pure (chainNodeOf ans, 0)) (2 ^ roundL r) 0

/-- Climb from level `d` (nodes `cur`) to the top. Result: top nodes (the root in round 0, else the two chain ends of level 0) and, from
level 0 down, the values that a target with digits `ds` and leaf `lf` opens. -/
def ftsClimbM (pos r ow lf : Nat) (ds : List Nat) : Nat → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, cur => pure (cur, [])
  | d + 1, cur => do
      let ch ← seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0
      let ends := ch.map Prod.fst
      let nxt ← if r ≠ 0 ∧ d = 0 then pure ends
        else seqM (fun p => ftsNodeM pos r ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0
      let (top, eds) ← ftsClimbM pos r ow lf ds d nxt
      pure (top, eds ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2])

/-- One owner: top pair (`(root, 0)` in round 0), guard value, edges. -/
def ftsOwnerM (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    OracleComp HashSpec ((Node × Node) × Node × List Node) := do
  let lv ← ftsLeavesM seed pos r ow tops (ds.getD 2 0)
  let (top, eds) ← ftsClimbM pos r ow lf ds (roundL r) (lv.map Prod.fst)
  pure ((top.getD 0 0, top.getD 1 0), (lv.getD lf 0).2, eds)

/-- Rounds `n - 1` down to 0, from the tops of round `n`: round-0 tops, guard value, edges (round 0 first). -/
def ftsRoundsM (seed : BitVec 128) (gd : GoodDigest) : Nat → List (Node × Node) → OracleComp HashSpec (List (Node × Node) × Node × List Node)
  | 0, tops => pure (tops, 0, [])
  | r + 1, tops => do
      let os ← seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0
      let o := os.getD (gd.owner r) ((0, 0), 0, [])
      let (t, g, eds) ← ftsRoundsM seed gd r (os.map Prod.fst)
      pure (t, if r = 14 then o.2.1 else g, eds ++ o.2.2)

def ftsMerkleM (pos k idx : Nat) (l r : Node) : OracleComp HashSpec Node := do
  let e := bgsMerkleExtra pos k
  let ans ← repHashM e (wireBgsMerkle pos k idx l r) (wireBgsMerkleRep pos k idx)
  pure (merkleNodeOf e ans)

/-- `n` levels of the tree over the round-0 owners, from height `k`: last level, and the siblings of `idx`. -/
def ftsTreeM (pos : Nat) : Nat → Nat → Nat → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, _, idx, cur => pure (cur, [cur.getD (idx ^^^ 1) 0])
  | n + 1, k, idx, cur => do
      let nxt ← seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (cur.length / 2) 0
      let (top, auth) ← ftsTreeM pos n (k + 1) (idx / 2) nxt
      pure (top, cur.getD (idx ^^^ 1) 0 :: auth)

/-- Few-time signature: the two top nodes (signed by layer 0), guard value, 46 edges, `uLog` siblings. -/
def ftsSignM (seed : BitVec 128) (gd : GoodDigest) : OracleComp HashSpec ((Node × Node) × Node × List Node × List Node) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let (top, auth) ← ftsTreeM gd.pos.nat (gd.pos.uLog - 1) 0 (gd.owner 0) (tops.map Prod.fst)
  pure ((top.getD 0 0, top.getD 1 0), g, eds, auth)

/-- First chain slot of round `r`. -/
def ftsEdgeOff (r : Nat) : Nat := if r < 2 then 4 * r else 8 + 3 * (r - 2)

/-- Order two children by the parity of the index of the first. -/
def order (idx : Nat) (cur sib : Node) : Node × Node := if idx % 2 = 0 then (cur, sib) else (sib, cur)

/-- Verify levels `n - 1` down to 0 of one owner; `idx` is the index of `cur`. -/
def ftsVerifyClimbM (pos r ow : Nat) (ds : List Nat) (eds : Nat → Node) : Nat → Nat → Node → OracleComp HashSpec (Node × Node)
  | 0, _, cur => pure (cur, 0)
  | d + 1, idx, cur => do
      let e := ds.getD d 0
      let a ← ftsChainM pos r ow d idx 0 (cap r d) cur
      let b ← ftsChainM pos r ow d (idx ^^^ 1) (cap r d - e) e (eds d)
      let p := order idx a b
      if r ≠ 0 ∧ d = 0 then pure p
      else do
        let nd ← ftsNodeM pos r ow d (idx / 2) p.1 p.2
        ftsVerifyClimbM pos r ow ds eds d (idx / 2) nd

/-- Verify rounds `n - 1` down to 0, from the top pair of round `n`. -/
def ftsVerifyRoundsM (gd : GoodDigest) (p : ParsedSig) : Nat → Node × Node → OracleComp HashSpec (Node × Node)
  | 0, t => pure t
  | r + 1, t => do
      let ds := gd.ch.digits r
      let lf := gd.ch.leaf r
      let nd ← if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 lf (cap 14 2 - ds.getD 2 0) (ds.getD 2 0) p.guard
        else do
          let ans ← hQuery (wireBgsMerge gd.pos.nat r (gd.owner r) lf t.1 t.2)
          pure (chainNodeOf ans)
      let t' ← ftsVerifyClimbM gd.pos.nat r (gd.owner r) ds (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) lf nd
      ftsVerifyRoundsM gd p r t'

/-- `n` hashed levels of the tree over the round-0 owners, from height `k`. -/
def ftsVerifyTreeM (pos : Nat) (sib : Nat → Node) : Nat → Nat → Nat → Node → OracleComp HashSpec Node
  | 0, _, _, cur => pure cur
  | n + 1, k, idx, cur => do
      let q := order idx cur (sib k)
      let nd ← ftsMerkleM pos k (idx / 2) q.1 q.2
      ftsVerifyTreeM pos sib n (k + 1) (idx / 2) nd

/-- Few-time Merkle sibling `k` on route `p`: `0..p.sh-1` in single slots, `p.sh..uLog-1` in doubled slots `N_SINGLE..N_SINGLE+3`. -/
def ftsSib (p : HTPos) (sg : ParsedSig) (k : Nat) : Node :=
  if k < p.sh then sg.node k else sg.node (N_SINGLE + (k - p.sh))

def ftsVerifyM (gd : GoodDigest) (p : ParsedSig) : OracleComp HashSpec (Node × Node) := do
  let t ← ftsVerifyRoundsM gd p ROUNDS 0
  let h := gd.pos.uLog - 1
  let nd ← ftsVerifyTreeM gd.pos.nat (ftsSib gd.pos p) h 0 (gd.owner 0) t.1
  pure (order (gd.owner 0 / 2 ^ h) nd (ftsSib gd.pos p h))

/-! ### Hypertree -/

/-- Coefficients of the chain starts of group `g`. -/
def coefsM (seed : BitVec 128) (l tree g : Nat) : OracleComp HashSpec (List Nat) := do
  let as ← seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (grpCalls l g) 0
  pure (coefsOf (grpCoefs l g) (joinAns as))

def htChainM (l tree lf ch : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | st, steps + 1, nd => do
      let ans ← hQuery (wireF l tree lf ch st nd)
      htChainM l tree lf ch (st + 1) steps (chainNodeOf ans)

/-- WOTS leaf: its node, and the chain values that the word `ds` opens. -/
def htLeafM (l tree lf : Nat) (coefs ds : List Nat) : OracleComp HashSpec (Node × List Node) := do
  let cs ← seqM (fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) (htL l) 0
  let ans ← repHashM (htLeafExtra l) (wireWotsLeaf l tree lf (cs.map Prod.fst)) (wireWotsLeafRep l tree lf)
  pure (merkleNodeOf (htLeafExtra l) ans, cs.map Prod.snd)

/-- Node of layer `l` with children at height `k`; hashed twice at depths 1 and 2. -/
def htNodeHashM (l tree idx k : Nat) (a b : Node) : OracleComp HashSpec (BitVec 256) :=
  repHashM (htNodeExtra l k) (wireH l tree idx k a b) (wireHRep l tree idx k)

/-- A leaf that was computed before the rest of its tree: index, group coefficients, node. -/
structure Pre where
  lf : Nat
  coefs : List Nat
  nd : Node

/-- All leaves of a tree. The group of `pre` needs no PRF calls, and `pre` itself no chains. -/
def htLeavesM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OracleComp HashSpec (List (Node × List Node)) := do
  let gs ← seqM (fun g => do
    let co ← match pre with
      | some p => if p.lf / 4 = g then pure p.coefs else coefsM seed l tree g
      | none => coefsM seed l tree g
    seqM (fun j => match pre with
      | some p => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds
      | none => htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) (nGrps l) 0
  pure gs.flatten

/-- Heights `k + 1, ..., k + n` above the nodes `cur` of height `k`. Shallow leaves `sh` join at height 1. -/
def htLevelsM (l tree : Nat) (sh : List Node) : Nat → Nat → List Node → OracleComp HashSpec (List (List Node))
  | 0, _, _ => pure []
  | n + 1, k, cur => do
      let ps ← seqM (fun i => do
        let ans ← htNodeHashM l tree i k (cur.getD (2 * i) 0) (cur.getD (2 * i + 1) 0)
        pure (merkleNodeOf (htNodeExtra l k) ans)) (cur.length / 2) 0
      let nxt := if k = 0 then ps ++ sh else ps
      let up ← htLevelsM l tree sh n (k + 1) nxt
      pure (nxt :: up)

/-- A whole tree up to the two children of its root: nodes by height, and the opened chain values of every leaf. -/
def htTreeM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) :
    OracleComp HashSpec (List (List Node) × List (List Node)) := do
  let lv ← htLeavesM seed l tree pre ds
  let nds := lv.map Prod.fst
  let up ← htLevelsM l tree (nds.drop (htDeep l)) (htHeight l - 1) 0 (nds.take (htDeep l))
  pure (nds.take (htDeep l) :: up, lv.map Prod.snd)

/-- Path of leaf `lf`, lowest sibling first; `htHeight l - shallow l lf` nodes. -/
def authPath (lv : List (List Node)) (l lf : Nat) : List Node :=
  (List.range (htHeight l - shallow l lf)).map fun j =>
    (lv.getD (shallow l lf + j) []).getD (leafIdx l lf / 2 ^ j ^^^ 1) 0

/-- The two children of the root. -/
def topPair (lv : List (List Node)) (l : Nat) : Node × Node :=
  let t := lv.getD (htHeight l - 1) []
  (t.getD 0 0, t.getD 1 0)

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let (lv, _) ← htTreeM (skSeedOf sk) 3 0 none []
  let ans ← htNodeHashM 3 0 0 8 (topPair lv 3).1 (topPair lv 3).2
  pure (pkRootOf ans)

/-! ### Signing -/

/-- Counter search. A word with too many disclosed starts is skipped while the budget `k` lasts; the next one fails the layer. -/
def searchSkipM {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) :
    Nat → Nat → Nat → OracleComp HashSpec (Option (Nat × β))
  | 0, _, _ => pure none
  | fuel + 1, ctr, k => do
      let ans ← hQuery (inp ctr)
      match dec ans with
      | none => searchSkipM inp dec ok fuel (ctr + 1) k
      | some v =>
          if ok v then pure (some (ctr, v))
          else match k with
            | 0 => pure none
            | k' + 1 => searchSkipM inp dec ok fuel (ctr + 1) k'

/-- What one layer adds to the signature. `path` is the whole path, `top` the pair that the next layer signs. -/
structure LayerOut where
  ctr : Nat
  a0Rem : Nat
  chains : List Node
  path : List Node
  top : Node × Node

/-- Sign `msg` at layer `l`; `none` if the search fails. `lv3` is the top tree, built once per signature. -/
def signLayerM (seed : BitVec 128) (lv3 : List (List Node)) (p : HTPos) (l : Nat) (msg : Node × Node) :
    OracleComp HashSpec (Option LayerOut) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  let search (auth0 : Node) := searchSkipM (fun ctr => wireHWots l tree lf ctr msg.1 msg.2)
    (decodeHWotsTarget l (auth0Strip l auth0).2) (skipOK l) (htMaxCtr l) 0 SKIP_K
  if l = 3 then do
    let path := authPath lv3 3 lf
    match ← search (path.getD 0 0) with
    | none => pure none
    | some (ctr, ds) => do
        let co ← coefsM seed 3 0 (lf / 4)
        let chains ← seqM (fun c => htChainM 3 0 lf c 0 (htW 3 - 1 - ds.getD c 0) (startOf co lf c)) (htL 3) 0
        pure (some ⟨ctr, (auth0Strip 3 (path.getD 0 0)).1, chains, path, (0, 0)⟩)
  else do
    let co ← coefsM seed l tree (lf / 4)
    let (sib, _) ← htLeafM l tree (lf ^^^ 1) co []
    match ← search sib with
    | none => pure none
    | some (ctr, ds) => do
        let (lv, mids) ← htTreeM seed l tree (some ⟨lf ^^^ 1, co, sib⟩) ds
        pure (some ⟨ctr, (auth0Strip l sib).1, mids.getD lf [], authPath lv l lf, topPair lv l⟩)

/-- Sent path nodes of layer `l`: `path` without its lowest node, split into single nodes and the `htDbl l` doubled ones. -/
def singles (l : Nat) (path : List Node) : List Node := (path.drop 1).take (path.length - 1 - htDbl l)
def doubles (l : Nat) (path : List Node) : List Node := path.drop (path.length - htDbl l)

def mkSig (r : RVal) (topSib guard : Node) (o : Nat → LayerOut) (eds fpath : List Node) : ParsedSig where
  r := r
  ctr l := (o l.val).ctr
  authTopRem := (authTopStrip topSib).1
  auth0Rem l := (o l.val).a0Rem
  guard := guard
  chains i := (eds ++ (o 0).chains ++ (o 1).chains ++ (o 2).chains ++ (o 3).chains).getD i.val 0
  merkle j :=
    let sh := fpath.length - 4
    (fpath.take sh ++ singles 0 (o 0).path ++ singles 1 (o 1).path ++ singles 2 (o 2).path ++ singles 3 (o 3).path ++
      fpath.drop sh ++ doubles 0 (o 0).path ++ doubles 1 (o 1).path ++ doubles 2 (o 2).path ++ (doubles 3 (o 3).path).take (htDbl 3 - 1)).getD j.val 0

/-- Top sibling of leaf `lf3` in the top tree. -/
def topSib (lv3 : List (List Node)) (lf3 : Nat) : Node := (authPath lv3 3 lf3).getLastD 0

/-- One attempt for an accepted digest: the signature, or the layer that failed. -/
def signAttemptM (seed : BitVec 128) (lv3 : List (List Node)) (r : RVal) (gd : GoodDigest) : OracleComp HashSpec (Nat ⊕ Sig) := do
  let (m0, guard, eds, fpath) ← ftsSignM seed gd
  match ← signLayerM seed lv3 gd.pos 0 m0 with
  | none => pure (.inl 0)
  | some o0 => match ← signLayerM seed lv3 gd.pos 1 o0.top with
    | none => pure (.inl 1)
    | some o1 => match ← signLayerM seed lv3 gd.pos 2 o1.top with
      | none => pure (.inl 2)
      | some o2 => match ← signLayerM seed lv3 gd.pos 3 o2.top with
        | none => pure (.inl 3)
        | some o3 => pure (.inr (encodeSig (mkSig r (topSib lv3 gd.pos.lf3.val) guard
            (fun l => [o0, o1, o2, o3].getD l o3) eds fpath)))

/-- Try salts `r0 + trial`. Leaves of layers 3 and 2 that failed are remembered and cost nothing again; after `REJ_CAP` failed
attempts one more failure ends the search. -/
def signLoopM (seed : BitVec 128) (msg : Message) (lv3 : List (List Node)) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rej, bad3, bad2 => do
      let ans ← hQuery (wireHMsg (rAt r0 trial) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib lv3 lf3)).2) ans with
      | none => signLoopM seed msg lv3 r0 fuel (trial + 1) rej bad3 bad2
      | some gd =>
          let lf3 := gd.pos.lf3.val
          let lf2 := gd.pos.lf2.val
          if bad3.contains lf3 || bad2.contains (lf3, lf2) then signLoopM seed msg lv3 r0 fuel (trial + 1) rej bad3 bad2
          else match ← signAttemptM seed lv3 (rAt r0 trial) gd with
            | .inr sig => pure (some sig)
            | .inl l =>
                let b3 := if l = 3 then lf3 :: bad3 else bad3
                let b2 := if l = 2 then (lf3, lf2) :: bad2 else bad2
                if rej + 1 > REJ_CAP then pure none
                else signLoopM seed msg lv3 r0 fuel (trial + 1) (rej + 1) b3 b2

def signWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let (lv3, _) ← htTreeM (skSeedOf sk) 3 0 none []
  let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  signLoopM (skSeedOf sk) msg lv3 (rOfAns a) fuel 0 0 [] []

def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuel M_FTS sk msg

/-! ### Verification -/

/-- First chain slot of layer `l`. -/
def htChainOff : Nat → Nat | 0 => 46 | l + 1 => htChainOff l + htL l
/-- Chain values of all layers fill their part of the signature. -/
theorem htChainOff_four : htChainOff 4 = N_CHAINS := by decide
/-- Single nodes of the path of layer `l`, and the first of them. -/
def singleLen (p : HTPos) (l : Nat) : Nat := htHeight l - shallow l (p.leafAt l) - 1 - htDbl l
def singleOff (p : HTPos) : Nat → Nat
  | 0 => p.sh
  | l + 1 => singleOff p l + singleLen p l

/-- First doubled node of layer `l` (slots `N_SINGLE..N_SINGLE+3` hold the 4 doubled BGS top siblings). -/
def dblOff : Nat → Nat | 0 => N_SINGLE + 4 | l + 1 => dblOff l + htDbl l
/-- The last doubled node of layer 3 is carried, not sent. -/
theorem dblOff_four : dblOff 4 = N_MERKLE + 1 := by decide

/-- Every route sends 2 single nodes. -/
theorem singleOff_four (p : HTPos) : singleOff p 4 = N_SINGLE := by
  have := p.lt
  simp only [singleOff, singleLen, HTPos.sh, HTPos.leafAt, shallow, htHeight, htDeep, htDbl, N_SINGLE]
  split_ifs <;> omega

/-- `n` hashed levels of a hypertree path, from node `cur` with index `idx` at height `k`: last node and last full hash. -/
def htVerifyClimbM (l tree : Nat) : Nat → Nat → Nat → Node → BitVec 256 → List Node → OracleComp HashSpec (Node × BitVec 256)
  | 0, _, _, cur, raw, _ => pure (cur, raw)
  | n + 1, k, idx, cur, _, path => do
      let q := order idx cur (path.getD 0 0)
      let ans ← htNodeHashM l tree (idx / 2) k q.1 q.2
      htVerifyClimbM l tree n (k + 1) (idx / 2) (merkleNodeOf (htNodeExtra l k) ans) ans (path.drop 1)

/-- Verify layer `l`: the pair that the next layer signs, and for layer 3 `(nd3, 0)` where `nd3` is the height-8 child of the root. -/
def verifyLayerM (p : HTPos) (sg : ParsedSig) (l : Nat) (msg : Node × Node) :
    OracleComp HashSpec (Option (Node × Node)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  let a ← hQuery (wireHWots l tree lf (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2)
  match decodeHWots l a with
  | none => pure none
  | some (ds, carry) =>
    match auth0Join l (sg.carried (l + 1)) carry with
    | none => pure none
    | some auth0 => do
      let ends ← seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (sg.chainLike (1 + htChainOff l + c))) (htL l) 0
      let la ← repHashM (htLeafExtra l) (wireWotsLeaf l tree lf ends) (wireWotsLeafRep l tree lf)
      let s := shallow l lf
      let path := auth0 :: (List.range (singleLen p l)).map (fun j => sg.node (singleOff p l + j)) ++
        (List.range (htDbl l)).map fun j => sg.node (dblOff l + j)
      let n := htHeight l - s - 1
      let (nd, _) ← htVerifyClimbM l tree n s (leafIdx l lf) (merkleNodeOf (htLeafExtra l) la) 0 path
      if l = 3 then pure (some (nd, 0))
      else pure (some (order (leafIdx l lf / 2 ^ n) nd (path.getD n 0)))

/-- Try the two `authTop` candidates (`b = 0`, then `b = 1` if needed) at the layer-3 root. -/
def verifyTopOptM (pk : PublicKey) (lf3 : Nat) (nd3 : Node) (rem carry : Nat) (authTop0 : Node) :
    OracleComp HashSpec (Option (BitVec 256)) := do
  let idx := leafIdx 3 lf3 / 2 ^ (8 - shallow 3 lf3)
  let q0 := order idx nd3 authTop0
  let raw0 ← htNodeHashM 3 0 0 8 q0.1 q0.2
  if pkRootOf raw0 == pk then pure (some raw0)
  else match authTopJoin rem carry 1 with
    | none => pure none
    | some authTop1 => do
        let q1 := order idx nd3 authTop1
        let raw1 ← htNodeHashM 3 0 0 8 q1.1 q1.2
        pure (some raw1)

/-- Final public-key check after `verifyTopOptM`. -/
def verifyTopM (pk : PublicKey) (lf3 : Nat) (nd3 : Node) (rem carry : Nat) (authTop0 : Node) :
    OracleComp HashSpec Bool := do
  let o ← verifyTopOptM pk lf3 nd3 rem carry authTop0
  pure (match o with | none => false | some raw => pkRootOf raw == pk)

def verifyIdeal (pk : PublicKey) (msg : Message) (sig : Sig) : OracleComp HashSpec Bool := do
  match decodeSig sig with
  | none => pure false
  | some sg => do
    let a ← hQuery (wireHMsg sg.r msg)
    match decodeHMsg a with
    | none => pure false
    | some (gd, carry) => match authTopJoin sg.authTopRem carry 0 with
      | none => pure false
      | some authTop0 => do
        let m0 ← ftsVerifyM gd sg
        match ← verifyLayerM gd.pos sg 0 m0 with
        | none => pure false
        | some m1 => match ← verifyLayerM gd.pos sg 1 m1 with
          | none => pure false
          | some m2 => match ← verifyLayerM gd.pos sg 2 m2 with
            | none => pure false
            | some m3 => match ← verifyLayerM gd.pos sg 3 m3 with
              | none => pure false
              | some (nd3, _) => verifyTopM pk gd.pos.lf3.val nd3 sg.authTopRem carry authTop0

end ShrincsGolfCandidate.S2795.Scheme
