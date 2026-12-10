import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.Match.SkelCodec

/-!
# The scheme: keygen, sign and verify (`SkelScheme.lean`)

`S2795/Scheme.lean` with the new numbers and matched trees. What changes:

* the node above two leaves hashes a nonce too (`wireHN`, 7-bit `step` field), and so does a round-0 owner root;
* a tree is its leaves and a search (`searchM`); the search of the few-time top runs over the round-0 owners;
* the verifier takes the matched bits of a sibling from the node it has computed (`sibAt`, `topJoin`), and rejects unused stream bits (`padOK`);
* the leaf is folded (`Fold`): the opening of layer 3 therefore computes the whole leaf. The verifier checks the rule `FoldOK`;
* as before, the two children of a root go into the message hash of the layer above (`wireHWots`);
* **no layer sends a counter** (it is 0, `htMaxCtr`). The signer offers top pairs of the tree below leaf `l` (the few-time top for layer 0, tree `l - 1`
  for layers 1 to 3) to the message hash of that leaf, until an answer has the carry of the leaf and a word that `skipOK` takes (`fullU`). So it needs the
  sibling leaf of layer `l` (`sibM`) before the search below it. The few-time tops depend on the seed and the position only. The verifier is the old one:
  it hashes the pair that it has computed, with counter 0. In trees 0 to 2 the signer hashes the accepted pair once more for its word; the few-time top
  keeps the answer of its accepting call (`fullUA`).

A failed search below leaf `l` counts as a failure of that leaf (code `l`; the few-time top: code 0): the signer tries another digest. If the search in
the top tree fails, keygen publishes the root over two zero nodes.
-/

namespace ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (joinAns KIND_F_HT KIND_WOTS_LEAF)
open ShrincsGolfCandidate.S2795.Wire (wireCircuit bgsWord1 wireF wireBgsGuard wireBgsMerge wireBgsMerkle wireBgsNode wirePrfHt wireBgsPrf
  wirePrfMsg wireHMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)

/-- Tree node with a nonce. With nonce 0 this is `wireH`, and `wireBgsNode`. -/
def wireHN (layer tree idx height nonce : Nat) (l r : Node) : Query := wireCircuit 1 (by decide) KIND_H_HT layer tree idx height nonce [l, r]
def wireRootN (pos owner nonce : Nat) (l r : Node) : Query := wireCircuit 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 owner) 0 0 nonce [l, r]

/-- Bits of `i`, `n` of them, highest first. -/
def route (n i : Nat) : List Bool := (List.range n).reverse.map i.testBit
/-- Siblings on the way down from the top pair, lowest first, and the nonce. -/
def openPair (p : VT × VT) : List Bool → List Node × Nat
  | [] => ([], 0)
  | b :: bs => let q := (if b then p.2 else p.1).path bs; (q.1 ++ [(if b then p.1 else p.2).val], q.2)
def nodesOf (p : VT × VT) : Node × Node := (p.1.val, p.2.val)

/-! ### Few-time layer -/

def ftsRed (r d st : Nat) (ans : BitVec 256) : Node := if r = 14 ∧ d = 2 ∧ st = 0 then step1NodeOf ans else chainNodeOf ans

def ftsChainM (pos r ow d idx : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | st, steps + 1, nd => do
      let ans ← hQuery (wireBgsGuard pos r ow d idx st nd)
      ftsChainM pos r ow d idx (st + 1) steps (ftsRed r d st ans)

def ftsChainSaveM (pos r ow d idx e : Nat) (nd : Node) : OracleComp HashSpec (Node × Node) := do
  let mid ← ftsChainM pos r ow d idx 0 (cap r d - e) nd
  let fin ← ftsChainM pos r ow d idx (cap r d - e) e mid
  pure (fin, mid)

def ftsNodeM (pos r ow d idx : Nat) (l r' : Node) : OracleComp HashSpec Node := do
  let ans ← hQuery (wireBgsNode pos r ow d idx l r')
  pure (chainNodeOf ans)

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

/-- Climb to the two chain ends of level 0, in every round. -/
def ftsClimbM (pos r ow lf : Nat) (ds : List Nat) : Nat → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, cur => pure (cur, [])
  | d + 1, cur => do
      let ch ← seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0
      let ends := ch.map Prod.fst
      let nxt ← if d = 0 then pure ends
        else seqM (fun p => ftsNodeM pos r ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0
      let (top, eds) ← ftsClimbM pos r ow lf ds d nxt
      pure (top, eds ++ [(ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2])

def ftsOwnerM (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    OracleComp HashSpec ((Node × Node) × Node × List Node) := do
  let lv ← ftsLeavesM seed pos r ow tops (ds.getD 2 0)
  let (top, eds) ← ftsClimbM pos r ow lf ds (roundL r) (lv.map Prod.fst)
  pure ((top.getD 0 0, top.getD 1 0), (lv.getD lf 0).2, eds)

def ftsRoundsM (seed : BitVec 128) (gd : GoodDigest) : Nat → List (Node × Node) → OracleComp HashSpec (List (Node × Node) × Node × List Node)
  | 0, tops => pure (tops, 0, [])
  | r + 1, tops => do
      let os ← seqM (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0
      let o := os.getD (gd.owner r) ((0, 0), 0, [])
      let (t, g, eds) ← ftsRoundsM seed gd r (os.map Prod.fst)
      pure (t, if r = 14 then o.2.1 else g, eds ++ o.2.2)

/-- The few-time top: nonce nodes are the owner roots, at height 0. -/
def ftsCtx (pos : Nat) (tops : List (Node × Node)) : Ctx where
  ask k i n a b := if k = 0 then wireRootN pos i n a b else wireBgsMerkle pos (k - 1) i a b
  lv _ i := tops.getD i 0
def ftsShape (uLog : Nat) : Tr := shape 4 (2 ^ uLog) uLog 0 0

structure FtsOut where
  top : Node × Node
  guard : Node
  edges : List Node
  /-- `uLog` siblings, owner root first. -/
  path : List Node
  nonce : Nat

def ftsVerifyClimbM (pos r ow : Nat) (ds : List Nat) (eds : Nat → Node) : Nat → Nat → Node → OracleComp HashSpec (Node × Node)
  | 0, _, cur => pure (cur, 0)
  | d + 1, idx, cur => do
      let e := ds.getD d 0
      let a ← ftsChainM pos r ow d idx 0 (cap r d) cur
      let b ← ftsChainM pos r ow d (idx ^^^ 1) (cap r d - e) e (eds d)
      let p := order idx a b
      if d = 0 then pure p
      else do
        let nd ← ftsNodeM pos r ow d (idx / 2) p.1 p.2
        ftsVerifyClimbM pos r ow ds eds d (idx / 2) nd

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

/-- `n` hashed levels of a matched tree, from node `cur` at height `k`. `sib k cur`: the sibling at height `k`, given the node next to it. -/
def climbM (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) : Nat → Nat → Nat → Node → OracleComp HashSpec Node
  | 0, _, _, cur => pure cur
  | n + 1, k, idx, cur => do
      let q := order idx cur (sib k cur)
      let ans ← hQuery (ask k (idx / 2) q.1 q.2)
      climbM ask sib n (k + 1) (idx / 2) (merkleNodeOf ans)

def ftsVerifyM (gd : GoodDigest) (p : ParsedSig) : OracleComp HashSpec (Node × Node) := do
  let t ← ftsVerifyRoundsM gd p ROUNDS 0
  let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) (p.non 4) t.1 t.2)
  let h := gd.pos.uLog - 1
  let nd ← climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) h 0 (gd.owner 0) (merkleNodeOf ans)
  pure (order (gd.owner 0 / 2 ^ h) nd (sibAt gd.pos p h nd))

/-! ### Hypertree -/

def coefsM (seed : BitVec 128) (l tree g : Nat) : OracleComp HashSpec (List Nat) := do
  let as ← seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (grpCalls l g) 0
  pure (coefsOf (grpCoefs l g) (joinAns as))

def htChainM (l tree lf ch : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | st, steps + 1, nd => do
      let ans ← hQuery (wireF l tree lf ch st nd)
      htChainM l tree lf ch (st + 1) steps (chainNodeOf ans)

/-! The folded leaf (`midout_1blk`): the last 3 chains absorb the ends of the others in forward, reverse, and middle-out order,
and the leaf hash compresses those 3 ends in 1 SHA-256 block. -/
namespace Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM midOrder midOrder_lt FoldOK)
/-- The pair that the step from height `st` of absorbing chain `c` hashes (`j = c - foldA l ∈ {0, 1, 2}`):
forward (`[0..m-1]`), reverse (`[m-1..0]`), or middle-out (`midOrder m`). -/
def foldIx (l c st : Nat) : Nat :=
  let m := foldM l
  let k := (htW l - 2 - st) % m
  if c = foldA l then k
  else if c = foldA l + 1 then m - 1 - k
  else midOrder m k
theorem foldIx_lt_m {l : Nat} (hm : 0 < foldM l) (c st : Nat) : foldIx l c st < foldM l := by
  unfold foldIx; dsimp only
  have hk : (htW l - 2 - st) % foldM l < foldM l := Nat.mod_lt _ hm
  split_ifs
  · exact hk
  · omega
  · exact midOrder_lt hk
/-- Pair `p` of the ends `es`; a missing end is 0. -/
def pairOf (es : List Node) (p : Nat) : Node × Node := (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)

/-- Step of an absorbing chain: `wireF` with two more nodes in the same block. -/
def wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : Query := wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, t.1, t.2]
/-- Leaf hash over the 3 absorbing ends (1 SHA-256 block: 16 B header + 3 × 16 B ends = 64 B). -/
def wireFoldLeaf (l tree lf : Nat) (es : List Node) : Query := wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 0 es

def foldChainM (l tree lf c : Nat) (es : List Node) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, x => pure x
  | st, n + 1, x => do
      let ans ← hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))
      foldChainM l tree lf c es (st + 1) n (chainNodeOf ans)

/-- The verifier's ordinary chains for the word `ds`, from the sent values `x`. -/
def lowM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (foldA l) 0
/-- Its 3 absorbing chains, with the ends `es` of the ordinary ones. -/
def highM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) (es : List Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) 3 (foldA l)
/-- **The folded leaf**: the leaf node for the word `ds` and the sent values `x`. -/
def foldLeafM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec Node := do
  let es ← lowM l tree lf ds x
  let ts ← highM l tree lf ds x es
  let ans ← hQuery (wireFoldLeaf l tree lf ts)
  pure (merkleNodeOf ans)

end Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)

/-- The signer's leaf, and its chain values for the word `ds`: ordinary chains first, then the 3 absorbing ones. -/
def htLeafM (l tree lf : Nat) (coefs ds : List Nat) : OracleComp HashSpec (Node × List Node) := do
  let cs ← seqM (fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) (foldA l) 0
  let ts ← seqM (fun c => do
    let mid ← Fold.foldChainM l tree lf c (cs.map Prod.fst) 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← Fold.foldChainM l tree lf c (cs.map Prod.fst) (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) 3 (foldA l)
  let ans ← hQuery (Fold.wireFoldLeaf l tree lf (ts.map Prod.fst))
  pure (merkleNodeOf ans, (cs ++ ts).map Prod.snd)

structure Pre where
  lf : Nat
  coefs : List Nat
  nd : Node

def htLeavesM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OracleComp HashSpec (List (Node × List Node)) := do
  let gs ← seqM (fun g => do
    let co ← match pre with
      | some p => if p.lf / 4 = g then pure p.coefs else coefsM seed l tree g
      | none => coefsM seed l tree g
    seqM (fun j => match pre with
      | some p => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds
      | none => htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) (nGrps l) 0
  pure gs.flatten

/-- Node `i` at height `k` below the nonce nodes: a deep leaf at height 0, a shallow one at height 1. -/
def leafAtIdx (l k i : Nat) : Nat := if k = 0 then i else htDeep l + (i - htDeep l / 2)
def htCtx (l tree : Nat) (nds : List Node) : Ctx where
  ask k i n a b := wireHN l tree i (k - 1) n a b
  lv k i := (nds.getD (leafAtIdx l (k - 1) (2 * i)) 0, nds.getD (leafAtIdx l (k - 1) (2 * i + 1)) 0)
def htShape (l : Nat) : Tr := shape l (htDeep l / 2) (htHeight l - 1) 0 0

/-- A whole tree: its leaves, the opened chain values of every leaf, and the two matched children of its root. -/
structure TreeOut where
  nds : List Node
  mids : List (List Node)
  top : Option (VT × VT)

def htTreeM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OracleComp HashSpec TreeOut := do
  let lv ← htLeavesM seed l tree pre ds
  let t ← searchM (htCtx l tree (lv.map Prod.fst)) (htShape l) (htHeight l)
  pure ⟨lv.map Prod.fst, lv.map Prod.snd, t⟩

/-- Way from the root to the nonce node above leaf `lf`. -/
def leafRoute (l lf : Nat) : List Bool := route (pathLen l lf - 1) (leafIdx l lf / 2)
/-- Path of leaf `lf`, sibling leaf first, and the nonce. -/
def authPath (l lf : Nat) (nds : List Node) (p : VT × VT) : List Node × Nat :=
  let o := openPair p (leafRoute l lf)
  (nds.getD (leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1)) 0 :: o.1, o.2)

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeM (skSeedOf sk) 3 0 none []
  let p := (t.top.map nodesOf).getD (0, 0)
  let ans ← hQuery (wireHN 3 0 0 8 0 p.1 p.2)
  pure (pkRootOf ans)

/-! ### Signing -/

structure LayerOut where
  ctr : Nat
  nonce : Nat
  chains : List Node
  path : List Node
  top : Node × Node

/-- The top tree, built once per signature. -/
structure Top where
  nds : List Node
  pair : VT × VT

/-- The tree context `c` with the message hash of leaf `lf` of layer `l` as its root call, at height `K`. -/
def upCtx (c : Ctx) (K l tree lf : Nat) : Ctx := ⟨fun k i n a b => if k = K then wireHWots l tree lf 0 a b else c.ask k i n a b, c.lv⟩
/-- Accepted: the answer has the carry `cr` and a word that `ok` takes. Refused: the carry, and a word that `ok` does not take. -/
def accU (ok : List Nat → Bool) (l cr : Nat) : Judge := ⟨fun a => (decodeHWotsTarget l cr a).any ok, fun a => (decodeHWotsTarget l cr a).any fun ds => !ok ds⟩

/-- Sibling of the signed leaf of layer `l`, and the coefficients of its group (layer 3: from the top tree, no coefficients). -/
def sibM (seed : BitVec 128) (t3 : Top) (p : HTPos) (l : Nat) : OracleComp HashSpec Pre :=
  if l = 3 then pure ⟨p.leafAt 3 ^^^ 1, [], (authPath 3 (p.leafAt 3) t3.nds t3.pair).1.getD 0 0⟩
  else do
    let co ← coefsM seed l (htTree l p.nat) (p.leafAt l / 4)
    let x ← htLeafM l (htTree l p.nat) (p.leafAt l ^^^ 1) co []
    pure ⟨p.leafAt l ^^^ 1, co, x.1⟩

/-- `lastM` that returns the accepted pair with the answer of its message call. -/
def _root_.ShrincsGolfCandidate.S2769.lastMA (c : Ctx) (A : Judge) (k : Nat) : Nat → List (VT × VT) → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | _, [] => pure none
  | j, p :: ps => do
    let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
    if A a then pure (some (p, a)) else if A.stop j a then pure none else lastMA c A k (A.left j a) ps

/-- `tryM` that returns the accepted pair with the answer of its message call. -/
def _root_.ShrincsGolfCandidate.S2769.tryMA (c : Ctx) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))) (b : Nat) (tl tr : Tr) (k : Nat) :
    Nat → Nat → Half → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | 0, _, _ => pure none
  | n + 1, j, H => do
    let x ← fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H
    match x.2.q with
    | [] => rest j x.2
    | p :: q => do
      let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
      if A a then pure (some (p, a)) else if A.stop j a then pure none else tryMA c A rest b tl tr k n (A.left j a) { x.2 with q := q }

/-- `restU` that returns the accepted pair with the answer of its message call. -/
def _root_.ShrincsGolfCandidate.S2769.restUA (c : Ctx) (A : Judge) (b n : Nat) (tl tr : Tr) (k j : Nat) (h : Half) : OracleComp HashSpec (Option ((VT × VT) × BitVec 256)) :=
  if h.l.clean && h.r.clean then do
    let L ← batchM c tl (k - 1) 0 h.l
    let R ← batchM c tr (k - 1) 1 h.r
    lastMA c A k j (((pairs b L.2 R.2).filter (newPair h)).take (n - (pairs b h.xs h.ys).length))
  else pure none

/-- **`fullU` with the answer of its accepting message call**: the same calls as `fullU` (`fullUA_fst`), no call again. -/
def _root_.ShrincsGolfCandidate.S2769.fullUA (c : Ctx) (A : Judge) : Tr → Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | .tip _, _ => pure none
  | .join b n tl tr, k => tryMA c A (restUA c A b n tl tr k) b tl tr k n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩

theorem _root_.ShrincsGolfCandidate.S2769.lastMA_fst (c : Ctx) (A : Judge) (k : Nat) :
    ∀ j ps, Option.map Prod.fst <$> lastMA c A k j ps = lastM c A k j ps
  | _, [] => by simp only [lastMA, lastM, map_pure, Option.map_none]
  | j, p :: ps => by
    simp only [lastMA, lastM, map_bind]
    refine bind_congr fun a => ?_
    split_ifs
    · simp only [map_pure, Option.map_some]
    · simp only [map_pure, Option.map_none]
    · exact lastMA_fst c A k _ ps

theorem _root_.ShrincsGolfCandidate.S2769.tryMA_fst (c : Ctx) (A : Judge) (restA : Nat → Half → OracleComp HashSpec (Option ((VT × VT) × BitVec 256)))
    (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) (hr : ∀ j H, Option.map Prod.fst <$> restA j H = rest j H) (b : Nat) (tl tr : Tr) (k : Nat) :
    ∀ n j H, Option.map Prod.fst <$> tryMA c A restA b tl tr k n j H = tryM c A rest b tl tr k n j H
  | 0, _, _ => by simp only [tryMA, tryM, map_pure, Option.map_none]
  | n + 1, j, H => by
    simp only [tryMA, tryM, map_bind]
    refine bind_congr fun x => ?_
    rcases x with ⟨ok, x⟩
    rcases x with ⟨xl, xr, xs, ys, qs⟩
    cases qs with
    | nil => exact hr _ _
    | cons p q =>
      simp only [map_bind]
      refine bind_congr fun a => ?_
      split_ifs
      · simp only [map_pure, Option.map_some]
      · simp only [map_pure, Option.map_none]
      · exact tryMA_fst c A restA rest hr b tl tr k n _ _

theorem _root_.ShrincsGolfCandidate.S2769.fullUA_fst (c : Ctx) (A : Judge) : ∀ t k, Option.map Prod.fst <$> fullUA c A t k = fullU c A t k
  | .tip _, _ => by simp only [fullUA, fullU, map_pure, Option.map_none]
  | .join b n tl tr, k => by
    simp only [fullUA, fullU, searchU]
    refine tryMA_fst c A _ _ (fun j H => ?_) b tl tr k n SKIP_K _
    simp only [restUA, restU]
    split_ifs
    · simp only [map_bind]
      exact bind_congr fun L => bind_congr fun R => lastMA_fst c A k j _
    · simp only [map_pure, Option.map_none]

/-- **The few-time top**, signed by leaf `p.leafAt 0` of layer 0; `up` is the sibling of that leaf. Its tops depend on the seed and the position only.
Returns the few-time part and the word of the leaf, or `none` (code 0). -/
def ftsSignM (seed : BitVec 128) (gd : GoodDigest) (up : Pre) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 up.nd).2
  let t ← fullUA (upCtx (ftsCtx gd.pos.nat tops) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog
  match t with
  | none => pure none
  | some (q, a) =>
      let o := openPair q (route gd.pos.uLog (gd.owner 0))
      pure (some (⟨nodesOf q, g, eds, o.1, o.2⟩, (decodeHWotsTarget 0 cr a).getD []))

/-- **Tree `l`, 0 to 2**, opened for the word `ds`; `up` is the sibling leaf of layer `l + 1`. Returns the layer and the word of the leaf above,
or the code `l + 1`. -/
def signTreeM (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : OracleComp HashSpec (Nat ⊕ (LayerOut × List Nat)) := do
  let lv ← htLeavesM seed l (htTree l p.nat) (some pre) ds
  let cr := (auth0Strip (l + 1) up.nd).2
  let t ← fullU (upCtx (htCtx l (htTree l p.nat) (lv.map Prod.fst)) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
    (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  match t with
  | none => pure (.inl (l + 1))
  | some q => do
      let a ← hQuery (wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val)
      let path := authPath l (p.leafAt l) (lv.map Prod.fst) q
      pure (.inr (⟨ctr, path.2, (lv.map Prod.snd).getD (p.leafAt l) [], path.1, nodesOf q⟩, (decodeHWotsTarget (l + 1) cr a).getD []))

/-- Layer 3, opened for the word `ds`. -/
def signTopM (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) : OracleComp HashSpec LayerOut := do
  let co ← coefsM seed 3 0 (p.leafAt 3 / 4)
  let x ← htLeafM 3 0 (p.leafAt 3) co ds
  let path := authPath 3 (p.leafAt 3) t3.nds t3.pair
  pure ⟨0, path.2, x.2, path.1, (0, 0)⟩

/-- Path nodes in slot order: few-time top, then each layer without its sibling leaf; layer 3 also without its top node. -/
def sentNodes (f : FtsOut) (o : Nat → LayerOut) : List Node :=
  f.path ++ (o 0).path.drop 1 ++ (o 1).path.drop 1 ++ (o 2).path.drop 1 ++ ((o 3).path.drop 1).dropLast

def mkSig (r : RVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : ParsedSig where
  r := r
  ctr l := (o l.val).ctr
  nonce t := if t.val < 4 then (o t.val).nonce else f.nonce
  authTopRem := (authTopStrip ((o 3).path.getLastD 0)).1
  auth0Rem l := (auth0Strip l.val ((o l.val).path.getD 0 0)).1
  guard := f.guard
  chains i := (f.edges ++ (o 0).chains ++ (o 1).chains ++ (o 2).chains ++ (o 3).chains).getD i.val 0
  hi j := ((sentNodes f o).getD j.val 0).toNat / 2 ^ 120
  stream := streamOf p (sentNodes f o)

/-- Top sibling of leaf `lf3` in the top tree. -/
def topSib (t3 : Top) (lf3 : Nat) : Node := (authPath 3 lf3 t3.nds t3.pair).1.getLastD 0

/-- One attempt for an accepted digest: the signature, or the code of the failure: 0 few-time top, `l + 1` search in tree `l`.
Each sibling leaf is made before the search below it. -/
def signAttemptM (seed : BitVec 128) (t3 : Top) (r : RVal) (gd : GoodDigest) : OracleComp HashSpec (Nat ⊕ Sig) := do
  let s0 ← sibM seed t3 gd.pos 0
  match ← ftsSignM seed gd s0 with
  | none => pure (.inl 0)
  | some (f, d0) => do
      let s1 ← sibM seed t3 gd.pos 1
      match ← signTreeM seed gd.pos 0 0 s0 s1 d0 with
      | .inl c => pure (.inl c)
      | .inr (o0, d1) => do
        let s2 ← sibM seed t3 gd.pos 2
        match ← signTreeM seed gd.pos 1 0 s1 s2 d1 with
        | .inl c => pure (.inl c)
        | .inr (o1, d2) => do
          let s3 ← sibM seed t3 gd.pos 3
          match ← signTreeM seed gd.pos 2 0 s2 s3 d2 with
          | .inl c => pure (.inl c)
          | .inr (o2, d3) => do
            let o3 ← signTopM seed t3 gd.pos d3
            pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))

def signLoopM (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rej, bad3, bad2 => do
      let ans ← hQuery (wireHMsg (rAt r0 trial) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopM seed msg t3 r0 fuel (trial + 1) rej bad3 bad2
      | some gd =>
          let lf3 := gd.pos.lf3.val
          let lf2 := gd.pos.lf2.val
          if bad3.contains lf3 || bad2.contains (lf3, lf2) then signLoopM seed msg t3 r0 fuel (trial + 1) rej bad3 bad2
          else match ← signAttemptM seed t3 (rAt r0 trial) gd with
            | .inr sig => pure (some sig)
            | .inl l =>
                let b3 := if l = 3 then lf3 :: bad3 else bad3
                let b2 := if l = 2 then (lf3, lf2) :: bad2 else bad2
                if 3 < l then pure none
                else if rej + 1 > REJ_CAP then pure none
                else signLoopM seed msg t3 r0 fuel (trial + 1) (rej + 1) b3 b2

def signWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let t ← htTreeM (skSeedOf sk) 3 0 none []
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopM (skSeedOf sk) msg ⟨t.nds, p⟩ (rOfAns a) fuel 0 0 [] []

def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuel M_FTS sk msg

/-! ### Verification -/

def htChainOff : Nat → Nat | 0 => 46 | l + 1 => htChainOff l + htL l
theorem htChainOff_four : htChainOff 4 = N_CHAINS := by decide

/-- Verify layer `l`: the pair that the next layer signs, and for layer 3 `(nd, 0)` where `nd` is the height-8 child of the root. -/
def verifyLayerM (p : HTPos) (sg : ParsedSig) (l : Nat) (msg : Node × Node) : OracleComp HashSpec (Option (Node × Node)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  let a ← hQuery (wireHWots l tree lf (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2)
  match decodeHWots l a with
  | none => pure none
  | some (ds, carry) =>
    if ¬ FoldOK l ds then pure none else
    match auth0Join l (sg.carried l) carry with
    | none => pure none
    | some auth0 => do
      let la ← Fold.foldLeafM l tree lf ds (fun c => sg.chainLike (1 + htChainOff l + c))
      let s := shallow l lf
      let i := leafIdx l lf
      let q := order i la auth0
      let ans ← hQuery (wireHN l tree (i / 2) s (sg.non l) q.1 q.2)
      let n := pathLen l lf - 2
      let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt p sg (laySlot p l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
      if l = 3 then pure (some (nd, 0))
      else pure (some (order (i / 2 ^ (n + 1)) nd (sibAt p sg (laySlot p l + n) nd)))

/-- Try each candidate `b ∈ bs` for the omitted `log2(K_TOP)` bits of layer 3's top sibling against `pk`. -/
def tryTopM (pk : PublicKey) (idx : Nat) (nd : Node) (rem carry : Nat) : List Nat → OracleComp HashSpec Bool
  | [] => pure false
  | b :: bs => match authTopJoin rem carry b with
    | none => pure false
    | some v => do
        let t := order idx nd (topJoin v nd)
        let raw ← hQuery (wireHN 3 0 0 8 0 t.1 t.2)
        if pkRootOf raw == pk then pure true else tryTopM pk idx nd rem carry bs

/-- Layer 3 root check (`k_top = 3`: try `b = 0, 1, 2`). -/
def verifyTopM (pk : PublicKey) (lf3 : Nat) (nd : Node) (rem carry : Nat) : OracleComp HashSpec Bool :=
  tryTopM pk (leafIdx 3 lf3 / 2 ^ (pathLen 3 lf3 - 1)) nd rem carry [0, 1, 2]

def verifyIdeal (pk : PublicKey) (msg : Message) (sig : Sig) : OracleComp HashSpec Bool := do
  match decodeSig sig with
  | none => pure false
  | some sg => do
    let a ← hQuery (wireHMsg sg.r msg)
    match decodeHMsg a with
    | none => pure false
    | some (gd, carry) => match authTopJoin sg.authTopRem carry 0 with
      | none => pure false
      | some _ =>
        if !padOK gd.pos sg then pure false
        else do
          let m0 ← ftsVerifyM gd sg
          match ← verifyLayerM gd.pos sg 0 m0 with
          | none => pure false
          | some m1 => match ← verifyLayerM gd.pos sg 1 m1 with
            | none => pure false
            | some m2 => match ← verifyLayerM gd.pos sg 2 m2 with
              | none => pure false
              | some m3 => match ← verifyLayerM gd.pos sg 3 m3 with
                | none => pure false
                | some (nd3, _) => verifyTopM pk gd.pos.lf3.val nd3 sg.authTopRem carry

end ShrincsGolfCandidate.S2769.Scheme
