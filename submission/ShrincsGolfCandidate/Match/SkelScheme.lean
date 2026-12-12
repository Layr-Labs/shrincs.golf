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
* **no layer sends a counter** (it is 0, `htMaxCtr`). The signer offers top pairs of tree `l` (0 to 2) to the message hash of the leaf above, until an
  answer has the carry of that leaf and a word that `skipOK` takes (`fullU`). So it needs the sibling leaf of layer `l + 1` (`sibM`) before the search in
  tree `l`. **The few-time top does the same for layer 0** (`ftsOfferM`, at most `mTop 4` offers). The verifier is the old one: it hashes the pair that it
  has computed, with counter 0. The signer hashes the accepted pair once more for its word.

A failed search in the few-time top counts as a failure of leaf 0 (code 0), a failed search in tree `l` as a failure of the leaf above (code `l + 1`): the
signer tries another digest. If the search in the top tree fails, keygen publishes the root over two zero nodes and the signer returns `none`.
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
/-- 96-bit salt message hash: zero-extends the 96-bit salt to 97 bits and reuses `S2795.Wire.wireHMsg`. -/
def wireHMsg96 (r : RVal) (msg : Message) : Query := wireHMsg (r.setWidth 97) msg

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

/-- The few-time top with its first pair, no offers. **The signer does not use it** (it uses `ftsOfferM`); `SkelCorrRange.ftsSignM_made` and
`UnsentSignTree.eval_fts` still name it. -/
def ftsSignM (seed : BitVec 128) (gd : GoodDigest) : OracleComp HashSpec (Option FtsOut) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let t ← searchM (ftsCtx gd.pos.nat tops) (ftsShape gd.pos.uLog) gd.pos.uLog
  pure (t.map fun p => let o := openPair p (route gd.pos.uLog (gd.owner 0)); ⟨nodesOf p, g, eds, o.1, o.2⟩)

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

/-! The folded leaf (`FoldLeaf.lean`): the last 7 chains absorb the ends of the others. -/
namespace Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
/-- The pair that the step from height `st` of absorbing chain `c` hashes (staggered cyclic offsets `0, 3, 6` mod `foldM l`). -/
def foldIx (l c st : Nat) : Nat := (3 * (c - foldA l) + (htW l - 2 - st)) % foldM l
/-- Pair `p` of the ends `es`; a missing end is 0. -/
def pairOf (es : List Node) (p : Nat) : Node × Node := (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)

/-- Step of an absorbing chain: `wireF` with two more nodes in the same block. -/
def wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : Query := wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, t.1, t.2]
/-- Leaf hash with a 7-bit nonce over the 3 absorbing ends: 1 SHA-256 block (H0-LN). -/
def wireFoldLeafN (l tree lf nonce : Nat) (es : List Node) : Query :=
  wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 nonce [es.getD 0 0, es.getD 1 0, es.getD 2 0]

def foldChainM (l tree lf c : Nat) (es : List Node) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, x => pure x
  | st, n + 1, x => do
      let ans ← hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))
      foldChainM l tree lf c es (st + 1) n (chainNodeOf ans)

def foldChainAllM (l tree lf c : Nat) (es : List Node) : Nat → Nat → Node → OracleComp HashSpec (Node × List Node)
  | _, 0, x => pure (x, [x])
  | st, n + 1, x => do
      let ans ← hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))
      let (fin, rest) ← foldChainAllM l tree lf c es (st + 1) n (chainNodeOf ans)
      pure (fin, x :: rest)

/-- The verifier's ordinary chains for the word `ds`, from the sent values `x`. -/
def lowM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (foldA l) 0
/-- Its absorbing chains, with the ends `es` of the ordinary ones. -/
def highM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) (es : List Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) 3 (foldA l)
/-- **The folded leaf with nonce**: the leaf node for nonce `nonce`, word `ds`, and sent values `x`. -/
def foldLeafNM (l tree lf nonce : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec Node := do
  let es ← lowM l tree lf ds x
  let ts ← highM l tree lf ds x es
  let ans ← hQuery (wireFoldLeafN l tree lf nonce ts)
  pure (merkleNodeOf ans)

end Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)

def htChainAllM (l tree lf ch : Nat) : Nat → Nat → Node → OracleComp HashSpec (Node × List Node)
  | _, 0, nd => pure (nd, [nd])
  | st, steps + 1, nd => do
      let ans ← hQuery (wireF l tree lf ch st nd)
      let (fin, rest) ← htChainAllM l tree lf ch (st + 1) steps (chainNodeOf ans)
      pure (fin, nd :: rest)

/-- The 3 absorbing chain tips of a leaf (no leaf hash yet: the search tips hash them with nonces). -/
def htLeafTipsM (l tree lf : Nat) (coefs : List Nat) : OracleComp HashSpec (List Node) := do
  let es ← seqM (fun c => htChainM l tree lf c 0 (htW l - 1) (startOf coefs lf c)) (foldA l) 0
  seqM (fun c => Fold.foldChainM l tree lf c es 0 (htW l - 1) (startOf coefs lf c)) 3 (foldA l)

/-- The 3 absorbing chain tips AND all intermediate chain values of the active leaf (zero extra oracle queries). -/
def htLeafSaveAllM (l tree lf : Nat) (coefs : List Nat) : OracleComp HashSpec (List Node × List (List Node)) := do
  let cs ← seqM (fun c => htChainAllM l tree lf c 0 (htW l - 1) (startOf coefs lf c)) (foldA l) 0
  let es := cs.map Prod.fst
  let ts ← seqM (fun c => Fold.foldChainAllM l tree lf c es 0 (htW l - 1) (startOf coefs lf c)) 3 (foldA l)
  pure (ts.map Prod.fst, (cs ++ ts).map Prod.snd)

/-- Extract the opened chain values for word `ds` from the saved chain history `allVals`. -/
def extractMids (l : Nat) (allVals : List (List Node)) (ds : List Nat) : List Node :=
  (List.range (htL l)).map fun c => (allVals.getD c []).getD (htW l - 1 - ds.getD c 0) 0

/-- Open a single leaf for word `ds` (chain openings only, no leaf hash; used by `signTopM`). -/
def htLeafOpenM (l tree lf : Nat) (coefs ds : List Nat) : OracleComp HashSpec (List Node) := do
  let cs ← seqM (fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) (foldA l) 0
  let ts ← seqM (fun c => do
    let mid ← Fold.foldChainM l tree lf c (cs.map Prod.fst) 0 (htW l - 1 - ds.getD c 0) (startOf coefs lf c)
    let fin ← Fold.foldChainM l tree lf c (cs.map Prod.fst) (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)) 3 (foldA l)
  pure ((cs ++ ts).map Prod.snd)

/-- Compute the 3 absorbing chain tips of every leaf in tree `(l, tree)`, saving all intermediate chain values for `saveLf`. -/
def htLeavesM (seed : BitVec 128) (l tree : Nat) (saveLf : Option Nat) : OracleComp HashSpec (List (List Node) × List (List Node)) := do
  let gs ← seqM (fun g => do
    let co ← coefsM seed l tree g
    seqM (fun j =>
      let lf := 4 * g + j
      if saveLf == some lf then htLeafSaveAllM l tree lf co
      else do let ts ← htLeafTipsM l tree lf co; pure (ts, [])) (grpLeaves l g) 0) (nGrps l) 0
  let flat := gs.flatten
  pure (flat.map Prod.fst, match saveLf with | some lf => (flat.getD lf ([], [])).2 | none => [])

/-- Leaf index at tip `(k, i)`: deep leaves sit at height 0 (`i < htDeep l`), shallow leaves at height 1 (`htDeep l / 2 ≤ i`). -/
def leafAtIdx (l k i : Nat) : Nat := if k = 0 then i else htDeep l + (i - htDeep l / 2)
def isLeafTip (l k i : Nat) : Bool := decide (k = 0 ∨ (k = 1 ∧ htDeep l / 2 ≤ i))
def htCtx (l tree : Nat) (tips : List (List Node)) : Ctx where
  ask k i n a b :=
    if isLeafTip l k i then Fold.wireFoldLeafN l tree (leafAtIdx l k i) n (tips.getD (leafAtIdx l k i) [])
    else wireHN l tree i (k - 1) 0 a b
  lv _ _ := (0, 0)
def htShape (l : Nat) : Tr := shape l (htDeep l) (htHeight l) 0 0

/-- A whole tree: its leaf tips and the two matched children of its root. -/
structure TreeOut where
  tips : List (List Node)
  top : Option (VT × VT)

def htTreeM (seed : BitVec 128) (l tree : Nat) : OracleComp HashSpec TreeOut := do
  let (tips, _) ← htLeavesM seed l tree none
  let t ← searchM (htCtx l tree tips) (htShape l) (htHeight l)
  pure ⟨tips, t⟩

/-- Way from the root down to the leaf tip `lf`. -/
def leafRoute (l lf : Nat) : List Bool := route (pathLen l lf) (leafIdx l lf)
/-- Path of leaf `lf` (sibling leaf `auth0` first) and its leaf nonce. -/
def authPath (l lf : Nat) (p : VT × VT) : List Node × Nat :=
  openPair p (leafRoute l lf)

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeM (skSeedOf sk) 3 0
  let p := (t.top.map nodesOf).getD (0, 0)
  let ans ← hQuery (wireHN 3 0 0 8 0 p.1 p.2)
  pure (pkRootOf ans)

/-! ### Signing (Top-Down: T2 -> T1 -> T0 -> FTS -> signTopM) -/

structure LayerOut where
  ctr : Nat
  nonce : Nat
  chains : List Node
  path : List Node
  top : Node × Node

/-- Cached result of a succeeded tree `l` (layers 2 or 1), reusable for any leaf below it. -/
structure TreeCache where
  pair : VT × VT
  dsUp : List Nat

/-- Output of signing tree `l` (layers 2, 1, 0) before its own WOTS word `ds` is known. -/
structure TreeSignOut where
  pair : VT × VT
  saved : Option (List (List Node))
  dsUp : List Nat

/-- The top tree, built once per signature. -/
structure Top where
  pair : VT × VT

/-- The tree context `c` with the message hash of leaf `lf` of layer `l` as its root call, at height `K`. -/
def upCtx (c : Ctx) (K l tree lf : Nat) : Ctx := ⟨fun k i n a b => if k = K then wireHWots l tree lf 0 a b else c.ask k i n a b, c.lv⟩
/-- Accepted: the answer has the carry `cr` and a word that `ok` takes. Refused: the carry, and a word that `ok` does not take. -/
def accU (ok : List Nat → Bool) (l cr : Nat) : Judge := ⟨fun a => (decodeHWotsTarget l cr a).any ok, fun a => (decodeHWotsTarget l cr a).any fun ds => !ok ds⟩

/-- **The few-time top**, opened on the route of `gd`. It offers its top pairs to the message hash of leaf `lf0` of layer 0, with counter 0 (`fullU`, at most
`mTop 4` offers), until an answer has the carry of the sibling leaf `sib` and a word that `skipOK 0` takes; then it hashes the accepted pair once more for
its word. `none`: the search failed, a failure of leaf `lf0`. -/
def ftsOfferM (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let t ← fullU (upCtx (ftsCtx gd.pos.nat tops) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog
  match t with
  | none => pure none
  | some q => do
      let a ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val)
      let o := openPair q (route gd.pos.uLog (gd.owner 0))
      pure (some (⟨nodesOf q, g, eds, o.1, o.2⟩, (decodeHWotsTarget 0 cr a).getD []))

/-- **Tree `l`, 2 down to 0**, saving the active leaf's chains and offering top pairs to leaf `l + 1` using its already-known `auth0Up`.
Returns the tree output (`pair`, `some saved`, `dsUp`), or the failure code `l + 1`. -/
def signTreeM (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) : OracleComp HashSpec (Nat ⊕ TreeSignOut) := do
  let (tips, saved) ← htLeavesM seed l (htTree l p.nat) (some (p.leafAt l))
  let cr := (auth0Strip (l + 1) auth0Up).2
  let t ← fullU (upCtx (htCtx l (htTree l p.nat) tips) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)))
    (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  match t with
  | none => pure (.inl (l + 1))
  | some q => do
      let a ← hQuery (wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val)
      pure (.inr ⟨q, some saved, (decodeHWotsTarget (l + 1) cr a).getD []⟩)

/-- Open layer `l` (`l < 3`) for word `ds`: zero oracle queries if `saved` is present, else `coefsM + htLeafOpenM`. -/
def openLayerM (seed : BitVec 128) (p : HTPos) (l : Nat) (t : TreeSignOut) (ds : List Nat) : OracleComp HashSpec LayerOut :=
  match t.saved with
  | some sv =>
    let path := authPath l (p.leafAt l) t.pair
    pure ⟨0, path.2, extractMids l sv ds, path.1, nodesOf t.pair⟩
  | none => do
    let co ← coefsM seed l (htTree l p.nat) (p.leafAt l / 4)
    let chains ← htLeafOpenM l (htTree l p.nat) (p.leafAt l) co ds
    let path := authPath l (p.leafAt l) t.pair
    pure ⟨0, path.2, chains, path.1, nodesOf t.pair⟩

/-- Reuse a cached tree result if present, otherwise run `signTreeM`. -/
def getTreeM (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) (cache : Option TreeCache) : OracleComp HashSpec (Nat ⊕ TreeSignOut) :=
  match cache with
  | some tc => pure (.inr ⟨tc.pair, none, tc.dsUp⟩)
  | none => signTreeM seed p l auth0Up

/-- Layer 3, opened for the word `ds`. -/
def signTopM (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) : OracleComp HashSpec LayerOut := do
  let co ← coefsM seed 3 0 (p.leafAt 3 / 4)
  let chains ← htLeafOpenM 3 0 (p.leafAt 3) co ds
  let path := authPath 3 (p.leafAt 3) t3.pair
  pure ⟨0, path.2, chains, path.1, (0, 0)⟩

/-- Path nodes in slot order: few-time top, then each layer without its sibling leaf; layer 3 also without its top node. -/
def sentNodes (f : FtsOut) (o : Nat → LayerOut) : List Node :=
  f.path ++ (o 0).path.drop 1 ++ (o 1).path.drop 1 ++ (o 2).path.drop 1 ++ ((o 3).path.drop 1).dropLast

def mkSig (r : RVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : ParsedSig where
  r := r
  ctr l := (o l.val).ctr
  nonce t := if t.val < 4 then (o t.val).nonce % mNonce t.val else f.nonce
  authTopRem := (authTopStrip ((o 3).path.getLastD 0)).1
  auth0Rem l := (auth0Strip l.val ((o l.val).path.getD 0 0)).1
  guard := f.guard
  chains i := (f.edges ++ (o 0).chains ++ (o 1).chains ++ (o 2).chains ++ (o 3).chains).getD i.val 0
  hi j := ((sentNodes f o).getD j.val 0).toNat / 2 ^ 120
  stream := streamOf p (sentNodes f o) (o 1).nonce (o 3).nonce

/-- Top sibling of leaf `lf3` in the top tree. -/
def topSib (t3 : Top) (lf3 : Nat) : Node := (authPath 3 lf3 t3.pair).1.getLastD 0

/-- One attempt for an accepted digest, **top-down** (`T2 -> T1 -> T0 -> FTS -> openLayerM/signTopM`), reusing cached `c2`/`c1` trees if present.
Returns the signature, or `(failLayer, newT2?, newT1?)`. -/
def signAttemptM (seed : BitVec 128) (t3 : Top) (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) :
    OracleComp HashSpec ((Nat × Option TreeCache × Option TreeCache) ⊕ Sig) := do
  let a3 := (authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0
  match ← getTreeM seed gd.pos 2 a3 c2 with
  | .inl c => pure (.inl (c, none, none))
  | .inr t2 => do
    let tc2 : TreeCache := ⟨t2.pair, t2.dsUp⟩
    let a2 := (authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0
    match ← getTreeM seed gd.pos 1 a2 c1 with
    | .inl c => pure (.inl (c, some tc2, none))
    | .inr t1 => do
      let tc1 : TreeCache := ⟨t1.pair, t1.dsUp⟩
      let a1 := (authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0
      match ← signTreeM seed gd.pos 0 a1 with
      | .inl c => pure (.inl (c, some tc2, some tc1))
      | .inr t0 => do
        let a0 := (authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0
        match ← ftsOfferM seed gd a0 with
        | none => pure (.inl (0, some tc2, some tc1))
        | some (f, d0) => do
          let o3 ← signTopM seed t3 gd.pos t2.dsUp
          let o2 ← openLayerM seed gd.pos 2 t2 t1.dsUp
          let o1 ← openLayerM seed gd.pos 1 t1 t0.dsUp
          let o0 ← openLayerM seed gd.pos 0 t0 d0
          pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))

def signLoopM (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → List (Nat × TreeCache) → List ((Nat × Nat) × TreeCache) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _, _, _, _ => pure none
  | fuel + 1, trial, rej, bad3, bad2, c2, c1 => do
      let ans ← hQuery (wireHMsg96 (rAt r0 trial) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopM seed msg t3 r0 fuel (trial + 1) rej bad3 bad2 c2 c1
      | some gd =>
          let lf3 := gd.pos.lf3.val
          let lf2 := gd.pos.lf2.val
          if bad3.contains lf3 || bad2.contains (lf3, lf2) then signLoopM seed msg t3 r0 fuel (trial + 1) rej bad3 bad2 c2 c1
          else match ← signAttemptM seed t3 (c2.lookup lf3) (c1.lookup (lf3, lf2)) (rAt r0 trial) gd with
            | .inr sig => pure (some sig)
            | .inl (l, tc2?, tc1?) =>
                let b3 := if l = 3 then lf3 :: bad3 else bad3
                let b2 := if l = 2 then (lf3, lf2) :: bad2 else bad2
                let c2' := match tc2? with | some tc => (lf3, tc) :: c2 | none => c2
                let c1' := match tc1? with | some tc => ((lf3, lf2), tc) :: c1 | none => c1
                if 3 < l then pure none
                else if rej + 1 > REJ_CAP then pure none
                else signLoopM seed msg t3 r0 fuel (trial + 1) (rej + 1) b3 b2 c2' c1'

def signWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let t ← htTreeM (skSeedOf sk) 3 0
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopM (skSeedOf sk) msg ⟨p⟩ (rOfAns a) fuel 0 0 [] [] [] []

def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuel M_FTS sk msg

/-! ### Verification -/

def htChainOff : Nat → Nat | 0 => 46 | l + 1 => htChainOff l + htL l
theorem htChainOff_four : htChainOff 4 = N_CHAINS := by decide

/-- Verify layer `l`: the pair that the next layer signs, and for layer 3 the public key. -/
def verifyLayerM (p : HTPos) (sg : ParsedSig) (authTop l : Nat) (msg : Node × Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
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
      let la ← Fold.foldLeafNM l tree lf (nonFull p sg l) ds (fun c => sg.chainLike (1 + htChainOff l + c))
      let s := shallow l lf
      let i := leafIdx l lf
      let q := order i la auth0
      let ans ← hQuery (wireHN l tree (i / 2) s 0 q.1 q.2)
      let n := pathLen l lf - 2
      let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt p sg (laySlot p l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
      let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin authTop nd else sibAt p sg (laySlot p l + n) nd)
      if l = 3 then do
        let raw ← hQuery (wireHN 3 tree 0 8 0 t.1 t.2)
        pure (some ((0, 0), pkRootOf raw))
      else pure (some (t, 0))

def verifyIdeal (pk : PublicKey) (msg : Message) (sig : Sig) : OracleComp HashSpec Bool := do
  match decodeSig sig with
  | none => pure false
  | some sg => do
    let a ← hQuery (wireHMsg96 sg.r msg)
    match decodeHMsg a with
    | none => pure false
    | some (gd, carry) => match authTopJoin sg.authTopRem carry with
      | none => pure false
      | some authTop =>
        if !padOK gd.pos sg then pure false
        else do
          let m0 ← ftsVerifyM gd sg
          match ← verifyLayerM gd.pos sg authTop 0 m0 with
          | none => pure false
          | some (m1, _) => match ← verifyLayerM gd.pos sg authTop 1 m1 with
            | none => pure false
            | some (m2, _) => match ← verifyLayerM gd.pos sg authTop 2 m2 with
              | none => pure false
              | some (m3, _) => match ← verifyLayerM gd.pos sg authTop 3 m3 with
                | none => pure false
                | some (_, pk') => pure (pk' == pk)

end ShrincsGolfCandidate.S2769.Scheme
