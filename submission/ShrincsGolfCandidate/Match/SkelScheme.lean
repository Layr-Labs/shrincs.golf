import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.Match.SkelCodec

/-! # The quarter-nonce scheme
The top tree is fixed once. Each lower tree offers pairs against its parent's
selected sibling leaf. Only after the last offer succeeds do we read the
chain openings for the accepted words. -/

namespace ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (joinAns KIND_F_HT KIND_WOTS_LEAF)
open ShrincsGolfCandidate.S2795.Wire (wireCircuit bgsWord1 wireF wireBgsGuard wireBgsMerge wireBgsMerkle wireBgsNode wirePrfHt wireBgsPrf
  wirePrfMsg wireHMsg wireHWots wireHRep)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)

/-- Internal HT and owner calls always pass zero. -/
def wireHN (layer tree idx height nonce : Nat) (l r : Node) : Query := wireCircuit 1 (by decide) KIND_H_HT layer tree idx height nonce [l, r]
def wireRootN (pos owner nonce : Nat) (l r : Node) : Query := wireCircuit 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 owner) nonce 0 0 [l, r]

/-- Only the round-0 depth-two node uses a nonzero step. -/
def wireQuarterN (pos ow idx nonce : Nat) (a b : Node) : Query :=
  wireCircuit 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 ow) idx 2 nonce [a,b]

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

def ftsNodeM (pos r ow d idx nonce : Nat) (l r' : Node) : OracleComp HashSpec Node := do
  let ans ← hQuery (if r = 0 ∧ d = 2 then wireQuarterN pos ow idx nonce l r'
    else wireBgsNode pos r ow d idx l r')
  pure (chainNodeOf ans)

/-- One octet. At round 1, g and g+512 share the child but use disjoint owners. -/
def ftsGroupM (pos r g : Nat) (tp : Node × Node) : OracleComp HashSpec (List Node) :=
  let lf := g % 2 ^ roundL r
  let read := fun j => hQuery (wireBgsMerge pos r (smOwnerAt r g j) lf tp.1 tp.2)
  if smMasked r (g % 512) then do
    let hs ← seqM read 5 3
    pure ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0))
  else seqM (fun j => chainNodeOf <$> read j) 8 0

def ftsMergeRowM (pos U r : Nat) (tops : List (Node × Node)) : OracleComp HashSpec (List (List Node)) :=
  seqM (fun g => ftsGroupM pos r g (tops.getD (g % 512) 0)) (smGroups U r) 0

/-- One polynomial per position. The evaluation index is 4 * owner + leaf. -/
def ftsSeedsM (seed : BitVec 128) (pos : Nat) : OracleComp HashSpec (List Node) := do
  let xs ← seqM (fun j => hQuery (wireBgsPrf pos 14 0 j seed)) D_CALLS 0
  pure (seedRow 2048 (seedDiffs xs))

def ftsLeavesM (seeds : List Node) (pos r ow : Nat) (tops : List (Node × Node)) (mg : List (List Node)) (e : Nat) :
    OracleComp HashSpec (List (Node × Node)) :=
  if r = 14 then
    seqM (fun x => ftsChainSaveM pos 14 ow 2 x e (seeds.getD (4 * ow + x) 0)) 4 0
  else if 1 ≤ r then
    pure ((List.range (2 ^ roundL r)).map fun x => ((mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0, 0))
  else seqM (fun x => do
    let t := tops.getD (child r ow x) 0
    let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
    pure (chainNodeOf ans, 0)) (2 ^ roundL r) 0

/-- Stop after the depth-two guards of round 0, before the quarter
hashes. In every other round stop after the depth-zero guards. -/
def ftsClimbM (pos r ow lf : Nat) (ds : List Nat) : Nat → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, cur => pure (cur, [])
  | d + 1, cur => do
      let ch ← seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0
      let ends := ch.map Prod.fst
      let ed := (ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2
      if d = 0 ∨ (r = 0 ∧ d = 2) then pure (ends, [ed])
      else
        let nxt ← seqM (fun p => ftsNodeM pos r ow d p 0 (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0
        let (top, eds) ← ftsClimbM pos r ow lf ds d nxt
        pure (top, eds ++ [ed])

def ftsOwnerM (seeds : List Node) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    OracleComp HashSpec (List (Node × Node) × Node × List Node) := do
  let lv ← ftsLeavesM seeds pos r ow tops mg (ds.getD 2 0)
  let (top, eds) ← ftsClimbM pos r ow lf ds (roundL r) (lv.map Prod.fst)
  let ps := (List.range (if r = 0 then 4 else 1)).map fun i => (top.getD (2*i) 0, top.getD (2*i+1) 0)
  pure (ps, (lv.getD lf 0).2, eds)

def ftsRoundsM (seed : BitVec 128) (gd : GoodDigest) : Nat → List (Node × Node) → OracleComp HashSpec (List (Node × Node) × Node × List Node)
  | 0, tops => pure (tops, 0, [])
  | r + 1, tops => do
      let seeds ← if r = 14 then ftsSeedsM seed gd.pos.nat else pure []
      let mg ← ftsMergeRowM gd.pos.nat gd.pos.U r tops
      let os ← seqM (ftsOwnerM seeds gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0
      let o := os.getD (gd.owner r) ([], 0, [])
      let (t, g, eds) ← ftsRoundsM seed gd r (os.flatMap Prod.fst)
      pure (t, if r = 14 then o.2.1 else g, eds ++ o.2.2)

/-- Quarter and half variants share guard addresses. The digit changes
only where we save the opening, never the endpoint or search order. -/
def ftsCtx (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) : Ctx where
  ask k i n a b := match k with
    | 0 => wireQuarterN pos (i / 4) (i % 4) n a b
    | 1 => wireBgsNode pos 0 (i / 2) 1 (i % 2) a b
    | 2 => wireRootN pos i 0 a b
    | _ => wireBgsMerkle pos (k - 3) i a b
  lv _ i := tops.getD i 0
  finish k i a := match k with
    | 0 => ftsChainSaveM pos 0 (i / 4) 1 (i % 4) (ds.getD 1 0) (chainNodeOf a)
    | 1 => ftsChainSaveM pos 0 (i / 2) 0 (i % 2) (ds.getD 0 0) (chainNodeOf a)
    | _ => pure (merkleNodeOf a, 0)

def ftsShape (uLog : Nat) : Tr := shape 4 (2 ^ uLog) uLog 0 0
def ftsWeight : Nat → Nat | 0 => 1 + cap 0 1 | 1 => 1 + cap 0 0 | _ => 1

structure FtsOut where
  top : Node × Node
  guard : Node
  edges : List Node
  /-- `uLog` siblings, owner root first. -/
  path : List Node
  nonce : Nat

/-- The first two siblings are guards, transmitted at the chosen steps
in depth order. The remaining siblings form the usual owner path. -/
def openFts (gd : GoodDigest) (q : VT × VT) (g : Node) (eds : List Node) : FtsOut :=
  let bs := route gd.pos.uLog (gd.owner 0) ++ route 2 (gd.ch.leaf 0 / 4)
  let o := openPair q bs
  let saved := match bs with
    | [] => []
    | b :: rest => (if b then q.2 else q.1).openings rest
  ⟨nodesOf q, g, [saved.getD 1 0, saved.getD 0 0] ++ eds, o.1.drop 2, o.2⟩

def ftsVerifyClimbM (pos r ow nonce : Nat) (ds : List Nat) (eds : Nat → Node) : Nat → Nat → Node → OracleComp HashSpec (Node × Node)
  | 0, _, cur => pure (cur, 0)
  | d + 1, idx, cur => do
      let e := ds.getD d 0
      let a ← ftsChainM pos r ow d idx 0 (cap r d) cur
      let b ← ftsChainM pos r ow d (idx ^^^ 1) (cap r d - e) e (eds d)
      let p := order idx a b
      if d = 0 then pure p
      else do
        let nd ← ftsNodeM pos r ow d (idx / 2) nonce p.1 p.2
        ftsVerifyClimbM pos r ow nonce ds eds d (idx / 2) nd

/-- The merge value of leaf `lf` of owner `ow` from the top pair `t` of its child: two raw calls on a synthesized lane of a shared group
(`smExtra`), else one call. -/
def ftsVerifyMergeM (pos r ow lf : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  let c := child r ow lf
  let g := smGroup r ow lf
  let j := smLaneAt r ow
  if smExtra r ow lf then do
    let a ← hQuery (wireBgsMerge pos r (smOwnerAt r g (smFst j)) lf t.1 t.2)
    let b ← hQuery (wireBgsMerge pos r (smOwnerAt r g (smSnd j)) lf t.1 t.2)
    pure (smSyn (smA j) a b)
  else do
    let ans ← hQuery (wireBgsMerge pos r ow lf t.1 t.2)
    pure (if smMasked r c then mergeNodeOf ans else chainNodeOf ans)

def ftsVerifyRoundsM (gd : GoodDigest) (p : ParsedSig) : Nat → Node × Node → OracleComp HashSpec (Node × Node)
  | 0, t => pure t
  | r + 1, t => do
      let ds := gd.ch.digits r
      let lf := gd.ch.leaf r
      let nd ← if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 lf (cap 14 2 - ds.getD 2 0) (ds.getD 2 0) p.guard
        else ftsVerifyMergeM gd.pos.nat r (gd.owner r) lf t
      let t' ← ftsVerifyClimbM gd.pos.nat r (gd.owner r) (p.non 4) ds (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) lf nd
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
  let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 t.1 t.2)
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

/-! The folded leaf (`FoldLeaf.lean`): the last 3 chains absorb the ends of the others. -/
namespace Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
/-- The pair that the step from height `st` of absorbing chain `c` hashes (staggered cyclic offsets `0, 3, 6` mod `foldM l`). -/
def foldIx (l c st : Nat) : Nat := (3 * (c - foldA l) + (htW l - 2 - st)) % foldM l
/-- Pair `p` of the ends `es`; a missing end is 0. -/
def pairOf (es : List Node) (p : Nat) : Node × Node := (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)

/-- Step of an absorbing chain: `wireF` with two more nodes in the same block. -/
def wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : Query := wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, t.1, t.2]
/-- The nonce is the seven-bit step of the single folded leaf call. -/
def wireFoldLeaf (l tree lf nonce : Nat) (es : List Node) : Query :=
  wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 nonce es

def foldChainM (l tree lf c : Nat) (es : List Node) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, x => pure x
  | st, n + 1, x => do
      let ans ← hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))
      foldChainM l tree lf c es (st + 1) n (chainNodeOf ans)

/-- The verifier's ordinary chains for the word `ds`, from the sent values `x`. -/
def lowM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) (foldA l) 0
/-- Its absorbing chains, with the ends `es` of the ordinary ones. -/
def highM (l tree lf : Nat) (ds : List Nat) (x : Nat → Node) (es : List Node) : OracleComp HashSpec (List Node) :=
  seqM (fun c => foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) (x c)) 3 (foldA l)
/-- **The folded leaf**: the leaf node for the word `ds` and the sent values `x`. -/
def foldLeafM (l tree lf nonce : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec Node := do
  let es ← lowM l tree lf ds x
  let ts ← highM l tree lf ds x es
  let ans ← hQuery (wireFoldLeaf l tree lf nonce ts)
  pure (leafNodeOf l ans)

end Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)

/-- Save each chain state of the active leaf only. The word is unknown
until the next lower search wins. -/
abbrev Active := List (List Node)
def traceM (run : Nat → Nat → Node → OracleComp HashSpec Node) (save : Bool) :
    Nat → Nat → Node → OracleComp HashSpec (Node × List Node)
  | 0, _, x => pure (x, if save then [x] else [])
  | n + 1, st, x => do
    let y ← run st 1 x
    let (z, xs) ← traceM run save n (st + 1) y
    pure (z, if save then x :: xs else [])

def htLeafM (l tree lf : Nat) (coefs : List Nat) (save : Bool) : OracleComp HashSpec (List Node × Active) := do
  let cs ← seqM (fun c => traceM (htChainM l tree lf c) save (htW l - 1) 0
    (startOf coefs lf c)) (foldA l) 0
  let ts ← seqM (fun c => traceM (Fold.foldChainM l tree lf c (cs.map Prod.fst)) save
    (htW l - 1) 0 (startOf coefs lf c)) 3 (foldA l)
  pure (ts.map Prod.fst, if save then (cs ++ ts).map Prod.snd else [])

def htLeavesM (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    OracleComp HashSpec (List (List Node) × Active) := do
  let gs ← seqM (fun g => do
    let co ← coefsM seed l tree g
    seqM (fun j => htLeafM l tree (12 * g + j) co (active == some (12 * g + j))) (grpLeaves l g) 0) (nGrps l) 0
  pure (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)

/-- A deep leaf is at height 0, a shallow one at height 1. -/
def leafAtIdx (l k i : Nat) : Nat := if k = 0 then i else htDeep l + (i - htDeep l / 2)
def htCtx (l tree : Nat) (ends : List (List Node)) : Ctx where
  ask k i n a b :=
    if k = 0 ∨ k = 1 ∧ htDeep l ≤ 2 * i then
      let lf := leafAtIdx l k i
      Fold.wireFoldLeaf l tree lf n (ends.getD lf [])
    else wireHN l tree i (k - 1) 0 a b
  lv _ _ := (0, 0)

def htShape (l : Nat) : Tr := shape l (htDeep l) (htHeight l) 0 0

structure TreeOut where
  top : Option (VT × VT)

def htTreeM (seed : BitVec 128) (l tree : Nat) : OracleComp HashSpec TreeOut := do
  let lv ← htLeavesM seed l tree none
  let t ← searchM (htCtx l tree lv.1) (htShape l) (htHeight l)
  pure ⟨t⟩

/-- The path now reaches the selected leaf itself, including its sibling. -/
def leafRoute (l lf : Nat) : List Bool := route (pathLen l lf) (leafIdx l lf)
def authPath (l lf : Nat) (p : VT × VT) : List Node × Nat := openPair p (leafRoute l lf)

/-- Root hash and two rehashes in distinct repetition domains. -/
def pkChainM (p : Node × Node) : OracleComp HashSpec PublicKey := do
  let a0 ← hQuery (wireHN 3 0 0 8 0 p.1 p.2)
  let a1 ← hQuery (wireHRep 3 0 0 8 0 a0)
  let a2 ← hQuery (wireHRep 3 0 0 8 1 a1)
  pure (pkRootOf p a2)

theorem pkChainM_sum (h : Hash) (p : Node × Node) :
    pkUnpackSum (evalWithAnswerFn h (pkChainM p)) = pkSumOf p.1 p.2 := by
  simp only [pkChainM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, pkRootOf_sum]

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeM (skSeedOf sk) 3 0
  let p := (t.top.map nodesOf).getD (0, 0)
  pkChainM p

/-! ### Signing -/

structure LayerOut where
  ctr : Nat
  nonce : Nat
  chains : List Node
  path : List Node
  top : Node × Node

namespace Sparse

abbrev Slots := List (List Node)
abbrev Cache := List Slots
abbrev Run := Nat → Nat → Node → OracleComp HashSpec Node

/-- Run one chain once. Positions 0..5 are eight apart, position 6 is the end. -/
def saveM (run : Run) (x : Node) : OracleComp HashSpec (Node × List Node) := do
  let a ← run 0 8 x
  let b ← run 8 8 a
  let c ← run 16 8 b
  let d ← run 24 8 c
  let e ← run 32 8 d
  let y ← run 40 2 e
  pure (y, [x, a, b, c, d, e, y])

/-- Return the three absorbing ends for lazy nonce search. -/
def leafM (lf : Nat) (co : List Nat) : OracleComp HashSpec (List Node × Slots) := do
  let cs ← seqM (fun c => saveM (htChainM 3 0 lf c) (startOf co lf c)) (foldA 3) 0
  let ts ← seqM (fun c => saveM (Fold.foldChainM 3 0 lf c (cs.map Prod.fst)) (startOf co lf c)) 3 (foldA 3)
  pure (ts.map Prod.fst, (cs ++ ts).map Prod.snd)

def leavesM (seed : BitVec 128) : OracleComp HashSpec (List (List Node × Slots)) := do
  let gs ← seqM (fun g => do
    let co ← coefsM seed 3 0 g
    seqM (fun j => leafM (12 * g + j) co) (grpLeaves 3 g) 0) (nGrps 3) 0
  pure gs.flatten

def treeM (S : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) (seed : BitVec 128) :
    OracleComp HashSpec (TreeOut × Cache) := do
  let lv ← leavesM seed
  let t ← S (htCtx 3 0 (lv.map Prod.fst)) (htShape 3) (htHeight 3)
  pure (⟨t⟩, lv.map Prod.snd)

def read (s : Slots) (c i : Nat) : Node := (s.getD c []).getD i 0

def resumeM (run : Run) (s : Slots) (c t : Nat) : OracleComp HashSpec Node :=
  run (8 * (t / 8)) (t % 8) (read s c (t / 8))

def openM (lf : Nat) (s : Slots) (ds : List Nat) : OracleComp HashSpec (List Node) :=
  let es := (List.range (foldA 3)).map fun c => read s c 6
  seqM (fun c =>
    let run := if c < foldA 3 then htChainM 3 0 lf c else Fold.foldChainM 3 0 lf c es
    resumeM run s c (htW 3 - 1 - ds.getD c 0)) (htL 3) 0

end Sparse

/-- The top tree, built once per signature. -/
structure Top where
  pair : VT × VT
  cache : Sparse.Cache

/-- The tree context `c` with the message hash of leaf `lf` of layer `l` as its root call, at height `K`. -/
def upCtx (c : Ctx) (K l tree lf : Nat) : Ctx :=
  { c with ask := fun k i n a b => if k = K then wireHWots l tree lf 0 a b else c.ask k i n a b }
/-- Accepted: the answer has the carry `cr` and a word that `ok` takes. Refused: the carry, and a word that `ok` does not take. -/
def accU (ok : List Nat → Bool) (l cr : Nat) : Judge := ⟨fun a => (decodeHWotsTarget l cr a).any ok, fun a => (decodeHWotsTarget l cr a).any fun ds => !ok ds⟩

/-- A prefix determines the selected tree and its parent's word. -/
structure Selected where
  pair : VT × VT
  word : List Nat

structure PrefixCache where
  wins : List ((Nat × Nat) × Selected) := []
  bad3 : List Nat := []
  bad2 : List (Nat × Nat) := []
  bad1 : List Nat := []
  bad0 : List Nat := []

def PrefixCache.banned (c : PrefixCache) (p : HTPos) : Bool :=
  c.bad3.contains p.lf3.val || c.bad2.contains (p.lf3.val, p.lf2.val)

def PrefixCache.failed (c : PrefixCache) (p : HTPos) : Bool :=
  c.bad1.contains (htTree 0 p.nat) || c.bad0.contains p.nat

def PrefixCache.mark (c : PrefixCache) (p : HTPos) : Nat → PrefixCache
  | 3 => { c with bad3 := p.lf3.val :: c.bad3 }
  | 2 => { c with bad2 := (p.lf3.val, p.lf2.val) :: c.bad2 }
  | 1 => { c with bad1 := htTree 0 p.nat :: c.bad1 }
  | _ => { c with bad0 := p.nat :: c.bad0 }

def sibling (p : HTPos) (l : Nat) (q : VT × VT) : Node :=
  (authPath l (p.leafAt l) q).1.getD 0 0

/-- **The few-time top**, opened on the route of `gd`. It offers its top pairs to the message hash of leaf `lf0` of layer 0, with counter 0 (`fullU`, at most
`mTop 4` offers), until an answer has the carry of the sibling leaf `sib` and a word that `skipOK 0` takes; then it hashes the accepted pair once more for
its word. `none`: the search failed, a failure of leaf `lf0`. -/
def ftsOfferM (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let k := gd.pos.uLog + 2
  let ctx := ftsCtx gd.pos.nat tops (gd.ch.digits 0)
  let t ← fullU (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) k
  match t with
  | none => pure none
  | some q => do
      let a ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val)
      pure (some (openFts gd q g eds, (decodeHWotsTarget 0 cr a).getD []))

/-- On a hit, recompute only the active chains. On a miss, search against
the selected parent sibling and keep the result for subsequent attempts. -/
def signTreeM (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    OracleComp HashSpec (Option (Selected × Active × PrefixCache)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  match c.wins.lookup (l, tree) with
  | some win =>
    let co ← coefsM seed l tree (lf / 12)
    let lv ← htLeafM l tree lf co true
    pure (some (win, lv.2, c))
  | none =>
    let lv ← htLeavesM seed l tree (some lf)
    let cr := (auth0Strip (l + 1) up).2
    let ctx := upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))
    let t ← fullU ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
    match t with
    | none => pure none
    | some q =>
      let a ← hQuery (ctx.ask (htHeight l) 0 0 q.1.val q.2.val)
      let win : Selected := ⟨q, (decodeHWotsTarget (l + 1) cr a).getD []⟩
      pure (some (win, lv.2, { c with wins := ((l,tree), win) :: c.wins }))

def openLayer (p : HTPos) (l : Nat) (win : Selected) (active : Active) (ds : List Nat) : LayerOut :=
  let path := authPath l (p.leafAt l) win.pair
  let ch := (List.range (htL l)).map fun i => (active.getD i []).getD (htW l - 1 - ds.getD i 0) 0
  ⟨0, path.2, ch, path.1, nodesOf win.pair⟩

/-- Layer 3, opened for the word `ds`. -/
def signTopM (_seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) : OracleComp HashSpec LayerOut := do
  let ch ← Sparse.openM (p.leafAt 3) (t3.cache.getD (p.leafAt 3) []) ds
  let path := authPath 3 (p.leafAt 3) t3.pair
  pure ⟨0, path.2, ch, path.1, (0, 0)⟩

/-- Path nodes in slot order: few-time top, then each layer without its sibling leaf; layer 3 also without its top node. -/
def sentNodes (f : FtsOut) (o : Nat → LayerOut) : List Node :=
  f.path ++ (o 0).path.drop 1 ++ (o 1).path.drop 1 ++ (o 2).path.drop 1 ++ ((o 3).path.drop 1).dropLast

def mkSig (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : ParsedSig where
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
def topSib (t3 : Top) (lf3 : Nat) : Node := (authPath 3 lf3 t3.pair).1.getLastD 0

/-- A failure records the issuing prefix. Failed lower prefixes consume
a retry even on a cache hit. Banned top leaves and pairs bypass this step. -/
def signAttemptM (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : GoodDigest) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  let p := gd.pos
  if c.failed p then return .inl c
  let some (w2, a2, c2) ← signTreeM seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1, a1, c1) ← signTreeM seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0, a0, c0) ← signTreeM seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  let some (f, d0) ← ftsOfferM seed gd (sibling p 0 w0.pair)
    | return .inl (c0.mark p 0)
  let o3 ← signTopM seed t3 p w2.word
  let os := [openLayer p 0 w0 a0 d0, openLayer p 1 w1 a1 w0.word, openLayer p 2 w2 a2 w1.word, o3]
  return .inr (encodeSig (mkSig r p f fun l => os.getD l o3))

def signLoopM (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : MRVal) :
    Nat → Nat → Nat → PrefixCache → OracleComp HashSpec (Option Sig)
  | 0, _, _, _ => pure none
  | fuel + 1, trial, rej, c => do
      let ans ← hQuery (wireHMsg (widen (rAtM r0 trial)) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopM seed msg t3 r0 fuel (trial + 1) rej c
      | some gd =>
          if c.banned gd.pos then signLoopM seed msg t3 r0 fuel (trial + 1) rej c
          else match ← signAttemptM seed t3 (rAtM r0 trial) gd c with
            | .inr sig => pure (some sig)
            | .inl c' =>
                if rej + 1 > REJ_CAP then pure none
                else signLoopM seed msg t3 r0 fuel (trial + 1) (rej + 1) c'

def signWithFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let tc ← Sparse.treeM searchM (skSeedOf sk)
  let t := tc.1
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopM (skSeedOf sk) msg ⟨p, tc.2⟩ (rOfAnsM a) fuel 0 0 {}

def signIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuel M_FTS sk msg

/-! ### Verification -/

def htChainOff : Nat → Nat | 0 => 46 | l + 1 => htChainOff l + htL l
theorem htChainOff_four : htChainOff 4 = N_CHAINS := by decide

/-- Verify layer `l`: the pair that the next layer signs, and for layer 3 the public key. -/
def verifyLayerM (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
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
      let la ← Fold.foldLeafM l tree lf (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c))
      let s := shallow l lf
      let i := leafIdx l lf
      let q := order i la auth0
      let ans ← hQuery (wireHN l tree (i / 2) s 0 q.1 q.2)
      let n := pathLen l lf - 2
      let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt p sg (laySlot p l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
      let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin pkSum authTop nd else sibAt p sg (laySlot p l + n) nd)
      if l = 3 then do
        let root ← pkChainM t
        pure (some ((0, 0), root))
      else pure (some (t, 0))

def verifyBody
    (dec : Option ParsedSig)
    (qMsg : ParsedSig → Query)
    (decH : BitVec 256 → Option (GoodDigest × Nat))
    (join : ParsedSig → Nat → Option Nat)
    (pad : GoodDigest → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (lay : GoodDigest → ParsedSig → Nat → Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey)))
    (pk : PublicKey) : OracleComp HashSpec Bool := do
  match dec with
  | none => pure false
  | some sg => do
    let a ← hQuery (qMsg sg)
    match decH a with
    | none => pure false
    | some (gd, carry) => match join sg carry with
      | none => pure false
      | some authTop =>
        if !pad gd sg then pure false
        else do
          let m0 ← fts gd sg
          match ← lay gd sg authTop 0 m0 with
          | none => pure false
          | some (m1, _) => match ← lay gd sg authTop 1 m1 with
            | none => pure false
            | some (m2, _) => match ← lay gd sg authTop 2 m2 with
              | none => pure false
              | some (m3, _) => match ← lay gd sg authTop 3 m3 with
                | none => pure false
                | some (_, pk') => pure (pk' == pk)

def verifyIdeal (pk : PublicKey) (msg : Message) (sig : Sig) : OracleComp HashSpec Bool :=
  verifyBody (decodeSig sig) (fun sg => wireHMsg (widen sg.r) msg) decodeHMsg
    (fun sg c => authTopJoin sg.authTopRem c) (fun gd sg => padOK gd.pos sg)
    ftsVerifyM (fun gd sg authTop l m => verifyLayerM gd.pos sg (pkUnpackSum pk) authTop l m) pk

end ShrincsGolfCandidate.S2769.Scheme
