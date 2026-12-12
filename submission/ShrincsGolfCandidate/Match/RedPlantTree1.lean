import ShrincsGolfCandidate.Match.RedPlantSite1

/-! # `PlantTree.lean`, part 1 (`RedPlantTree1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Fold ShrincsGolfCandidate.S2769.Scheme.Fold

/-- Result and calls of `p`, from call number `i` on, if call number `j` is answered by `f j`. -/
noncomputable def runS (f : Nat → BitVec 256) {α : Type} : OracleComp HashSpec α → Nat → α × List Query :=
  OracleComp.construct (fun a _ => (a, [])) fun q _ next i => ((next (f i) (i + 1)).1, q :: (next (f i) (i + 1)).2)

/-- A tree with a search: a hypertree tree, or the top of a few-time instance. -/
inductive STree
  | ht (l : Fin 4) (tree : TreeN l.val)
  | fts (pos : PosN)
  deriving DecidableEq

/-- More than the calls of any search: at most `mTop` message calls (1,412,468) and `Tr.hard` node calls (251,540) in one tree, 1,664,008 together. -/
abbrev TIMES : Nat := 2 ^ 21

abbrev TimeN : Type := Fin TIMES

abbrev SrchTab : Type := STree → TimeN → BitVec 256

def stream (f : TimeN → BitVec 256) (i : Nat) : BitVec 256 := f ⟨i % TIMES, Nat.mod_lt _ (by decide)⟩

namespace STree

def shape : STree → Tr
  | ht l _ => htShape l.val
  | fts pos => ftsShape (posULog pos.val)

def height : STree → Nat
  | ht l _ => htHeight l.val
  | fts pos => posULog pos.val

/-- Whether `(k, i)` is a hypertree leaf-tip node (using 3 absorbing ends and `wireFoldLeafN`). -/
def isHtTip : STree → Nat → Nat → Bool
  | ht l _, k, i => isLeafTip l.val k i
  | fts _, _, _ => false

/-- Top-down rank of a tree: layer 3 (top) has rank 0, layer 2 rank 1, layer 1 rank 2, layer 0 rank 3, FTS rank 4. -/
def rk : STree → Nat
  | ht l _ => 3 - l.val
  | fts _ => 4

/-- Query of node `(k, i)`. -/
def ask : STree → Nat → Nat → Nat → Node → Node → Query
  | ht l tree => (htCtx l.val tree.val []).ask
  | fts pos => (ftsCtx pos.val []).ask

/-- The first two hidden inputs of a nonce node; `none` at other nodes. -/
def inputs : STree → Nat → Nat → Option (Label × Label)
  | ht l tree, k, i =>
    let lf := leafAtIdx l.val k i
    if h : isLeafTip l.val k i = true ∧ lf < htN l.val then
      some (endLabel l tree ⟨lf, h.2⟩ ⟨foldA l.val, by have := (foldShape l).1; omega⟩,
            endLabel l tree ⟨lf, h.2⟩ ⟨foldA l.val + 1, by have := (foldShape l).1; omega⟩)
    else none
  | fts pos, k, i => if h : k = 0 ∧ i < posU pos.val then some (topEdge pos 0 ⟨i, h.2⟩ 0, topEdge pos 0 ⟨i, h.2⟩ 1) else none

/-- The third hidden input of a hypertree leaf-tip node; `none` elsewhere. -/
def input3 : STree → Nat → Nat → Option Label
  | ht l tree, k, i =>
    let lf := leafAtIdx l.val k i
    if h : isLeafTip l.val k i = true ∧ lf < htN l.val then
      some (endLabel l tree ⟨lf, h.2⟩ ⟨foldA l.val + 2, by have := (foldShape l).1; omega⟩)
    else none
  | fts _, _, _ => none

/-- Node `(k, i)` lies below the root and not below a nonce node. -/
def HasNode : STree → Nat → Nat → Prop
  | ht l _, k, i => k < htHeight l.val ∧ i < 2 ^ (htHeight l.val - k) ∧ (1 ≤ k ∨ i < htDeep l.val)
  | fts pos, k, i => k < posULog pos.val ∧ i < 2 ^ (posULog pos.val - k)

end STree

def tipsVals (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) : List (List Node) :=
  (List.finRange (htN l.val)).map fun lf =>
    (List.finRange 3).map fun j => labelNode v (endLabel l tree lf ⟨foldA l.val + j.val, by have := (foldShape l).1; omega⟩)

def ownerTops (v : CircuitVals) (pos : PosN) : List (Node × Node) :=
  (List.finRange (nOwners (posU pos.val) 0)).map fun o => (labelNode v (topEdge pos 0 o 0), labelNode v (topEdge pos 0 o 1))

/-- The hash of the tree on the honest circuit: the context that the signer gives to `searchM`. -/
def ctxOf (v : CircuitVals) : STree → Ctx
  | .ht l tree => htCtx l.val tree.val (tipsVals v l tree)
  | .fts pos => ftsCtx pos.val (ownerTops v pos)

def srchM (c : Ctx) (t : STree) : OracleComp HashSpec (Option (VT × VT)) := searchM c t.shape t.height

/-- Calls of the search in `t`, in order. -/
noncomputable def srchCalls (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : List Query := (runS (stream f) (srchM (ctxOf v t) t) 0).2

/-- The chosen top pair of `t`, with everything below it. -/
noncomputable def pairOf (f : TimeN → BitVec 256) (t : STree) : Option (VT × VT) := (runS (stream f) (srchM ⟨t.ask, fun _ _ => 0⟩ t) 0).1

/-- A call at a matched tree. Only a nonce node has a nonce; only a hypertree leaf tip uses the 3rd node `c`. -/
structure NodeCall where
  t : STree
  k : Nat
  i : Nat
  n : Nat
  a : Node
  b : Node
  c : Node

def NodeCall.q (x : NodeCall) : Query :=
  match x.t with
  | .ht l tree =>
    if isLeafTip l.val x.k x.i then wireFoldLeafN l.val tree.val (leafAtIdx l.val x.k x.i) x.n [x.a, x.b, x.c]
    else wireHN l.val tree.val x.i (x.k - 1) 0 x.a x.b
  | .fts pos => (STree.fts pos).ask x.k x.i x.n x.a x.b

def NodeCall.Ok (x : NodeCall) : Prop :=
  x.t.HasNode x.k x.i ∧ x.n < 128 ∧ (x.t.inputs x.k x.i = none → x.n = 0) ∧ (x.t.isHtTip x.k x.i = false → x.c = 0)

/-- The chosen node below `x` on a route, top first. -/
def VT.sub : VT → List Bool → Option VT
  | x, [] => some x
  | .up _ l r, b :: bs => sub (if b then r else l) bs
  | .low _ _, _ :: _ => none

/-- The chosen node `(k, i)` of a tree of height `H`. -/
def subAt (H : Nat) (p : VT × VT) (k i : Nat) : Option VT :=
  match route (H - k) i with
  | [] => none
  | b :: bs => VT.sub (if b then p.2 else p.1) bs

/-- Chosen node `(k, i)` of `t`; `none` if the search failed or there is no such node. -/
noncomputable def chosen (f : TimeN → BitVec 256) (t : STree) (k i : Nat) : Option VT := (pairOf f t).bind fun p => subAt t.height p k i

noncomputable def topPair (f : TimeN → BitVec 256) (t : STree) : Option (Node × Node) := (pairOf f t).map nodesOf

/-- Children and nonce of a chosen node. -/
def madeOf (v : CircuitVals) (t : STree) (k i : Nat) : VT → Option (Nat × Node × Node × Node)
  | .low _ n => (t.inputs k i).map fun u => (n, labelNode v u.1, labelNode v u.2, (t.input3 k i).elim 0 (labelNode v))
  | .up _ l r => some (0, l.val, r.val, 0)

open ShrincsGolfCandidate.S2795.Red (decodeBy)

/-- Site and inputs of a site call. -/
noncomputable def frame : Query → Option (Site × List Node) := decodeBy (fun a => a.2.length = (parents a.1).length) fun a => siteQuery a.1 a.2

/-- Tree, node, nonce and children of a call at a matched tree. -/
noncomputable def nodeFrame : Query → Option NodeCall := decodeBy NodeCall.Ok NodeCall.q

/-- The call above the top pair of the top tree. -/
def rootQuery (a b : Node) : Query := wireHN 3 0 0 8 0 a b

noncomputable def rootFrame : Query → Option (Node × Node) := decodeBy (fun _ => True) fun a => rootQuery a.1 a.2

def wotsQuery (w : WotsLeaf) (ctr : Nat) (lt rt : Node) : Query := S2795.Wire.wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt

noncomputable def wotsFrame : Query → Option (WotsLeaf × Nat × Node × Node) := decodeBy (fun a => a.2.1 < 2 ^ 24) fun a => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2

end ShrincsGolfCandidate.S2769.Red
