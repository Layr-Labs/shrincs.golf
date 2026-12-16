-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPlantSite2
import ShrincsGolfCandidate.Match.UnsentPlantCalls

/-! # `PlantTree.lean`, part 1 (`RedPlantTree1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

/-- Result and calls of `p`, from call number `i` on, if call number `j` is answered by `f j`. -/
noncomputable def runS (f : Nat → BitVec 256) {α : Type} : OracleComp HashSpec α → Nat → α × List Query :=
  OracleComp.construct (fun a _ => (a, [])) fun q _ next i => ((next (f i) (i + 1)).1, q :: (next (f i) (i + 1)).2)

/-- A tree with a search: a hypertree tree, or the top of a few-time instance. -/
inductive STree
  | ht (l : Fin 4) (tree : TreeN l.val)
  | fts (pos : PosN)
  deriving DecidableEq

/-- Capacity for first reads, including the guard calls. -/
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
  | fts pos => posULog pos.val + 3

/-- Query of node `(k, i)`. -/
def ask : STree → Nat → Nat → Nat → Node → Node → Query
  | ht l tree => (htCtx l.val tree.val []).ask
  | fts pos => (ftsCtx pos.val [] []).ask

/-- Pair of depth-three guard endpoints at physical eighth i. -/
def eighth (p : PosN) (i : Nat) (hi : i < 8 * posU p.val) : Label × Label :=
  let ow : OwnerN p.val 0 := ⟨i/8, by change i/8 < posU p.val; omega⟩
  let d : Fin (roundL 0) := ⟨3, by decide⟩
  (edgeEnd p 0 ow d ⟨2*(i%8), by change 2*(i%8) < 16; omega⟩,
   edgeEnd p 0 ow d ⟨2*(i%8)+1, by change 2*(i%8)+1 < 16; omega⟩)

/-- The folded leaves are addressed separately by Site.htLeaf. An
internal HT node reads two selected children, each with its own nonce. -/
def inputs : STree → Nat → Nat → Option (Label × Label)
  | ht .., _, _ => none
  | fts p, k, i => if h : k = 0 ∧ i < 8 * posU p.val then some (eighth p i h.2) else none

def HasNode : STree → Nat → Nat → Prop
  | ht l _, k, i => k < htHeight l.val ∧ i < 2 ^ (htHeight l.val - k) ∧
      (2 ≤ k ∨ k = 1 ∧ 2 * i + 1 < htDeep l.val)
  | fts pos, k, i => k < posULog pos.val + 3 ∧ i < 2 ^ (posULog pos.val + 3 - k)

def nCap : STree → Nat
  | ht _ _ => 1
  | fts _ => mNonce 4

theorem nCap_pos (t : STree) : 0 < t.nCap := by cases t <;> simp [nCap, mNonce]

end STree
 
theorem nonce_pos (l : Fin 4) : 0 < mNonce l.val := by revert l; decide

/-- All nonce variants read exactly these three absorbing chain ends. -/
def leafVals (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) : List (List Node) :=
  (List.finRange (htN l.val)).map fun lf =>
    (parents (.htLeaf l tree lf ⟨0, nonce_pos l⟩)).map (labelNode v)

def ownerTops (v : CircuitVals) (pos : PosN) : List (Node × Node) :=
  (List.finRange (8 * posU pos.val)).map fun i =>
    let u := STree.eighth pos i.val i.isLt
    (labelNode v u.1, labelNode v u.2)

def ctxOf (v : CircuitVals) : STree → Ctx
  | .ht l tree => htCtx l.val tree.val (leafVals v l tree)
  | .fts pos => ftsCtx pos.val (ownerTops v pos) []

/-- A guard or pair below the owner is assigned by the private memo.
These logical labels have no second, static assignment. -/
def Site.inSearch : Site → Bool
  | .bgsNode _ r _ d _ _ => r.val == 0 && d.val ≤ 3
  | .bgsEdge _ r _ d _ _ => r.val == 0 && d.val < 3
  | _ => false

open ShrincsGolfCandidate.S2795.Red (decodeBy decodeBy_eq decodeBy_none)

noncomputable def frame : Query → Option (Site × List Node) :=
  decodeBy (fun a => a.2.length = (parents a.1).length ∧ a.1.virtual = false ∧ a.1.inSearch = false)
    fun a => siteQuery a.1 a.2

theorem frame_site (s : Site) (xs : List Node) (hx : xs.length = (parents s).length) :
    frame (siteQuery s xs) = if s.virtual || s.inSearch then none else some (s, xs) := by
  split_ifs with hv
  · refine decodeBy_none fun ⟨a, ys⟩ ha e => ?_
    have he : a = s := (siteQuery_inj ha.1 hx e).1
    have hh : a.virtual = false ∧ a.inSearch = false := ha.2
    exact absurd hv (by simp [← he, hh])
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hv
    exact decodeBy_eq (f := fun a : Site × List Node => siteQuery a.1 a.2) (a := (s, xs))
      (fun _ _ ha hb e => Prod.ext_iff.2 (siteQuery_inj ha.1 hb.1 e)) ⟨hx, hv⟩

/-- Only reads of preplanted canonical leaves have a fixed value. -/
noncomputable def fixedLeaf (v : CircuitVals) (q : Query) : Option (BitVec 256) :=
  match frame q with
  | some (s@(.htLeaf ..), xs) =>
    if xs = (parents s).map (labelNode v) then some (v.av s) else none
  | _ => none

theorem fixedLeaf_eq (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val)
    (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) :
    fixedLeaf v (Fold.wireFoldLeaf l.val tree.val lf.val n.val (leafVals v l tree |>.getD lf.val [])) =
      some (v.av (.htLeaf l tree lf n)) := by
  let s := Site.htLeaf l tree lf n
  have e : (leafVals v l tree).getD lf.val [] = (parents s).map (labelNode v) := by
    simp [leafVals, List.getD_eq_getElem?_getD, s, parents]
  rw [e]
  change fixedLeaf v (siteQuery s _) = _
  rw [fixedLeaf, frame_site s _ (List.length_map _)]
  simp [s, Site.virtual, Site.shared, Site.inSearch]

def srchM (c : Ctx) (t : STree) : OracleComp HashSpec (Option (VT × VT)) := searchM c t.shape t.height

noncomputable def srchRun (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :=
  Memo.run (fixedLeaf v) (stream f) (srchM (ctxOf v t) t) []

noncomputable def srchCalls (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : List Query :=
  (srchRun v f t).keys

noncomputable def pairOf (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : Option (VT × VT) :=
  (srchRun v f t).out

/-- A call at a matched tree. Only a nonce node has a nonce. -/
structure NodeCall where
  t : STree
  k : Nat
  i : Nat
  n : Nat
  a : Node
  b : Node

def NodeCall.q (c : NodeCall) : Query := c.t.ask c.k c.i c.n c.a c.b

def NodeCall.Ok (c : NodeCall) : Prop := c.t.HasNode c.k c.i ∧ c.n < c.t.nCap ∧ (c.t.inputs c.k c.i = none → c.n = 0)

/-- The chosen node below `x` on a route, top first. -/
def VT.sub : VT → List Bool → Option VT
  | x, [] => some x
  | .up _ l r _, b :: bs => sub (if b then r else l) bs
  | .low _ _ _, _ :: _ => none

/-- The chosen node `(k, i)` of a tree of height `H`. -/
def subAt (H : Nat) (p : VT × VT) (k i : Nat) : Option VT :=
  match route (H - k) i with
  | [] => none
  | b :: bs => VT.sub (if b then p.2 else p.1) bs

/-- Chosen node `(k, i)` of `t`; `none` if the search failed or there is no such node. -/
noncomputable def chosen (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) (k i : Nat) : Option VT := (pairOf v f t).bind fun p => subAt t.height p k i

noncomputable def topPair (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : Option (Node × Node) := (pairOf v f t).map nodesOf

/-- Children and nonce of a chosen node. -/
def madeOf (v : CircuitVals) (t : STree) (k i : Nat) : VT → Option (Nat × Node × Node)
  | .low _ n _ => (t.inputs k i).map fun u => (n, labelNode v u.1, labelNode v u.2)
  | .up _ l r _ => some (0, l.val, r.val)

/-- Tree, node, nonce and children of a call at a matched tree. -/
noncomputable def nodeFrame : Query → Option NodeCall := decodeBy NodeCall.Ok NodeCall.q

/-- The call above the top pair of the top tree. -/
def rootQuery (a b : Node) : Query := wireHN 3 0 0 8 0 a b

noncomputable def rootFrame : Query → Option (Node × Node) := decodeBy (fun _ => True) fun a => rootQuery a.1 a.2

/-- The two repetitions use distinct steps of the height-eight root domain. -/
def rootRepQuery (j : Fin 2) (x : BitVec 256) : Query := S2795.Wire.wireHRep 3 0 0 8 j.val x

noncomputable def rootRepFrame : Query → Option (Fin 2 × BitVec 256) :=
  decodeBy (fun _ => True) fun a => rootRepQuery a.1 a.2

theorem rootRepQuery_inj {i j : Fin 2} {x y : BitVec 256}
    (h : rootRepQuery i x = rootRepQuery j y) : i = j ∧ x = y := by
  unfold rootRepQuery at h
  obtain ⟨_, _, _, _, e, ex⟩ := S2795.Wire.wireHRep_inj (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) h
  exact ⟨Fin.ext e, ex⟩

def wotsQuery (w : WotsLeaf) (ctr : Nat) (lt rt : Node) : Query := S2795.Wire.wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt

noncomputable def wotsFrame : Query → Option (WotsLeaf × Nat × Node × Node) := decodeBy (fun a => a.2.1 < 2 ^ 24) fun a => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2

end ShrincsGolfCandidate.S2769.Red
