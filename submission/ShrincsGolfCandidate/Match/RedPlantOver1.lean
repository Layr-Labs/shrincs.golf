import ShrincsGolfCandidate.Match.RedPlantUp
import ShrincsGolfCandidate.S2795.RedOverLaw

/-! # `PlantOver.lean`, part 1 (`RedPlantOver1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (joinAns)

open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfHt wirePrfMsg)

open ShrincsGolfCandidate.S2795.Red (searchV ReadsFrom CtrN ctrN finSampler finite_bitVec256 finite_bitVec128 BIAS decodeBy gameSk)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

open scoped ENNReal

inductive PrfCall where
  | guard (pos : PosN) (owner : Fin 512) (pair : Fin 2)
  | ht (l : Fin 4) (tree : TreeN l.val) (g : Fin (nGrps l.val)) (c : Fin (grpCalls l.val g.val))
  deriving DecidableEq

def prfQuery (sk : BitVec 128) : PrfCall → Query
  | .guard pos owner pair => wireBgsPrf pos.val 14 owner.val pair.val sk
  | .ht l tree g c => wirePrfHt l.val tree.val g.val c.val sk

noncomputable def prfAny : Query → Option (BitVec 128 × PrfCall) := decodeBy (fun _ => True) fun a => prfQuery a.1 a.2

abbrev Fe : Type := Fin P_F

/-- A leaf group: layer, tree, number in the tree. -/
abbrev Grp : Type := (l : Fin 4) × TreeN l.val × Fin (nGrps l.val)

abbrev CoefTab : Type := (g : Grp) → Fin (grpCoefs g.1.val g.2.2.val) → Fe

def ChainSeed.grp (c : ChainSeed) : Grp := ⟨c.l, c.tree, ⟨c.leaf.val / 12, by have := c.leaf.isLt; unfold nGrps; omega⟩⟩

def startNode (co : CoefTab) (c : ChainSeed) : Node := startOf (List.ofFn fun j => (co c.grp j).val) c.leaf.val c.ci.val

theorem pF_pos : 0 < P_F := by decide

/-- Guard starts and coefficients from all PRF answers. -/
def prfPlant (pa : PrfCall → BitVec 256) : (GuardSeed → BitVec 128) × CoefTab :=
  (fun g => (pa (.guard g.pos g.owner ⟨g.leaf.val / 2, by omega⟩)).extractLsb' (128 * (g.leaf.val % 2)) 128,
   fun g j => ⟨(coefsOf (grpCoefs g.1.val g.2.2.val) (joinAns (List.ofFn fun c => pa (.ht g.1 g.2.1 g.2.2 c)))).getD j.val 0 % P_F, Nat.mod_lt _ pF_pos⟩)

def valsOf (x : (GuardSeed → BitVec 128) × CoefTab) (av : Site → BitVec 256) : CircuitVals := ⟨x.1, startNode x.2, av⟩

inductive HKey where
  | prf (c : PrfCall)
  | msg (m : Message)
  | site (s : Site)
  /-- Call number `i` of the search in `t`; in trees of layers 0 to 2 some are message calls of the leaf above. -/
  | srch (t : STree) (i : TimeN)
  /-- The public root. -/
  | root
  | rootRep (j : Fin 2)
  /-- Unused: no layer sends a counter. -/
  | wots (w : WotsLeaf) (c : CtrN)
  /-- The fold answer of a doubled leaf (none when no layer is doubled). -/
  | mid (m : MidN)

abbrev HTab : Type := HKey → BitVec 256

def HTab.vals (t : HTab) : CircuitVals := valsOf (prfPlant fun c => t (.prf c)) fun s => t (.site s)

def HTab.sr (t : HTab) : SrchTab := fun x i => t (.srch x i)

def HTab.mid (t : HTab) : MidN → BitVec 256 := fun m => t (.mid m)

/-- Where the answer of site `s` is asked: the second call on a doubled leaf, else its canonical query. -/
def HTab.siteQ (t : HTab) : Site → Query
  | .htLeaf l tree lf => if h : DBL l.val = true then Scheme.Fold.wireLeaf2 l.val tree.val lf.val (t (.mid ⟨⟨l, h⟩, tree, lf⟩))
      else canonicalQuery t.vals (.htLeaf l tree lf)
  | s => canonicalQuery t.vals s

/-- Counter answers of leaf `w`, for carry 0. Kept for files outside `Red*`; the plant no longer asks them. -/
def HTab.raw (t : HTab) (w : WotsLeaf) (c : Nat) : BitVec 256 := t (.wots w (ctrN c))

/-- The counter search of 2,762 on the counter answers `f`. Kept for files outside `Red*`. -/
def Reads (l : Nat) (f : Nat → BitVec 256) (c : Nat) : Prop := c < htMaxCtr l ∧ ReadsFrom (decodeHWotsTarget l 0) (skipOK l) f c 0 SKIP_K

def searchRaw (l : Nat) (f : Nat → BitVec 256) : Option (Nat × List Nat) := searchV (decodeHWotsTarget l 0) (skipOK l) f (htMaxCtr l) 0 SKIP_K

/-- The pair that leaf `w` signs; `none` if the search below failed. -/
noncomputable def msgPair (sr : SrchTab) (w : WotsLeaf) : Option (Node × Node) := topA (sr w.sub) w.sub

def topTree : STree := .ht 3 ⟨0, by decide⟩

/-- Children of the public root. Keygen hashes two zero nodes if the search fails. -/
noncomputable def rootPair (sr : SrchTab) : Node × Node := (topPair (sr topTree) topTree).getD (0, 0)

open Classical in
noncomputable def keyLoc (sk : SecretKey) (t : HTab) : HKey → Option Query
  | .prf c => some (prfQuery (skSeedOf sk) c)
  | .msg m => some (wirePrfMsg (skPrfOf sk) m)
  | .site s => if s.virtual then none else some (t.siteQ s)
  | .srch x i => (callsOf t.vals (t.sr x) x)[i.val]?
  | .root => some (rootQuery (rootPair t.sr).1 (rootPair t.sr).2)
  | .rootRep j => some (rootRepQuery j (if j = 0 then t .root else t (.rootRep 0)))
  | .wots _ _ => none
  | .mid m => some (canonicalQuery t.vals m.site)

def keyRk : HKey → Nat
  | .prf _ | .msg _ => 0
  | .site s => 2 * labelDepth (.inr s) + 2
  | .srch _ i => 5000 + i.val
  | .root => 5000 + TIMES
  | .rootRep j => 5001 + TIMES + j.val
  | .wots _ c => 5003 + TIMES + c.val
  | .mid m => 2 * labelDepth (.inr m.site) + 1

/-- A separate answer for each of the three planted keys. -/
structure RootTab where
  first : BitVec 256
  rep : Fin 2 → BitVec 256
  deriving Inhabited

def RootTab.input (t : RootTab) (j : Fin 2) : BitVec 256 := if j = 0 then t.first else t.rep 0

def HTab.rt (t : HTab) : RootTab := ⟨t .root, fun j => t (.rootRep j)⟩

structure Plant where
  key : SecretKey
  gs : GuardSeed → BitVec 128
  co : CoefTab
  av : Site → BitVec 256
  sr : SrchTab
  rt : RootTab
  /-- Fold answers of the doubled leaves. -/
  mid : MidN → BitVec 256

noncomputable def Plant.pk (w : Plant) : PublicKey := pkRootOf (rootPair w.sr) (w.rt.rep 1)

def Plant.vals (w : Plant) : CircuitVals := valsOf (w.gs, w.co) w.av

abbrev PrfTab : Type := PrfCall → BitVec 256

abbrev MsgTab : Type := Message → BitVec 256

abbrev CtrTab : Type := WotsLeaf → CtrN → BitVec 256

/-- Counter and word of every leaf; `none` if the leaf fails. -/
abbrev CWords : Type := WotsLeaf → Option (Nat × List Nat)

def CWords.words (W : CWords) : WotsLeaf → Option (List Nat) := fun w => (W w).map Prod.snd

def rawOf (raw : CtrTab) (f : WotsLeaf) (c : Nat) : BitVec 256 := raw f (ctrN c)

/-- Counter 0, and the word that the search in the tree below found (layer 0: the few-time top). -/
noncomputable def wordsOf (sr : SrchTab) (_raw : CtrTab) : CWords := fun f =>
  (wordU (skipOK f.l.val) (stream (sr f.sub)) f).map fun ds => (0, ds)

instance : Nonempty Plant := ⟨⟨0, fun _ => 0, fun _ _ => ⟨0, pF_pos⟩, fun _ => 0, fun _ _ => 0, default, fun _ => 0⟩⟩

noncomputable instance : SampleableType MsgTab := have : Finite Message := finite_bitVec256; have := finite_bitVec256; finSampler _

def Plant.tab (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) : HTab
  | .prf c => pa c
  | .msg m => pm m
  | .site s => w.av s
  | .srch x i => w.sr x i
  | .root => w.rt.first
  | .rootRep j => w.rt.rep j
  | .wots f c => raw f c
  | .mid m => w.mid m

end ShrincsGolfCandidate.S2769.Red
