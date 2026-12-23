-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantUp
import ShrincsGolfCandidate.Match.NumPrime
import ShrincsGolfCandidate.S2795.RedOverLaw
set_option debug.skipKernelTC true

/-! # `PlantOver.lean`, part 1 (`RedPlantOver1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (joinAns)

open ShrincsGolfCandidate.S2795.Wire (wireBgsPrf wirePrfMsg)

open ShrincsGolfCandidate.S2795.Red (searchV ReadsFrom CtrN ctrN finSampler finite_bitVec256 finite_bitVec128 BIAS decodeBy gameSk)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

open scoped ENNReal

inductive PrfCall where
  | guard (pos : PosN) (j : Fin D_CALLS)
  | ht (l : Fin 4) (tree : TreeN l.val) (c : Fin (PairedVerify.NewRow.calls l.val))
  deriving DecidableEq

def prfQuery (sk : BitVec 128) : PrfCall → Query
  | .guard pos j => wireBgsPrf pos.val 14 0 j.val sk
  | .ht l tree c => wireHtCall l.val tree.val c.val sk

noncomputable def prfAny : Query → Option (BitVec 128 × PrfCall) := decodeBy (fun _ => True) fun a => prfQuery a.1 a.2

section
open S2795.Wire
theorem pairedCalls_bound : ∀ l < 4, PairedVerify.NewRow.calls l ≤ 315 := by decide

theorem pairedCall_inj {l k t u i j : Nat} {s z : BitVec 128}
    (hl : l < 4) (hk : k < 4) (ht : t < 2^64) (hu : u < 2^64)
    (hi : i < PairedVerify.NewRow.calls l) (hj : j < PairedVerify.NewRow.calls k)
    (e : wireHtCall l t i s = wireHtCall k u j z) : l = k ∧ t = u ∧ i = j ∧ s = z := by
  obtain ⟨_,a,b,c,_,d⟩ := wirePrf_inj (hl.trans (by decide)) (hk.trans (by decide)) ht hu
    ((hi.trans_le (pairedCalls_bound l hl)).trans (by decide))
    ((hj.trans_le (pairedCalls_bound k hk)).trans (by decide)) (by decide) (by decide) e
  exact ⟨a,b,c,d⟩

theorem pairedCall_ne_fts {l t i j : Nat} (s z : BitVec 128) (pos : Nat)
    (hl : l < 4) (ht : t < 2^64) (hi : i < PairedVerify.NewRow.calls l) (hj : j < 63) :
    wireHtCall l t i s ≠ wireBgsPrf pos 14 0 j z := by
  intro e
  have h := wirePrf_inj (hl.trans (by decide)) (by decide) ht (bgsWord1_lt pos 0 0)
    ((hi.trans_le (pairedCalls_bound l hl)).trans (by decide)) (hj.trans (by decide))
    (by decide) (by decide) e
  exact Bool.false_ne_true h.1
end

open S2795.Wire (wirePrf_inj bgsWord1_lt) in
/-- Each physical PRF address identifies its secret key and its table entry.
In particular, tree-wide call indices do not alias guard draws. -/
theorem prfQuery_injective : Function.Injective
    (fun a : BitVec 128 × PrfCall => prfQuery a.1 a.2) := by
  rintro ⟨sk,a⟩ ⟨sk',b⟩ h
  change prfQuery sk a = prfQuery sk' b at h
  cases a with
  | guard p x =>
    cases b with
    | guard p' x' =>
      obtain ⟨_,_,hw,hx,_,hk⟩ := wirePrf_inj (by decide) (by decide)
        (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _) (x.isLt.trans (by decide))
        (x'.isLt.trans (by decide)) (by decide) (by decide) h
      obtain rfl : p = p' := (PkACD.w1_inj (p := p) (q := p') (a := 0) (b := 0)
        (by decide) (by decide) hw).1
      obtain rfl := Fin.ext hx
      exact Prod.ext hk rfl
    | ht l t c =>
      exact absurd h.symm (pairedCall_ne_fts sk' sk p.val l.isLt (PkACD.tree_lt _ t) c.isLt x.isLt)
  | ht l t c =>
    cases b with
    | guard p x =>
      exact absurd h (pairedCall_ne_fts sk sk' p.val l.isLt (PkACD.tree_lt _ t) c.isLt x.isLt)
    | ht l' t' c' =>
      obtain ⟨hl,ht,hc,hk⟩ := pairedCall_inj l.isLt l'.isLt
        (PkACD.tree_lt _ t) (PkACD.tree_lt _ t') c.isLt c'.isLt h
      obtain rfl := Fin.ext hl
      obtain rfl := Fin.ext ht
      obtain rfl := Fin.ext hc
      exact Prod.ext hk rfl

theorem prfAny_roundtrip (sk : BitVec 128) (c : PrfCall) :
    prfAny (prfQuery sk c) = some (sk,c) :=
  S2795.Red.decodeBy_eq (a := (sk,c)) (f := fun a : BitVec 128 × PrfCall => prfQuery a.1 a.2)
    (fun _ _ _ _ e => prfQuery_injective e) trivial

abbrev Fe : Type := Fin P_F

/-- One coefficient frame per tree, shared by every visit and leaf. -/
abbrev Grp : Type := (l : Fin 4) × TreeN l.val

abbrev CoefTab : Type := (g : Grp) → Fin (PairedVerify.NewRow.count g.1.val) → Fe

def ChainSeed.grp (c : ChainSeed) : Grp := ⟨c.l, c.tree⟩

def startNode (co : CoefTab) (c : ChainSeed) : Node := startOf c.l.val (List.ofFn fun j => (co c.grp j).val) c.leaf.val c.ci.val

theorem pF_pos : 0 < P_F := by decide

abbrev GuardDraws := PosN → Fin D_CALLS → BitVec 256

def GuardSeed.idx (g : GuardSeed) := 4 * g.owner.val + g.leaf.val

theorem GuardSeed.idx_lt (g : GuardSeed) : g.idx < 2048 := by
  unfold idx
  omega

/-- All starts at a position come from the same 63 answers, even on a retry. -/
def guardStart (a : GuardDraws) (g : GuardSeed) : BitVec 128 :=
  ((seedRow 2048 (seedDiffs (List.ofFn (a g.pos)))).getD g.idx 0).setWidth 128

theorem guardStart_eq (a : GuardDraws) (g : GuardSeed) :
    guardStart a g = BitVec.ofNat 128
      (Newton.series g.idx 0 (seedDiffs (List.ofFn (a g.pos)))).val := by
  rw [guardStart, List.getD_eq_getElem?_getD,
    Newton.seed_at _ _ _ g.idx_lt (Newton.seed_range _), Option.getD_some]
  simp [S2795.seedNode]

theorem guardStart_row (a : GuardDraws) (g : GuardSeed) :
    (seedRow 2048 (seedDiffs (List.ofFn (a g.pos)))).getD g.idx 0 =
      seedNode (guardStart a g) := by
  rw [List.getD_eq_getElem?_getD, Newton.seed_at _ _ _ g.idx_lt (Newton.seed_range _),
    Option.getD_some, guardStart_eq]

/-- Guard starts and coefficients from all PRF answers. -/
def prfPlant (pa : PrfCall → BitVec 256) : (GuardSeed → BitVec 128) × CoefTab :=
  (guardStart fun p j => pa (.guard p j),
   fun g j => ⟨(coefsOf (PairedVerify.NewRow.count g.1.val) (joinAns (List.ofFn fun c => pa (.ht g.1 g.2 c)))).getD j.val 0 % P_F, Nat.mod_lt _ pF_pos⟩)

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
abbrev HTab : Type := HKey → BitVec 256

def HTab.vals (t : HTab) : CircuitVals := valsOf (prfPlant fun c => t (.prf c)) fun s => t (.site s)

def HTab.sr (t : HTab) : SrchTab := fun x i => t (.srch x i)

def HTab.siteQ (t : HTab) (s : Site) : Query := canonicalQuery t.vals s

/-- Counter answers of leaf `w`, for carry 0. Kept for files outside `Red*`; the plant no longer asks them. -/
def HTab.raw (t : HTab) (w : WotsLeaf) (c : Nat) : BitVec 256 := t (.wots w (ctrN c))

/-- The counter search of 2,762 on the counter answers `f`. Kept for files outside `Red*`. -/
def Reads (l : Nat) (f : Nat → BitVec 256) (c : Nat) : Prop := c < htMaxCtr l ∧ ReadsFrom (decodeHWotsTarget l 0) (skipOK l) f c 0 SKIP_K

def searchRaw (l : Nat) (f : Nat → BitVec 256) : Option (Nat × List Nat) := searchV (decodeHWotsTarget l 0) (skipOK l) f (htMaxCtr l) 0 SKIP_K

/-- The pair that leaf `w` signs; `none` if the search below failed. -/
noncomputable def msgPair (v : CircuitVals) (sr : SrchTab) (w : WotsLeaf) : Option (Node × Node) := topA v (sr w.sub) w.sub

def topTree : STree := .ht 3 ⟨0, by decide⟩

/-- Children of the public root. Keygen hashes two zero nodes if the search fails. -/
noncomputable def rootPair (v : CircuitVals) (sr : SrchTab) : Node × Node := (topPair v (sr topTree) topTree).getD (0, 0)

open Classical in
noncomputable def keyLoc (sk : SecretKey) (t : HTab) : HKey → Option Query
  | .prf c => some (prfQuery (skSeedOf sk) c)
  | .msg m => some (wirePrfMsg (skPrfOf sk) m)
  | .site s => if s.virtual || s.inSearch then none else some (t.siteQ s)
  | .srch x i => (callsOf t.vals (t.sr x) x)[i.val]?
  | .root => some (rootQuery (rootPair t.vals t.sr).1 (rootPair t.vals t.sr).2)
  | .rootRep j => some (rootRepQuery j (if j = 0 then t .root else t (.rootRep 0)))
  | .wots _ _ => none

/-- Reserve a disjoint interval for each layer, in signing order.
The entire parent interval precedes every message offer of its child. -/
def STree.stage : STree → Nat
  | .ht l _ => 3 - l.val
  | .fts _ => 4

def keyRk : HKey → Nat
  | .prf _ | .msg _ => 0
  | .site s => 2 * labelDepth (.inr s) + 2
  | .srch t i => 5000 + t.stage * TIMES + i.val
  | .root => 5000 + 5 * TIMES
  | .rootRep j => 5001 + 5 * TIMES + j.val
  | .wots _ c => 5003 + 5 * TIMES + c.val


theorem parent_before (w : WotsLeaf) (i j : TimeN) :
    keyRk (.srch (.ht w.l w.tree) i) < keyRk (.srch w.sub j) := by
  have hl := w.l.isLt
  have hi := i.isLt
  unfold WotsLeaf.sub
  split <;> simp only [keyRk, STree.stage] <;> unfold TIMES at * <;> omega

/-- A separate answer for each of the three planted keys. -/
structure RootTab where
  first : BitVec 256
  rep : Fin 2 → BitVec 256
  deriving Inhabited

def RootTab.input (t : RootTab) (j : Fin 2) : BitVec 256 := if j = 0 then t.first else t.rep 0

def HTab.rt (t : HTab) : RootTab := ⟨t .root, fun j => t (.rootRep j)⟩

structure Plant where
  key : SecretKey
  draws : GuardDraws
  co : CoefTab
  av : Site → BitVec 256
  sr : SrchTab
  rt : RootTab

def Plant.gs (w : Plant) : GuardSeed → BitVec 128 := guardStart w.draws

def Plant.vals (w : Plant) : CircuitVals := valsOf (w.gs, w.co) w.av

noncomputable def Plant.pk (w : Plant) : PublicKey :=
  pkRootOf (rootPair w.vals w.sr) (w.rt.rep 1)

abbrev PrfTab : Type := PrfCall → BitVec 256

abbrev MsgTab : Type := Message → BitVec 256

abbrev CtrTab : Type := WotsLeaf → CtrN → BitVec 256

/-- Counter and word of every leaf; `none` if the leaf fails. -/
abbrev CWords : Type := WotsLeaf → Option (Nat × List Nat)

def CWords.words (W : CWords) : WotsLeaf → Option (List Nat) := fun w => (W w).map Prod.snd

def rawOf (raw : CtrTab) (f : WotsLeaf) (c : Nat) : BitVec 256 := raw f (ctrN c)

/-- Counter 0, and the word that the search in the tree below found (layer 0: the few-time top). -/
noncomputable def wordsOf (v : CircuitVals) (sr : SrchTab) (_raw : CtrTab) : CWords := fun f =>
  (wordU (skipOK f.l.val) v (stream (sr f.sub)) f).map fun ds => (0, ds)

instance : Nonempty Plant := ⟨⟨0, fun _ _ => 0, fun _ _ => ⟨0, pF_pos⟩, fun _ => 0, fun _ _ => 0, default⟩⟩

noncomputable instance : SampleableType MsgTab := have : Finite Message := finite_bitVec256; have := finite_bitVec256; finSampler _

def Plant.tab (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) : HTab
  | .prf c => pa c
  | .msg m => pm m
  | .site s => w.av s
  | .srch x i => w.sr x i
  | .root => w.rt.first
  | .rootRep j => w.rt.rep j
  | .wots f c => raw f c

end ShrincsGolfCandidate.S2769.Red
