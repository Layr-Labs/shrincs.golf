-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
import ShrincsGolfCandidate.Match.Paired2753
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.RedOverWots
import ShrincsGolfCandidate.S2795.RedDiscFts
set_option debug.skipKernelTC true

/-! # `PlantSite.lean`, part 1 (`RedPlantSite1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795 (KIND_F_HT)
open ShrincsGolfCandidate.S2769.Scheme.Fold ShrincsGolfCandidate.S2769.Fold
open ShrincsGolfCandidate.S2795.Wire (wireCircuit wireBgsGuard wireBgsMerge wireBgsNode)

open ShrincsGolfCandidate.S2795.Red (putT putT_lt putT_putT cap_pos cap_le roundL_pos roundL_le nOwners_le)

def htTreeBits : Nat → Nat | 0 => 28 | 1 => 18 | 2 => 9 | _ => 0

def htLeaf (l pos : Nat) : Nat := pos / 2 ^ htBitOffset l % 2 ^ htHeight l

/-- log2 of the number of round-0 owners at position number `pos`, and that number. -/
def posULog (pos : Nat) : Nat := 4 + (shallow 1 (htLeaf 1 pos) + shallow 3 (htLeaf 3 pos))

def posU (pos : Nat) : Nat := 2 ^ posULog pos

theorem shallow_le (l lf : Nat) : shallow l lf ≤ 1 := by unfold shallow; split_ifs <;> decide

theorem posULog_le (pos : Nat) : posULog pos ≤ 6 := by
  have := shallow_le 1 (htLeaf 1 pos); have := shallow_le 3 (htLeaf 3 pos); unfold posULog; omega

theorem posU_le (pos : Nat) : posU pos ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) (posULog_le pos)

theorem nOwners_posU_le (pos r : Nat) : nOwners (posU pos) r ≤ 512 := nOwners_le (posU_le pos) r

theorem htN_le_pow : ∀ l < 4, htN l ≤ 2 ^ htHeight l := by decide

theorem htBits_sum : ∀ l < 4, htBitOffset l + htHeight l + htTreeBits l = 37 := by decide

theorem htTreeBits_succ : ∀ l < 3, htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by decide

theorem htTree_lt {l pos : Nat} (hl : l < 4) (hp : pos < 2 ^ 37) : htTree l pos < 2 ^ htTreeBits l := by
  unfold htTree
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, htBits_sum l hl]; exact hp

theorem HTPos.lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 992 ∧ p.lf2.val < 512 ∧ p.lf3.val < 412 :=
  ⟨p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt⟩

theorem HTPos.nat_lt (p : HTPos) : p.nat < 2 ^ 37 := by have := HTPos.lt p; unfold HTPos.nat; omega

theorem leafAt_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  exacts [p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt]

abbrev PosN : Type := Fin (2 ^ 37)

abbrev TreeN (l : Nat) : Type := Fin (2 ^ htTreeBits l)

abbrev OwnerN (pos r : Nat) : Type := Fin (nOwners (posU pos) r)

def posFin (p : HTPos) : PosN := ⟨p.nat, HTPos.nat_lt p⟩

structure WotsLeaf where
  l : Fin 4
  tree : TreeN l.val
  leaf : Fin (htN l.val)
  deriving DecidableEq

/-- Leaf of layer `l` on the route of `p`. -/
def wotsLeafAt (l : Fin 4) (p : HTPos) : WotsLeaf := ⟨l, ⟨htTree l.val p.nat, htTree_lt l.isLt (HTPos.nat_lt p)⟩, ⟨p.leafAt l.val, leafAt_lt p l.isLt⟩⟩

/-- Number of the tree (layers 1 to 3) or few-time instance (layer 0) that leaf `w` signs. -/
def WotsLeaf.below (w : WotsLeaf) : Nat := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val

theorem WotsLeaf.below_lt (w : WotsLeaf) : w.below < 2 ^ (htTreeBits w.l.val + htHeight w.l.val) := by
  have h1 : w.tree.val + 1 ≤ 2 ^ htTreeBits w.l.val := w.tree.isLt
  have h2 := lt_of_lt_of_le w.leaf.isLt (htN_le_pow w.l.val w.l.isLt)
  unfold WotsLeaf.below
  calc _ < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
    _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1

structure GuardSeed where
  pos : PosN
  owner : Fin 512
  leaf : Fin 4
  deriving DecidableEq

structure ChainSeed where
  l : Fin 4
  tree : TreeN l.val
  leaf : Fin (htN l.val)
  ci : Fin (htL l.val)
  deriving DecidableEq

abbrev Seed : Type := GuardSeed ⊕ ChainSeed

inductive Site where
  | bgsGuard (pos : PosN) (owner : Fin 512) (leaf : Fin 4) (step : Fin 17)
  | bgsMerge (pos : PosN) (r : Fin 14) (owner : OwnerN pos.val r.val) (leaf : Fin (2 ^ roundL r.val))
  | bgsEdge (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ (d.val + 1)))
      (step : Fin (CodeW.capAt (posU pos.val) owner.val r.val d.val))
  /-- Node at depth `d > 0` of an owner tree. -/
  | bgsNode (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ d.val)) (hd : d.val ≠ 0)
  | htF (l : Fin 4) (tree : TreeN l.val) (leaf : Fin (htN l.val)) (ci : Fin (htL l.val)) (step : Fin (PairedVerify.NewRow.width l.val ci.val - 1))
  | htLeaf (l : Fin 4) (tree : TreeN l.val) (leaf : Fin (htN l.val)) (nonce : Fin (mNonce l.val))
  deriving DecidableEq

/-- A masked octet is identified by its full group number. Round one
can have two octets over the same child. Their raw owners are disjoint. -/
structure MergeGroup where
  pos : PosN
  r : Fin 14
  t : Fin 1024
  size : t.val < smGroups (posU pos.val) r.val
  masked : smMaskedAt (posU pos.val) r.val (t.val % 512) = true
  deriving DecidableEq

theorem masked_pos {U r t : Nat} (h : smMaskedAt U r t = true) : 1 ≤ r := by
  by_contra hb
  have hr : r = 0 := by omega
  subst r
  change Nat.testBit 0 (smClass t) = true at h
  simp at h

theorem MergeGroup.round (g : MergeGroup) : 1 ≤ g.r.val :=
  masked_pos g.masked

theorem MergeGroup.width (g : MergeGroup) :
    roundL g.r.val = if g.r.val = 1 then 4 else 3 := by
  have := g.round
  have := g.r.isLt
  unfold roundL
  split_ifs <;> omega

theorem posU_cases (p : Nat) : posU p = 16 ∨ posU p = 32 ∨ posU p = 64 := by
  have lo : 4 ≤ posULog p := by unfold posULog; omega
  have hi := posULog_le p
  unfold posU
  interval_cases posULog p <;> decide

theorem owners_one (p : Nat) :
    nOwners (posU p) 1 = 256 ∨ nOwners (posU p) 1 = 512 := by
  rcases posU_cases p with h|h|h <;> rw [h] <;> decide

theorem MergeGroup.owner_lt (g : MergeGroup) (j : Fin 8) :
    smOwnerAt g.r.val g.t.val j.val < nOwners (posU g.pos.val) g.r.val := by
  have hs := g.size
  have hr := g.round
  have ht := g.r.isLt
  by_cases h : g.r.val = 1
  · simp only [smGroups, smOwnerAt, h, if_true] at hs ⊢
    rcases owners_one g.pos.val with ho|ho <;> rw [ho] at hs ⊢ <;> omega
  · simp only [smGroups, smOwnerAt, if_neg h, if_pos (show 2 ≤ g.r.val ∧ g.r.val < 14 by omega),
      smOwner, nOwners, if_neg (show g.r.val ≠ 0 by omega)] at hs ⊢
    omega

def MergeGroup.leaf (g : MergeGroup) : Nat := g.t.val % 2 ^ roundL g.r.val

theorem MergeGroup.leaf_lt (g : MergeGroup) : g.leaf < 2 ^ roundL g.r.val :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

def MergeGroup.site (g : MergeGroup) (j : Fin 8) : Site :=
  .bgsMerge g.pos g.r ⟨smOwnerAt g.r.val g.t.val j.val, g.owner_lt j⟩ ⟨g.leaf, g.leaf_lt⟩

theorem group_child (r o x : ℕ) : smGroup r o x % 512 = child r o x := by
  unfold smGroup child; split <;> omega

theorem group_lt {p : PosN} {r : Fin 14} (hr : 1 ≤ r.val)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) :
    smGroup r.val o.val x.val < smGroups (posU p.val) r.val := by
  have ho := o.isLt
  have hc : child r.val o.val x.val < 512 := Nat.mod_lt _ (by decide)
  by_cases h : r.val = 1
  · simp only [smGroups, smGroup, h, if_true] at ho hc ⊢
    rcases owners_one p.val with hu|hu <;> rw [hu] at ho ⊢ <;> omega
  · simp only [smGroups, smGroup, if_neg h,
      if_pos (show 2 ≤ r.val ∧ r.val < 14 by omega), Nat.add_zero]
    exact hc

theorem group_bound (p r : ℕ) : smGroups (posU p) r ≤ 1024 := by
  have := nOwners_posU_le p r
  unfold smGroups
  split_ifs <;> omega

def Site.shared : Site → Bool
  | .bgsMerge p r o x => smMaskedAt (posU p.val) r.val (child r.val o.val x.val)
  | _ => false

def Site.lane : Site → Nat
  | .bgsMerge _ r o _ => smLaneAt r.val o.val
  | _ => 0

def Site.virtual (s : Site) : Bool := s.shared && decide (s.lane < 3)

def Site.group (s : Site) (h : s.shared = true) : MergeGroup := by
  cases s with
  | bgsMerge p r o x =>
    change smMaskedAt (posU p.val) r.val (child r.val o.val x.val) = true at h
    have hs := group_lt (p := p) (r := r) (masked_pos h) o x
    exact ⟨p, r, ⟨_, hs.trans_le (group_bound _ _)⟩, hs, by
      dsimp only; rw [group_child]; exact h⟩
  | _ => cases h

def firstLane (j : Nat) : Fin 8 := ⟨smFst j, by unfold smFst; split <;> decide⟩
def secondLane (j : Nat) : Fin 8 := ⟨smSnd j, by unfold smSnd; split <;> decide⟩

def Site.sources (s : Site) : Option (Site × Site) :=
  if h : s.virtual = true then
    let g := s.group (Bool.and_eq_true_iff.mp h).1
    some (g.site (firstLane s.lane), g.site (secondLane s.lane))
  else none

def Site.readSites (s : Site) : List Site :=
  match s.sources with
  | some (a, b) => [a, b]
  | none => [s]

abbrev Label : Type := Seed ⊕ Site

def guardLabel (pos : PosN) (owner : Fin 512) (leaf : Fin 4) : (st : Nat) → st ≤ 17 → Label
  | 0, _ => .inl (.inl ⟨pos, owner, leaf⟩)
  | k + 1, h => .inr (.bgsGuard pos owner leaf ⟨k, h⟩)

def edgeLabel (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ (d.val + 1))) :
    (st : Nat) → st ≤ CodeW.capAt (posU pos.val) owner.val r.val d.val → Label
  | 0, _ =>
    if hb : d.val + 1 = roundL r.val then
      if h14 : r.val = 14 then
        .inr (.bgsGuard pos ⟨owner.val, lt_of_lt_of_le owner.isLt (nOwners_posU_le _ _)⟩
          ⟨idx.val, lt_of_lt_of_eq idx.isLt (by rw [hb, h14]; rfl)⟩ ⟨16, by decide⟩)
      else .inr (.bgsMerge pos ⟨r.val, by omega⟩ owner ⟨idx.val, lt_of_lt_of_eq idx.isLt (by rw [hb])⟩)
    else .inr (.bgsNode pos r owner ⟨d.val + 1, by omega⟩ idx (Nat.succ_ne_zero _))
  | k + 1, h => .inr (.bgsEdge pos r owner d idx ⟨k, h⟩)

theorem owner_cap (U o : Nat) (r : Fin 15) (d : Fin (roundL r.val)) :
    0 < CodeW.capAt U o r d ∧ CodeW.capAt U o r d ≤ 12 := by
  by_cases h : r.val = 1
  · have hd : d.val < 4 := d.isLt.trans_le (roundL_le _)
    generalize d.val = k at *
    rw [h]; unfold CodeW.capAt CodeW.capsAt
    split_ifs <;> interval_cases k <;> decide
  · simp only [CodeW.capAt, CodeW.capsAt, if_neg h]
    exact (by decide : ∀ i < 15, ∀ j < roundL i, 0 < cap i j ∧ cap i j ≤ 12)
      _ r.isLt _ d.isLt

def edgeEnd (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ (d.val + 1))) : Label :=
  .inr (.bgsEdge pos r owner d idx ⟨CodeW.capAt (posU pos.val) owner.val r.val d.val - 1, Nat.sub_lt ((owner_cap _ _ r d).1) (by decide)⟩)

/-- The two chain ends on top of an owner. They feed the search in round 0, and the merged parent leaves in rounds 1 to 14. -/
def topEdge (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (b : Fin 2) : Label := edgeEnd pos r owner ⟨0, roundL_pos r.val⟩ b

def chainLabel (l : Fin 4) (tree : TreeN l.val) (leaf : Fin (htN l.val)) (ci : Fin (htL l.val)) : (st : Nat) → st ≤ PairedVerify.NewRow.width l.val ci.val - 1 → Label
  | 0, _ => .inl (.inr ⟨l, tree, leaf, ci⟩)
  | k + 1, h => .inr (.htF l tree leaf ci ⟨k, h⟩)

theorem child_lt {U r o x : Nat} (ho : o < nOwners U r) (hx : x < 2 ^ roundL r) : child r o x < nOwners U (r + 1) :=
  ShrincsGolfCandidate.S2795.Red.child_lt ho hx

theorem foldShape (l : Fin 4) : (PairedVerify.row l.val).plain + 9 = htL l.val ∧ htL l.val ≤ 22 := by
  fin_cases l <;> decide

theorem width_le (l c : Nat) : PairedVerify.NewRow.width l c ≤ 54 := by
  have h : htW l ≤ 54 := by unfold htW; split <;> decide
  exact (Nat.sub_le _ _).trans h

def endLabel (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val)) : Label :=
  chainLabel l tree lf c (PairedVerify.NewRow.width l c - 1) le_rfl

/-- Only the actual earlier ends are parents. An odd tail is padded by
the zero bytes of the circuit query. -/
def foldEnds (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val))
    (st : Nat) (hc : (PairedVerify.row l).plain ≤ c.val) : List Label :=
  let r := PairedVerify.row l
  let i := r.ix c st
  have h := r.earlier (c := c.val) hc (r.top c - 1 - st)
  endLabel l tree lf ⟨r.left i, h.2.1.trans c.isLt⟩ ::
    if hp : r.pad i then [] else [endLabel l tree lf ⟨r.left i+1, (h.2.2 hp).trans c.isLt⟩]

/-- Inputs of a site, in the order of the query. -/
def parents : Site → List Label
  | .bgsGuard pos owner leaf step => [guardLabel pos owner leaf step.val step.isLt.le]
  | .bgsMerge pos r owner leaf =>
    let c : OwnerN pos.val (r.val + 1) := ⟨child r.val owner.val leaf.val, child_lt owner.isLt leaf.isLt⟩
    [topEdge pos ⟨r.val + 1, by omega⟩ c 0, topEdge pos ⟨r.val + 1, by omega⟩ c 1]
  | .bgsEdge pos r owner d idx step => [edgeLabel pos r owner d idx step.val step.isLt.le]
  | .bgsNode pos r owner d idx _ =>
    [edgeEnd pos r owner d ⟨2 * idx.val, by have := idx.isLt; rw [pow_succ]; omega⟩,
     edgeEnd pos r owner d ⟨2 * idx.val + 1, by have := idx.isLt; rw [pow_succ]; omega⟩]
  | .htF l tree leaf ci step => chainLabel l tree leaf ci step.val step.isLt.le :: if hc : ci.val < (PairedVerify.row l.val).plain then [] else foldEnds l tree leaf ci step.val (by omega)
  | .htLeaf l tree leaf _ => (List.finRange 3).map fun j => endLabel l tree leaf ⟨(PairedVerify.row l.val).plain + 6 + j.val, by have := (foldShape l).1; omega⟩

/-- Larger than the depth of every input. -/
def labelDepth : Label → Nat
  | .inl _ => 0
  | .inr (.bgsGuard _ _ _ step) => 1 + step.val
  | .inr (.bgsMerge p r o x) =>
    (14 - r.val) * 100 + (if (Site.bgsMerge p r o x).virtual then 1 else 0)
  | .inr (.bgsEdge _ r _ d _ step) => (14 - r.val) * 100 + 22 + (3 - d.val) * 18 + step.val
  | .inr (.bgsNode _ r _ d _ _) => (14 - r.val) * 100 + 22 + (3 - d.val) * 18 + 16
  | .inr (.htF _ _ _ ci step) => 64 * ci.val + 1 + step.val
  | .inr (.htLeaf ..) => 1500

theorem mem_foldEnds {l : Fin 4} {tree : TreeN l.val} {lf : Fin (htN l.val)}
    {c : Fin (htL l.val)} {st : Nat} {hc : (PairedVerify.row l).plain ≤ c.val} {u : Label}
    (h : u ∈ foldEnds l tree lf c st hc) :
    ∃ d : Fin (htL l.val), d.val < c.val ∧ u = endLabel l tree lf d := by
  have he := (PairedVerify.row l).earlier (c := c.val) hc ((PairedVerify.row l).top c - 1 - st)
  simp only [foldEnds, List.mem_cons] at h
  rcases h with rfl | h
  · exact ⟨_,he.2.1,rfl⟩
  · split at h
    · cases h
    · exact ⟨_,he.2.2 (by assumption), List.mem_singleton.1 h⟩

theorem labelDepth_end (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val)) :
    labelDepth (endLabel l tree lf c) ≤ 64 * c.val + 54 := by
  have key : ∀ st (hst : st ≤ PairedVerify.NewRow.width l c - 1),
      labelDepth (chainLabel l tree lf c st hst) ≤ 64 * c.val + st
    | 0, _ => Nat.zero_le _
    | _ + 1, _ => by simp only [chainLabel, labelDepth]; omega
  exact (key _ le_rfl).trans (Nat.add_le_add_left ((Nat.sub_le _ _).trans (width_le l c)) _)

def siteRed : Site → BitVec 256 → Node
  | .bgsGuard _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .bgsMerge p r o x => if (Site.bgsMerge p r o x).shared then mergeNodeOf else chainNodeOf
  | .htLeaf l .. => leafNodeOf l.val
  | _ => chainNodeOf

def siteQuery : Site → List Node → Query
  | .bgsGuard pos owner leaf step, xs => wireBgsGuard pos.val 14 owner.val 2 leaf.val step.val (xs.getD 0 0)
  | .bgsMerge pos r owner leaf, xs => wireBgsMerge pos.val r.val owner.val leaf.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsEdge pos r owner d idx step, xs => wireBgsGuard pos.val r.val owner.val d.val idx.val step.val (xs.getD 0 0)
  | .bgsNode pos r owner d idx _, xs => wireBgsNode pos.val r.val owner.val d.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  /- One node, or with the one or two ends that an absorbing step takes. -/
  | .htF l tree leaf ci step, xs => wireCircuit 1 (by decide) KIND_F_HT l.val tree.val leaf.val ci.val step.val xs
  | .htLeaf l tree leaf n, xs => wireFoldLeaf l.val tree.val leaf.val n.val xs

/-- Starts and site answers. -/
structure CircuitVals where
  gs : GuardSeed → BitVec 128
  st : ChainSeed → Node
  av : Site → BitVec 256

/-- Synthesis reads the two full answers. The virtual slot itself is unused. -/
def siteValue (av : Site → BitVec 256) (s : Site) : Node :=
  match s.sources with
  | some (a, b) => smSyn (smA s.lane) (av a) (av b)
  | none => siteRed s (av s)

def labelNode (v : CircuitVals) : Label → Node
  | .inl (.inl g) => seedNode (v.gs g)
  | .inl (.inr c) => v.st c
  | .inr s => siteValue v.av s

def canonicalQuery (v : CircuitVals) (s : Site) : Query := siteQuery s ((parents s).map (labelNode v))

/-- The nonce is part of the address. All nonce variants read the same three ends. -/
def siteAns (h : Hash) (v : CircuitVals) (s : Site) : BitVec 256 :=
  if s.virtual then v.av s else h (canonicalQuery v s)

theorem siteAns_of_single (h : Hash) (v : CircuitVals) (s : Site) (hv : s.virtual = false) :
    siteAns h v s = h (canonicalQuery v s) := by
  simp only [siteAns, hv, Bool.false_eq_true, if_false]

theorem leaf_parents (l : Fin 4) (t : TreeN l.val) (lf : Fin (htN l.val))
    (i j : Fin (mNonce l.val)) : parents (.htLeaf l t lf i) = parents (.htLeaf l t lf j) := rfl

/-- Ordered verifier calls at a merge, with the same candidate pair in both queries. -/
def mergeQueries (s : Site) (tp : Node × Node) : List Query :=
  s.readSites.map fun a => siteQuery a [tp.1, tp.2]

def mergeEval (h : Hash) (s : Site) (tp : Node × Node) : Node :=
  siteValue (fun a => h (siteQuery a [tp.1, tp.2])) s

/-- The parent search selects the sibling nonce before the child's offer. -/
def auth0Site (w : WotsLeaf) (n : Fin (mNonce w.l.val)) : Site :=
  if h : w.leaf.val ^^^ 1 < htN w.l.val then .htLeaf w.l w.tree ⟨w.leaf.val ^^^ 1, h⟩ n
  else .htLeaf w.l w.tree w.leaf n

def auth0CarryOf (v : CircuitVals) (w : WotsLeaf) (n : Fin (mNonce w.l.val)) : Nat :=
  (auth0Strip w.l.val (labelNode v (.inr (auth0Site w n)))).2

def swapC (l c : Nat) (t : Nat) : Nat := if c < htCarryT l then Equiv.swap 0 c t else t

def shiftRaw (l c : Nat) (y : BitVec 256) : BitVec 256 :=
  if hWotsX y < K_HIT_144 * htCarryT l * N_HTX l then
    BitVec.ofNat 256 (2 ^ 144 * (y.toNat / 2 ^ 144) + putT (N_HTX l) (htCarryT l) (swapC l c) (hWotsX y)) else y

end ShrincsGolfCandidate.S2769.Red
