/-
GAME stream (blind side), hops H5 / H6 of `big/HOPS.md` (section 1, "History, closure, hidden") for
the scheme's sites: what a returned signature discloses, the closure of the disclosures in closed
form, and all-or-nothing of the compression inputs.

* `Disc`: what ONE returned signature shows of the slot labels (`big/SPEC.md` 9.1), all at once:
  for every layer the one-time key that signs and the digits of its layer codeword (the signature
  carries position `radix - 1 - x c` of chain `c`); the few-time instance, and for every tree of the
  forest the opened child and its codeword (a revealed group shows position `w - 1 - a c` of each of
  its chains, a hidden group shows position `w2 - 1 - b` of its group chain). `slots d` is the set
  of sites whose labels the signature carries.
  A disclosure is a whole signature. The interface of the blind game (`BlindSites.AdvSpec`) has no
  other way to read a slot label, so a program that calls the disclosure oracle once per RETURNED
  signature, after its digest search and all its layer searches have succeeded, reads no slot label
  on behalf of a request that fails: the condition on the order of reads of
  `notes/VERIFY-HOPS.md` (C4, C5). Node labels are read through the node-label oracle at any time.
  The sum conditions of the codewords (`sum x = V`, `sum a = d_g` is in the type of a chain tuple,
  `j` hidden groups, `sum b = d_h`) are not asked: nothing below needs them.
* `IsChain.pub_iff`: in any system of sites, a position of a chain is in the forward closure of a
  set exactly when a position at or below it is in the set, or the start of the chain is in the
  closure.
* The closure of a list of disclosures, in closed form:
  `pub_oslot` (a one-time chain value: some disclosure names its key with a transmitted position at
  or below it), `pub_fslot` (a child chain value: some disclosure opened the child with the group
  revealed and a transmitted position at or below it), `pub_gslot` (a group-chain value: some
  disclosure revealed the group, or hid it with a transmitted position at or below it), and for the
  compression inputs `pub_oend` (all chain ends of a key: the key has signed), `pub_fend` (all chain
  ends of a group: the group was revealed once), `pub_gend` (all group-chain ends of a child: the
  child was opened once). The right-hand sides do not depend on the chain, resp. the group: the
  inputs of a compression are all in the closure or all outside it.
* `slots_aon : AON sites slots`: all-or-nothing in the form the blind game uses (a tuple site whose
  parents are not all in the closure has at least two parents outside it; `l, s, k ≥ 2`).
* Consequences, for every adversary with coins, hash calls, signature disclosures and node-label
  reads: `disclosure_real_le_blind` (fixed table and residual function, `Sec/BlindSitesSound`) and
  `disclosure_lazy` (uniform table, the contract's lazy random oracle, `Sec/BlindSitesLazy`), with
  the hash calls charged by class at `Sites.siteRate`.

What this file does NOT contain: the label-reading signer that produces a `Disc` from an accepted
digest and the layer digits, and the proof that it calls the disclosure oracle for returned
signatures only (`Sec/Labels`); the link between this closure and `Cover.Derivable` / the
classification of the extraction stream (the closed forms above are stated for that link); the
classes ODIG and MDIG.
-/
import ShrincsGolfCandidate.BigRung.Sec.SitesLaws
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

namespace ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure

open ShrincsGolf ENNReal OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
open ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound (disclosed AON mem_disclosed)

/-! ### Chains in a system of sites -/

section Chain

variable {S : SiteSystem} {n : ℕ}

/-- `slot` lists the positions of a chain of the system: every position above the start is a site
that is not a source and reads exactly the position below it, a slot label. Nothing is asked of the
start `slot 0`. -/
structure IsChain (S : SiteSystem) {n : ℕ} (slot : Fin n → S.Site) : Prop where
  /-- Position `p + 1` reads position `p`. -/
  step : ∀ (p : ℕ) (h : p + 1 < n), S.kind (slot ⟨p + 1, h⟩) ≠ .source ∧
    S.parents (slot ⟨p + 1, h⟩) = [slot ⟨p, Nat.lt_of_succ_lt h⟩] ∧
    S.width (slot ⟨p, Nat.lt_of_succ_lt h⟩) = .w129

variable {slot : Fin n → S.Site} {base : Finset S.Site}

/-- The closure contains the position above a position it contains. -/
theorem IsChain.pub_succ (hc : IsChain S slot) (p : ℕ) (h : p + 1 < n)
    (hp : Pub S base (slot ⟨p, Nat.lt_of_succ_lt h⟩)) : Pub S base (slot ⟨p + 1, h⟩) := by
  obtain ⟨hk, hpar, _⟩ := hc.step p h
  refine Pub.step hk fun u hu _ => ?_
  rw [hpar, List.mem_singleton] at hu
  rw [hu]
  exact hp

/-- The closure is closed upwards along a chain. -/
theorem IsChain.pub_up (hc : IsChain S slot) {p' p : Fin n} (hle : p' ≤ p)
    (h : Pub S base (slot p')) : Pub S base (slot p) := by
  have key : ∀ m, p'.val ≤ m → ∀ hm : m < n, Pub S base (slot ⟨m, hm⟩) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact h
    | succ m _ ih => intro hm; exact hc.pub_succ m hm (ih (Nat.lt_of_succ_lt hm))
  exact key p.val hle p.isLt

/-- **The closure along a chain.** A position of a chain is in the forward closure of `base` exactly
when a position at or below it is in `base`, or the start of the chain is in the closure. -/
theorem IsChain.pub_iff (hc : IsChain S slot) (p : Fin n) :
    Pub S base (slot p) ↔
      (∃ p' : Fin n, p' ≤ p ∧ slot p' ∈ base) ∨ ∃ h0 : 0 < n, Pub S base (slot ⟨0, h0⟩) := by
  constructor
  · obtain ⟨p, hp⟩ := p
    induction p with
    | zero => exact fun h => Or.inr ⟨hp, h⟩
    | succ p ih =>
      intro h
      obtain ⟨_, hpar, hw⟩ := hc.step p hp
      rcases BlindSystem.pub_iff.mp h with hb | ⟨_, hr⟩
      · exact Or.inl ⟨⟨p + 1, hp⟩, le_rfl, hb⟩
      · have hpub : Pub S base (slot ⟨p, Nat.lt_of_succ_lt hp⟩) :=
          (hr _ (by rw [hpar]; exact List.mem_singleton_self _)).pub hw
        rcases ih (Nat.lt_of_succ_lt hp) hpub with ⟨p', hle, hmem⟩ | h0
        · exact Or.inl ⟨p', le_trans hle (Fin.le_def.mpr (Nat.le_succ p)), hmem⟩
        · exact Or.inr h0
  · rintro (⟨p', hle, hmem⟩ | ⟨h0, h⟩)
    · exact hc.pub_up hle (Pub.base hmem)
    · exact hc.pub_up (Fin.le_def.mpr (Nat.zero_le _)) h

end Chain

/-! ### The chains of the scheme -/

/-- The values of chain `c` of one-time key `(i, q)` form a chain (start: OSEED, steps: OSTEP). -/
theorem isChain_oslot (i : Fin LAYERS) (q : BitVec 40) (c : Fin (layer i).chains) :
    IsChain sites (Site.oslot i q c) where
  step _ _ := ⟨(fun hk => nomatch hk), rfl, Site.width_oslot ..⟩

/-- The values of chain `c` of group `g` of a child form a chain (start: FSEED, steps: FSTEP). -/
theorem isChain_fslot (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s) :
    IsChain sites (Site.fslot idx gc g c) where
  step _ _ := ⟨(fun hk => nomatch hk), rfl, Site.width_fslot ..⟩

/-- The values of the group chain of group `g` of a child form a chain (start: FGRP, steps:
FGSTEP). -/
theorem isChain_gslot (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) :
    IsChain sites (Site.gslot idx gc g) where
  step _ _ := ⟨(fun hk => nomatch hk), rfl, Site.width_gslot ..⟩

/-! ### Which object a slot site belongs to -/

/-- The one-time key `(layer, key index)` of a one-time chain value; `none` for every other site. -/
def keyOf : Site → Option (Fin LAYERS × BitVec 40)
  | .oseed i q _ => some (i, q)
  | .ostep i q _ _ => some (i, q)
  | _ => none

/-- The group `(instance, child, group)` of a child chain value; `none` for every other site. -/
def chainOf : Site → Option (BitVec 40 × BitVec 12 × Fin child.k)
  | .fseed idx gc g _ => some (idx, gc, g)
  | .fstep idx gc g _ _ => some (idx, gc, g)
  | _ => none

/-- The group `(instance, child, group)` of a group-chain value; `none` for every other site. -/
def groupOf : Site → Option (BitVec 40 × BitVec 12 × Fin child.k)
  | .fgrp idx gc g => some (idx, gc, g)
  | .fgstep idx gc g _ => some (idx, gc, g)
  | _ => none

section Coordinates

variable (i : Fin LAYERS) (q : BitVec 40) (idx : BitVec 40) (gc : BitVec 12)

theorem keyOf_oslot (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    keyOf (Site.oslot i q c p) = some (i, q) := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem keyOf_fslot (g : Fin child.k) (c : Fin child.s) (p : Fin child.w) :
    keyOf (Site.fslot idx gc g c p) = none := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem keyOf_gslot (g : Fin child.k) (p : Fin child.w2) :
    keyOf (Site.gslot idx gc g p) = none := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem chainOf_oslot (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    chainOf (Site.oslot i q c p) = none := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem chainOf_fslot (g : Fin child.k) (c : Fin child.s) (p : Fin child.w) :
    chainOf (Site.fslot idx gc g c p) = some (idx, gc, g) := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem chainOf_gslot (g : Fin child.k) (p : Fin child.w2) :
    chainOf (Site.gslot idx gc g p) = none := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem groupOf_oslot (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    groupOf (Site.oslot i q c p) = none := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem groupOf_fslot (g : Fin child.k) (c : Fin child.s) (p : Fin child.w) :
    groupOf (Site.fslot idx gc g c p) = none := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem groupOf_gslot (g : Fin child.k) (p : Fin child.w2) :
    groupOf (Site.gslot idx gc g p) = some (idx, gc, g) := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

end Coordinates

/-! ### What a returned signature discloses -/

/-- **What one returned signature discloses** of the slot labels (`big/SPEC.md` 9.1). The fields say
which slot values the signature carries; the values themselves are labels of the planted table. -/
structure Disc where
  /-- The one-time key that signs in each layer (`q_i = idx div 2^(o_i)` in an honest signature). -/
  key : Fin LAYERS → BitVec 40
  /-- The digits of the layer codeword of each layer: the signature carries position
  `radix - 1 - digits i c` of chain `c` of the key of layer `i`. -/
  digits : (i : Fin LAYERS) → Fin (layer i).chains → Fin (layer i).radix
  /-- The few-time instance. -/
  idx : BitVec 40
  /-- The global index of the child opened in each tree of the forest. -/
  opened : Fin FOREST_TREES → BitVec 12
  /-- What the codeword of each tree says about each group of the opened child: revealed, with its
  chain distances `a` (the signature carries position `w - 1 - a c` of each chain `c` of the
  group), or hidden, with its group-chain distance `b` (the signature carries position `w2 - 1 - b`
  of the group chain). -/
  word : Fin FOREST_TREES → Fin child.k → Cover.GroupWord child

/-- The sites whose labels a signature carries for one group of an opened child. -/
def groupSlots (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) :
    Cover.GroupWord child → Finset Site
  | .inl a => Finset.univ.image fun c : Fin child.s => Site.fslot idx gc g c (a.1 c).rev
  | .inr b => {Site.gslot idx gc g b.rev}

/-- The sites whose labels a returned signature carries, as a set of `Site`: one position of every
chain of the signing key of every layer, and for every tree the positions the codeword names in the
opened child. -/
def carried (d : Disc) : Finset Site :=
  (Finset.univ.biUnion fun i : Fin LAYERS =>
      Finset.univ.image fun c : Fin (layer i).chains =>
        Site.oslot i (d.key i) c (d.digits i c).rev) ∪
    Finset.univ.biUnion fun t : Fin FOREST_TREES =>
      Finset.univ.biUnion fun g : Fin child.k => groupSlots d.idx (d.opened t) g (d.word t g)

/-- **The sites whose labels a returned signature carries** (`carried`, as a set of sites of the
system `sites`: the disclosure family of the blind game). -/
def slots (d : Disc) : Finset sites.Site := carried d

theorem mem_groupSlots {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k}
    {y : Cover.GroupWord child} {u : Site} :
    u ∈ groupSlots idx gc g y ↔
      (∃ a c, y = .inl a ∧ Site.fslot idx gc g c (a.1 c).rev = u) ∨
        ∃ b, y = .inr b ∧ Site.gslot idx gc g b.rev = u := by
  cases y with
  | inl a =>
    simp only [groupSlots, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩
      exact Or.inl ⟨a, c, rfl, hc⟩
    · rintro (⟨a', c, ha, hc⟩ | ⟨b, hb, _⟩)
      · cases ha
        exact ⟨c, hc⟩
      · cases hb
  | inr b =>
    simp only [groupSlots, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact Or.inr ⟨b, rfl, rfl⟩
    · rintro (⟨a, c, ha, _⟩ | ⟨b', hb, hu⟩)
      · cases ha
      · cases hb
        exact hu.symm

theorem mem_carried {d : Disc} {u : Site} :
    u ∈ carried d ↔
      (∃ i c, Site.oslot i (d.key i) c (d.digits i c).rev = u) ∨
        ∃ t g, u ∈ groupSlots d.idx (d.opened t) g (d.word t g) := by
  simp only [carried, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]

/-- A site is carried by a signature exactly when it is the transmitted position of a chain of the
signing key of a layer, or one of the positions the codeword of a tree names in the opened
child. -/
theorem mem_slots {d : Disc} {u : Site} :
    u ∈ slots d ↔
      (∃ i c, Site.oslot i (d.key i) c (d.digits i c).rev = u) ∨
        ∃ t g, u ∈ groupSlots d.idx (d.opened t) g (d.word t g) :=
  mem_carried

/-- Every site a disclosure shows holds a slot label (129 kept bits). -/
theorem width_of_mem_slots {d : Disc} {u : Site} (h : u ∈ slots d) : u.width = .w129 := by
  rcases mem_slots.mp h with ⟨i, c, rfl⟩ | ⟨t, g, hg⟩
  · exact Site.width_oslot ..
  · rcases mem_groupSlots.mp hg with ⟨a, c, _, rfl⟩ | ⟨b, _, rfl⟩
    · exact Site.width_fslot ..
    · exact Site.width_gslot ..

/-- A one-time chain value is carried by a signature exactly when the signature names its key in
its layer and its position is the one the digit of its chain selects. -/
theorem oslot_mem_slots {d : Disc} {i : Fin LAYERS} {q : BitVec 40} {c : Fin (layer i).chains}
    {p : Fin (layer i).radix} :
    Site.oslot i q c p ∈ slots d ↔ d.key i = q ∧ (d.digits i c).rev = p := by
  constructor
  · intro h
    rcases mem_slots.mp h with ⟨i', c', he⟩ | ⟨t, g, hg⟩
    · have hk := congrArg keyOf he
      rw [keyOf_oslot, keyOf_oslot] at hk
      obtain ⟨rfl, hq⟩ : i' = i ∧ d.key i' = q := by simpa using hk
      have hc := congrArg Site.index he
      rw [Site.index_oslot, Site.index_oslot] at hc
      obtain rfl : c' = c := Fin.ext hc
      have hr := congrArg Site.rank he
      rw [Site.rank_oslot, Site.rank_oslot] at hr
      exact ⟨hq, Fin.ext hr⟩
    · rcases mem_groupSlots.mp hg with ⟨a, c', _, he⟩ | ⟨b, _, he⟩
      · have hk := congrArg keyOf he
        rw [keyOf_fslot, keyOf_oslot] at hk
        cases hk
      · have hk := congrArg keyOf he
        rw [keyOf_gslot, keyOf_oslot] at hk
        cases hk
  · rintro ⟨rfl, rfl⟩
    exact mem_slots.mpr (Or.inl ⟨i, c, rfl⟩)

/-- A child chain value is carried by a signature exactly when the signature opened its child with
its group revealed and its position is the one the chain distance selects. -/
theorem fslot_mem_slots {d : Disc} {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k}
    {c : Fin child.s} {p : Fin child.w} :
    Site.fslot idx gc g c p ∈ slots d ↔
      ∃ t a, d.idx = idx ∧ d.opened t = gc ∧ d.word t g = .inl a ∧ (a.1 c).rev = p := by
  constructor
  · intro h
    rcases mem_slots.mp h with ⟨i', c', he⟩ | ⟨t, g', hg⟩
    · have hk := congrArg keyOf he
      rw [keyOf_oslot, keyOf_fslot] at hk
      cases hk
    · rcases mem_groupSlots.mp hg with ⟨a, c', hy, he⟩ | ⟨b, _, he⟩
      · have hk := congrArg chainOf he
        rw [chainOf_fslot, chainOf_fslot] at hk
        obtain ⟨hidx, hgc, rfl⟩ : d.idx = idx ∧ d.opened t = gc ∧ g' = g := by simpa using hk
        have hc := congrArg Site.index he
        rw [Site.index_fslot, Site.index_fslot] at hc
        obtain rfl : c' = c := Fin.ext hc
        have hr := congrArg Site.rank he
        rw [Site.rank_fslot, Site.rank_fslot] at hr
        exact ⟨t, a, hidx, hgc, hy, Fin.ext hr⟩
      · have hk := congrArg chainOf he
        rw [chainOf_gslot, chainOf_fslot] at hk
        cases hk
  · rintro ⟨t, a, rfl, rfl, hy, rfl⟩
    exact mem_slots.mpr (Or.inr ⟨t, g, mem_groupSlots.mpr (Or.inl ⟨a, c, hy, rfl⟩)⟩)

/-- A group-chain value is carried by a signature exactly when the signature opened its child with
its group hidden and its position is the one the group-chain distance selects. -/
theorem gslot_mem_slots {d : Disc} {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k}
    {p : Fin child.w2} :
    Site.gslot idx gc g p ∈ slots d ↔
      ∃ t b, d.idx = idx ∧ d.opened t = gc ∧ d.word t g = .inr b ∧ b.rev = p := by
  constructor
  · intro h
    rcases mem_slots.mp h with ⟨i', c', he⟩ | ⟨t, g', hg⟩
    · have hk := congrArg keyOf he
      rw [keyOf_oslot, keyOf_gslot] at hk
      cases hk
    · rcases mem_groupSlots.mp hg with ⟨a, c', _, he⟩ | ⟨b, hy, he⟩
      · have hk := congrArg groupOf he
        rw [groupOf_fslot, groupOf_gslot] at hk
        cases hk
      · have hk := congrArg groupOf he
        rw [groupOf_gslot, groupOf_gslot] at hk
        obtain ⟨hidx, hgc, rfl⟩ : d.idx = idx ∧ d.opened t = gc ∧ g' = g := by simpa using hk
        have hr := congrArg Site.rank he
        rw [Site.rank_gslot, Site.rank_gslot] at hr
        exact ⟨t, b, hidx, hgc, hy, Fin.ext (Nat.add_left_cancel hr)⟩
  · rintro ⟨t, b, rfl, rfl, hy, rfl⟩
    exact mem_slots.mpr (Or.inr ⟨t, g, mem_groupSlots.mpr (Or.inr ⟨b, hy, rfl⟩)⟩)

/-! ### The closure of a list of disclosures, in closed form -/

variable {ds : List Disc}

/-- **One-time chain values.** The value at position `p` of chain `c` of key `(i, q)` is in the
closure of the returned signatures exactly when one of them was signed with that key and carries a
position at or below `p` of the chain (`radix - 1 - x c ≤ p`). -/
theorem pub_oslot {i : Fin LAYERS} {q : BitVec 40} {c : Fin (layer i).chains}
    {p : Fin (layer i).radix} :
    Pub sites (disclosed slots ds) (Site.oslot i q c p) ↔
      ∃ d ∈ ds, d.key i = q ∧ (d.digits i c).rev ≤ p := by
  rw [(isChain_oslot i q c).pub_iff]
  constructor
  · rintro (⟨p', hle, hmem⟩ | ⟨h0, h⟩)
    · obtain ⟨d, hd, hmem⟩ := mem_disclosed.mp hmem
      obtain ⟨hq, rfl⟩ := oslot_mem_slots.mp hmem
      exact ⟨d, hd, hq, hle⟩
    · obtain ⟨d, hd, hmem⟩ := mem_disclosed.mp (h.mem_of_source rfl)
      obtain ⟨hq, hp⟩ := oslot_mem_slots.mp hmem
      exact ⟨d, hd, hq, hp ▸ Fin.le_def.mpr (Nat.zero_le _)⟩
  · rintro ⟨d, hd, hq, hle⟩
    exact Or.inl ⟨_, hle, mem_disclosed.mpr ⟨d, hd, oslot_mem_slots.mpr ⟨hq, rfl⟩⟩⟩

/-- **Child chain values.** The value at position `p` of chain `c` of group `g` of child
`(idx, gc)` is in the closure of the returned signatures exactly when one of them opened the child
with the group revealed and carries a position at or below `p` of the chain (`w - 1 - a c ≤ p`). -/
theorem pub_fslot {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k} {c : Fin child.s}
    {p : Fin child.w} :
    Pub sites (disclosed slots ds) (Site.fslot idx gc g c p) ↔
      ∃ d ∈ ds, ∃ t a, d.idx = idx ∧ d.opened t = gc ∧ d.word t g = .inl a ∧
        (a.1 c).rev ≤ p := by
  rw [(isChain_fslot idx gc g c).pub_iff]
  constructor
  · rintro (⟨p', hle, hmem⟩ | ⟨h0, h⟩)
    · obtain ⟨d, hd, hmem⟩ := mem_disclosed.mp hmem
      obtain ⟨t, a, hidx, hgc, hy, rfl⟩ := fslot_mem_slots.mp hmem
      exact ⟨d, hd, t, a, hidx, hgc, hy, hle⟩
    · obtain ⟨d, hd, hmem⟩ := mem_disclosed.mp (h.mem_of_source rfl)
      obtain ⟨t, a, hidx, hgc, hy, hp⟩ := fslot_mem_slots.mp hmem
      exact ⟨d, hd, t, a, hidx, hgc, hy, hp ▸ Fin.le_def.mpr (Nat.zero_le _)⟩
  · rintro ⟨d, hd, t, a, hidx, hgc, hy, hle⟩
    exact Or.inl ⟨_, hle,
      mem_disclosed.mpr ⟨d, hd, fslot_mem_slots.mpr ⟨t, a, hidx, hgc, hy, rfl⟩⟩⟩

/-- The end of a chain of a group holds a slot label. -/
theorem width_fend (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s) :
    sites.width (Site.fend idx gc g c) = .w129 :=
  (sites_width _).trans (Site.width_fslot ..)

/-- Some returned signature was signed with one-time key `(i, q)`. -/
def Signed (ds : List Disc) (i : Fin LAYERS) (q : BitVec 40) : Prop := ∃ d ∈ ds, d.key i = q

/-- Some returned signature opened child `(idx, gc)` with group `g` revealed. -/
def Revealed (ds : List Disc) (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) : Prop :=
  ∃ d ∈ ds, ∃ t a, d.idx = idx ∧ d.opened t = gc ∧ d.word t g = .inl a

/-- Some returned signature opened child `(idx, gc)`. -/
def Opened (ds : List Disc) (idx : BitVec 40) (gc : BitVec 12) : Prop :=
  ∃ d ∈ ds, ∃ t, d.idx = idx ∧ d.opened t = gc

/-- **Inputs of the one-time public-key compression.** The end of chain `c` of key `(i, q)` is in
the closure exactly when the key has signed: for every chain or for none. -/
theorem pub_oend {i : Fin LAYERS} {q : BitVec 40} {c : Fin (layer i).chains} :
    Pub sites (disclosed slots ds) (Site.oend i q c) ↔ Signed ds i q := by
  unfold Site.oend Signed
  rw [pub_oslot]
  refine exists_congr fun d => and_congr_right fun _ => and_iff_left ?_
  rw [Fin.le_def, Fin.val_rev]
  show _ ≤ (layer i).radix - 1
  omega

/-- **Inputs of the group compression.** The end of chain `c` of group `g` of child `(idx, gc)` is
in the closure exactly when the group was revealed by a returned signature: for every chain or for
none. -/
theorem pub_fend {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k} {c : Fin child.s} :
    Pub sites (disclosed slots ds) (Site.fend idx gc g c) ↔ Revealed ds idx gc g := by
  unfold Site.fend Revealed
  rw [pub_fslot]
  refine exists_congr fun d => and_congr_right fun _ => exists_congr fun t => exists_congr fun a =>
    and_congr_right fun _ => and_congr_right fun _ => and_iff_left ?_
  rw [Fin.le_def, Fin.val_rev]
  show _ ≤ child.w - 1
  omega

/-- **Group-chain values.** The value at position `p` of the group chain of group `g` of child
`(idx, gc)` is in the closure of the returned signatures exactly when one of them revealed the group
(then every position: the group-chain start is the compression of the chain ends), or one of them
opened the child with the group hidden and carries a position at or below `p` of the group chain
(`w2 - 1 - b ≤ p`). -/
theorem pub_gslot {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k} {p : Fin child.w2} :
    Pub sites (disclosed slots ds) (Site.gslot idx gc g p) ↔
      Revealed ds idx gc g ∨
        ∃ d ∈ ds, ∃ t b, d.idx = idx ∧ d.opened t = gc ∧ d.word t g = .inr b ∧ b.rev ≤ p := by
  rw [(isChain_gslot idx gc g).pub_iff]
  constructor
  · rintro (⟨p', hle, hmem⟩ | ⟨h0, h⟩)
    · obtain ⟨d, hd, hmem⟩ := mem_disclosed.mp hmem
      obtain ⟨t, b, hidx, hgc, hy, rfl⟩ := gslot_mem_slots.mp hmem
      exact Or.inr ⟨d, hd, t, b, hidx, hgc, hy, hle⟩
    · rcases BlindSystem.pub_iff.mp h with hb | ⟨_, hr⟩
      · obtain ⟨d, hd, hmem⟩ := mem_disclosed.mp hb
        obtain ⟨t, b, hidx, hgc, hy, hp⟩ := gslot_mem_slots.mp hmem
        exact Or.inr ⟨d, hd, t, b, hidx, hgc, hy, hp ▸ Fin.le_def.mpr (Nat.zero_le _)⟩
      · have hs : 0 < child.s := by decide
        have hmem : Site.fend idx gc g ⟨0, hs⟩ ∈ sites.parents (Site.gslot idx gc g ⟨0, h0⟩) :=
          List.mem_ofFn.mpr ⟨⟨0, hs⟩, rfl⟩
        exact Or.inl (pub_fend.mp ((hr _ hmem).pub (width_fend idx gc g ⟨0, hs⟩)))
  · rintro (hrev | ⟨d, hd, t, b, hidx, hgc, hy, hle⟩)
    · refine Or.inr ⟨child_radix_pos.2, Pub.step (fun hk => nomatch hk) fun u hu _ => ?_⟩
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
      exact pub_fend.mpr hrev
    · exact Or.inl ⟨_, hle,
        mem_disclosed.mpr ⟨d, hd, gslot_mem_slots.mpr ⟨t, b, hidx, hgc, hy, rfl⟩⟩⟩

/-- **Inputs of the child public-key compression.** The end of the group chain of group `g` of
child `(idx, gc)` is in the closure exactly when the child was opened by a returned signature (a
revealed group shows its chain ends, hence its whole group chain; a hidden group shows a position of
its group chain): for every group or for none. -/
theorem pub_gend {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k} :
    Pub sites (disclosed slots ds) (Site.gend idx gc g) ↔ Opened ds idx gc := by
  unfold Site.gend
  rw [pub_gslot]
  constructor
  · rintro (⟨d, hd, t, a, hidx, hgc, _⟩ | ⟨d, hd, t, b, hidx, hgc, _⟩)
    · exact ⟨d, hd, t, hidx, hgc⟩
    · exact ⟨d, hd, t, hidx, hgc⟩
  · rintro ⟨d, hd, t, hidx, hgc⟩
    cases hy : d.word t g with
    | inl a => exact Or.inl ⟨d, hd, t, a, hidx, hgc, hy⟩
    | inr b =>
      refine Or.inr ⟨d, hd, t, b, hidx, hgc, hy, ?_⟩
      rw [Fin.le_def, Fin.val_rev]
      show _ ≤ child.w2 - 1
      omega

/-! ### The same closed forms, in the vocabulary of the extraction stream

`Sec/Extract/OneTime` and `Sec/Extract/Closure` (stream EXT) state the closure of a set `A` of signed
digit vectors, resp. of signed codewords of one child, in closed form (`Exposed`, `ExposedChain`,
`ExposedGroup`, with `closure_iff_exposed`). The right-hand sides below are those predicates,
unfolded, for the sets `osignedOf` and `fsignedOf` of a list of disclosures (this file does not
import the extraction stream). What is left for the identification with `Scheme.osigned` /
`Scheme.fsigned` of the returned signatures is the equality of the signed sets, a statement about
the program that builds the disclosures. -/

/-- The digit vectors that the returned signatures signed with one-time key `(i, q)`. -/
def osignedOf (ds : List Disc) (i : Fin LAYERS) (q : BitVec 40) :
    Set (Fin (layer i).chains → ℕ) :=
  {x | ∃ d ∈ ds, d.key i = q ∧ x = fun c => (d.digits i c).val}

/-- The codewords that the returned signatures signed with child `(idx, gc)`. -/
def fsignedOf (ds : List Disc) (idx : BitVec 40) (gc : BitVec 12) : Set (Cover.Codeword child) :=
  {u | ∃ d ∈ ds, ∃ t, d.idx = idx ∧ d.opened t = gc ∧ d.word t = u.1}

/-- **One-time chain values, exposed form** (`OtsClosure.Exposed` of the extraction stream, for the
set `osignedOf ds i q`): position `p` of chain `c` of key `(i, q)` is in the closure exactly when
some signed digit vector `x` has `radix - 1 ≤ p + x c`. -/
theorem pub_oslot_exposed {i : Fin LAYERS} {q : BitVec 40} {c : Fin (layer i).chains}
    {p : Fin (layer i).radix} :
    Pub sites (disclosed slots ds) (Site.oslot i q c p) ↔
      ∃ x ∈ osignedOf ds i q, (layer i).radix - 1 ≤ p.val + x c := by
  rw [pub_oslot]
  constructor
  · rintro ⟨d, hd, hq, hle⟩
    refine ⟨_, ⟨d, hd, hq, rfl⟩, ?_⟩
    rw [Fin.le_def, Fin.val_rev] at hle
    show (layer i).radix - 1 ≤ p.val + (d.digits i c).val
    omega
  · rintro ⟨x, ⟨d, hd, hq, rfl⟩, hle⟩
    refine ⟨d, hd, hq, ?_⟩
    rw [Fin.le_def, Fin.val_rev]
    have hlt := (d.digits i c).isLt
    have hle' : (layer i).radix - 1 ≤ p.val + (d.digits i c).val := hle
    omega

/-- **Child chain values, exposed form** (`ChildClosure.ExposedChain` of the extraction stream, for
the set `fsignedOf ds idx gc`), when every disclosure carries codewords. -/
theorem pub_fslot_exposed (hcw : ∀ d ∈ ds, ∀ t, Cover.IsCodeword child (d.word t))
    {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k} {c : Fin child.s} {p : Fin child.w} :
    Pub sites (disclosed slots ds) (Site.fslot idx gc g c p) ↔
      ∃ u ∈ fsignedOf ds idx gc, ∃ a, u.1 g = .inl a ∧ child.w - 1 ≤ p.val + (a.1 c : ℕ) := by
  rw [pub_fslot]
  constructor
  · rintro ⟨d, hd, t, a, hidx, hgc, hy, hle⟩
    refine ⟨⟨d.word t, hcw d hd t⟩, ⟨d, hd, t, hidx, hgc, rfl⟩, a, hy, ?_⟩
    rw [Fin.le_def, Fin.val_rev] at hle
    omega
  · rintro ⟨u, ⟨d, hd, t, hidx, hgc, hu⟩, a, hy, hle⟩
    refine ⟨d, hd, t, a, hidx, hgc, by rw [hu]; exact hy, ?_⟩
    rw [Fin.le_def, Fin.val_rev]
    have hlt := (a.1 c).isLt
    omega

/-- **Group-chain values, exposed form** (`ChildClosure.ExposedGroup` of the extraction stream, for
the set `fsignedOf ds idx gc`), when every disclosure carries codewords. -/
theorem pub_gslot_exposed (hcw : ∀ d ∈ ds, ∀ t, Cover.IsCodeword child (d.word t))
    {idx : BitVec 40} {gc : BitVec 12} {g : Fin child.k} {p : Fin child.w2} :
    Pub sites (disclosed slots ds) (Site.gslot idx gc g p) ↔
      (∃ u ∈ fsignedOf ds idx gc, (u.1 g).isLeft) ∨
        ∃ u ∈ fsignedOf ds idx gc, ∃ b : Fin child.w2, u.1 g = .inr b ∧
          child.w2 - 1 ≤ p.val + (b : ℕ) := by
  rw [pub_gslot]
  constructor
  · rintro (⟨d, hd, t, a, hidx, hgc, hy⟩ | ⟨d, hd, t, b, hidx, hgc, hy, hle⟩)
    · exact Or.inl ⟨⟨d.word t, hcw d hd t⟩, ⟨d, hd, t, hidx, hgc, rfl⟩, by
        show (d.word t g).isLeft = true
        rw [hy]
        rfl⟩
    · refine Or.inr ⟨⟨d.word t, hcw d hd t⟩, ⟨d, hd, t, hidx, hgc, rfl⟩, b, hy, ?_⟩
      rw [Fin.le_def, Fin.val_rev] at hle
      omega
  · rintro (⟨u, ⟨d, hd, t, hidx, hgc, hu⟩, hl⟩ | ⟨u, ⟨d, hd, t, hidx, hgc, hu⟩, b, hy, hle⟩)
    · cases hy : d.word t g with
      | inl a => exact Or.inl ⟨d, hd, t, a, hidx, hgc, hy⟩
      | inr b =>
        rw [← hu, hy] at hl
        cases hl
    · refine Or.inr ⟨d, hd, t, b, hidx, hgc, by rw [hu]; exact hy, ?_⟩
      rw [Fin.le_def, Fin.val_rev]
      have hlt := b.isLt
      omega

/-! ### All-or-nothing -/

/-- **All-or-nothing for returned signatures.** After any list of returned signatures, a tuple site
of the scheme (OPK, FGRP, FPK) whose parents are not all in the closure of what the signatures show
has at least two parents outside it: its parents are all in the closure or all outside
(`pub_oend`, `pub_fend`, `pub_gend`), and there are at least two (`tuple_two_parents`: `l ≥ 2`
chains, `s ≥ 2` chains of a group, `k ≥ 2` groups). -/
theorem slots_aon : AON sites slots := by
  apply BlindSitesSound.aon_of_all_or_none tuple_two_parents
  intro ds v hk
  cases v with
  | opk i q =>
    by_cases h : Signed ds i q
    · refine Or.inl fun u hu => ?_
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
      exact pub_oend.mpr h
    · refine Or.inr fun u hu hp => ?_
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
      exact h (pub_oend.mp hp)
  | fgrp idx gc g =>
    by_cases h : Revealed ds idx gc g
    · refine Or.inl fun u hu => ?_
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
      exact pub_fend.mpr h
    · refine Or.inr fun u hu hp => ?_
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
      exact h (pub_fend.mp hp)
  | fpk idx gc =>
    by_cases h : Opened ds idx gc
    · refine Or.inl fun u hu => ?_
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hu
      exact pub_gend.mpr h
    · refine Or.inr fun u hu hp => ?_
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hu
      exact h (pub_gend.mp hp)
  | oseed i q c => cases hk
  | ostep i q c p => cases hk
  | onode i e g => cases hk
  | fseed idx gc g c => cases hk
  | fstep idx gc g c p => cases hk
  | fgstep idx gc g p => cases hk
  | fnode idx e y => cases hk
  | froot idx => cases hk

/-! ### The blind game with signature disclosures -/

/-- **Identical until the flag, fixed table and residual function** (`BlindSitesSound.real_le_blind`
and `blind_unflagged_le_real` for the scheme's sites and signature disclosures). -/
theorem disclosure_real_le_blind (g : Table sites.Site) (base0 : Hash) {α : Type}
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α) (E : α → Prop) :
    Pr[E | simulateQ (BlindSitesSound.realImpl sites slots g base0) a] ≤
        Pr[fun z => E z.1.1 ∨ z.2.2 = true |
          (simulateQ (fixed g base0) (BlindSites.run sites slots a)).run (fun _ => none, false)] ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false |
          (simulateQ (fixed g base0) (BlindSites.run sites slots a)).run (fun _ => none, false)] ≤
        Pr[E | simulateQ (BlindSitesSound.realImpl sites slots g base0) a] :=
  ⟨BlindSitesSound.real_le_blind sites_laws slots_aon g base0 a E,
    BlindSitesSound.blind_unflagged_le_real sites_laws slots_aon g base0 a E⟩

/-- **The scheme's sites with signature disclosures against the lazy random oracle**
(`BlindSitesLazy.sites_lazy` for the scheme). For every adversary (coins, hash calls, disclosures of
whole signatures, node-label reads) and every event `E` of its result: the probability of `E` in
the real game (a uniform table planted at the honest inputs of the sites, the contract's lazy random
oracle everywhere else) is at most its probability in the unflagged blind game plus the expected
sum, over the adversary's hash calls in the blind game, of the site rate of the class of the call
(`Sites.siteRate`; 0 for a call with no class and for the classes that are not site classes), and at
least its probability in the unflagged blind game. -/
theorem disclosure_lazy {α : Type} (a : OracleComp (BlindSites.AdvSpec sites Disc) α)
    (E : α → Prop) :
    Pr[E | BlindSitesLazy.realLaw sites slots a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] +
          expectedValue (BlindSites.law sites slots a)
            (fun z => (z.1.2.probes.map fun q => (classOf q).elim 0 siteRate).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | BlindSites.law sites slots a] ≤
        Pr[E | BlindSitesLazy.realLaw sites slots a] :=
  BlindSitesLazy.sites_lazy sites_laws slots_aon (fun q => (classOf q).elim 0 siteRate)
    (fun _ _ h => addr_fee_le h) a E

/-- **The real game is the blind game or its flag**, for the scheme's sites with signature
disclosures (`BlindSitesLazy.real_le_blind_law`): the form in which the hop is used on the way to
`BlindFacts.winning`. -/
theorem disclosure_real_le_blind_law {α : Type}
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α) (E : α → Prop) :
    Pr[E | BlindSitesLazy.realLaw sites slots a] ≤
      Pr[fun z => E z.1.1 ∨ z.2.2 = true | BlindSites.law sites slots a] :=
  BlindSitesLazy.real_le_blind_law sites_laws slots_aon a E

end ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.IsChain.pub_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.oslot_mem_slots
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_oslot
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_fslot
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_gslot
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_oslot_exposed
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_fslot_exposed
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_gslot_exposed
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_oend
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_fend
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.pub_gend
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.slots_aon
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.disclosure_real_le_blind
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.disclosure_lazy
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure.disclosure_real_le_blind_law
