/-
GAME stream, hops H6 / H7 of `big/HOPS.md` (section 1: sites, labels, parents, closure), abstract over
the scheme.

An abstract system of planted sites. A site is an honest oracle call at one address; its label is
the full 256-bit answer, of which the scheme keeps 129 bits (a slot label) or 128 bits (a node
label). A site reads the labels of its parents:
* a `source` reads nothing (a chain start);
* a `step` site reads one slot label;
* a `tuple` site reads several slot labels;
* a `node` site (node-input site) reads node labels.

`SiteSystem` is the data (kinds, parents, widths, the honest input `wire`, the parser `addr` of the
address of a query, the value `field` a query carries for a slot parent). `SiteSystem.Laws` are the
laws of that data. The charged bound (`BlindSites.sites_charged`) uses none of them; the closure
discipline (`BlindSites.hidden_unread`) uses `node_parents`; the comparison with the real planted
oracle (`Sec/BlindSitesSound`) uses `parents_nodup`, `tuple_parents`, `node_parents`, `wire_local`,
`addr_not_source` and `field_wire`. `step_parent` is used only to show that the handler's step case
is a guess on the one parent (`BlindSites.siteStep_step`), `addr_wire` only to show that the real
oracle answers an honest input with the planted answer (`BlindSitesSound.overlay_wire`), and
`source_parents` by no proof of these three files.

`Pub S base` is the forward closure of a set `base` of disclosed slots: `base`, and every site that
is not a source and whose slot parents are all in the closure. `Readable S base` is what the blind
handler may read: every node label, and the slot labels of the closure. `hiddenParents S base v`
are the parents of `v` that are not readable.

What this file does NOT contain: the scheme instance (OSTEP / FSTEP / FGSTEP as step sites, FGRP /
OPK / FPK as tuple sites, ONODE / FNODE / FROOT as node-input sites, OSEED / FSEED as sources) and
the proof of `Laws` for it; the blind handler and its bounds (`Sec/BlindSites`,
`Sec/BlindSitesSound`); the layer-digest and message-digest classes (they are not sites); the
lazy-oracle bridge.
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindRates

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSystem

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Sec.BlindRates

/-! ### Sites -/

/-- What a site reads. -/
inductive Kind where
  /-- Nothing: a chain start. -/
  | source
  /-- One slot label. -/
  | step
  /-- Several slot labels. -/
  | tuple
  /-- Node labels. -/
  | node
  deriving DecidableEq

/-- A system of planted sites. -/
structure SiteSystem where
  /-- The sites. -/
  Site : Type
  [fintype : Fintype Site]
  [decEq : DecidableEq Site]
  /-- What a site reads. -/
  kind : Site → Kind
  /-- The sites whose labels form the honest input of a site, in order. -/
  parents : Site → List Site
  /-- Bits kept of a site's own answer: `.w129` for a slot label, `.w128` for a node label. -/
  width : Site → Width
  /-- The oracle input of a site for a table of labels (it reads the parents' labels only). -/
  wire : Site → Table Site → Query
  /-- The site a query addresses, if its class and address fields are well formed. -/
  addr : Query → Option Site
  /-- The 129-bit value a query carries for a slot parent. -/
  field : Query → Site → BitVec 129

attribute [instance] SiteSystem.fintype SiteSystem.decEq

/-- The laws of a system of sites: what its kinds say about parents and widths, and how `wire`,
`addr` and `field` fit together. (Which proof uses which law: the header of this file.) -/
structure SiteSystem.Laws (S : SiteSystem) : Prop where
  /-- No site reads the same parent twice. -/
  parents_nodup : ∀ v, (S.parents v).Nodup
  /-- A source reads nothing. -/
  source_parents : ∀ v, S.kind v = .source → S.parents v = []
  /-- A step site reads exactly one label, a slot label. -/
  step_parent : ∀ v, S.kind v = .step → ∃ u, S.parents v = [u] ∧ S.width u = .w129
  /-- A tuple site reads slot labels. -/
  tuple_parents : ∀ v, S.kind v = .tuple → ∀ u ∈ S.parents v, S.width u = .w129
  /-- A node-input site reads node labels. -/
  node_parents : ∀ v, S.kind v = .node → ∀ u ∈ S.parents v, S.width u = .w128
  /-- The input of a site depends only on the kept bits of its parents' labels. -/
  wire_local : ∀ v (g g' : Table S.Site),
    (∀ u ∈ S.parents v, low (S.width u) (g u) = low (S.width u) (g' u)) → S.wire v g = S.wire v g'
  /-- The input of a site that is not a source addresses that site. -/
  addr_wire : ∀ v (g : Table S.Site), S.kind v ≠ .source → S.addr (S.wire v g) = some v
  /-- No query addresses a source. -/
  addr_not_source : ∀ q v, S.addr q = some v → S.kind v ≠ .source
  /-- In the input of a site, the value carried for a slot parent is the kept part of that
  parent's label. -/
  field_wire : ∀ v (g : Table S.Site) u, u ∈ S.parents v → S.width u = .w129 →
    S.field (S.wire v g) u = low .w129 (g u)

/-! ### The forward closure of the disclosed slots -/

/-- The forward closure of a set `base` of disclosed slots: `base` itself, and every site that is
not a source and whose slot parents (width `.w129`) are all in the closure. Node parents (width
`.w128`) do not count: a node label is never hidden. -/
inductive Pub (S : SiteSystem) (base : Finset S.Site) : S.Site → Prop
  /-- A disclosed site. -/
  | base {v : S.Site} : v ∈ base → Pub S base v
  /-- A site that is not a source and whose slot parents are all in the closure. -/
  | step {v : S.Site} : S.kind v ≠ .source →
      (∀ u ∈ S.parents v, S.width u = .w129 → Pub S base u) → Pub S base v

/-- A label the blind handler may read: a node label, or a label in the closure. -/
def Readable (S : SiteSystem) (base : Finset S.Site) (u : S.Site) : Prop :=
  S.width u = .w128 ∨ Pub S base u

variable {S : SiteSystem} {base base' : Finset S.Site} {u v : S.Site}

/-- The closure grows with the disclosed set. -/
theorem Pub.mono (hsub : base ⊆ base') (h : Pub S base v) : Pub S base' v := by
  induction h with
  | base hb => exact Pub.base (hsub hb)
  | step hk _ ih => exact Pub.step hk ih

theorem Readable.mono (hsub : base ⊆ base') (h : Readable S base u) : Readable S base' u :=
  h.imp_right (Pub.mono hsub)

theorem Readable.of_pub (h : Pub S base u) : Readable S base u := Or.inr h

/-- A readable slot label is in the closure. -/
theorem Readable.pub (h : Readable S base u) (hw : S.width u = .w129) : Pub S base u := by
  rcases h with h | h
  · rw [hw] at h
    cases h
  · exact h

/-- For a slot label, readable means in the closure. -/
theorem readable_iff_pub (hw : S.width u = .w129) : Readable S base u ↔ Pub S base u :=
  ⟨fun h => h.pub hw, Readable.of_pub⟩

/-- The closure rule with readable parents: a site that is not a source and whose parents are all
readable is in the closure. -/
theorem Pub.of_readable (hk : S.kind v ≠ .source) (h : ∀ u ∈ S.parents v, Readable S base u) :
    Pub S base v :=
  Pub.step hk fun u hu hw => (h u hu).pub hw

/-- The closure, unfolded once: a disclosed site, or a site that is not a source and whose parents
are all readable. -/
theorem pub_iff :
    Pub S base v ↔ v ∈ base ∨ (S.kind v ≠ .source ∧ ∀ u ∈ S.parents v, Readable S base u) := by
  constructor
  · intro h
    cases h with
    | base hb => exact Or.inl hb
    | step hk hp =>
      refine Or.inr ⟨hk, fun u hu => ?_⟩
      cases hw : S.width u with
      | w128 => exact Or.inl hw
      | w129 => exact Or.inr (hp u hu hw)
  · rintro (hb | ⟨hk, hp⟩)
    · exact Pub.base hb
    · exact Pub.of_readable hk hp

/-- A source is in the closure only if it is disclosed. -/
theorem Pub.mem_of_source (h : Pub S base v) (hk : S.kind v = .source) : v ∈ base := by
  cases h with
  | base hb => exact hb
  | step hk' _ => exact absurd hk hk'

/-- Under the laws a node-input site is in the closure of every set: its parents are node
labels. -/
theorem SiteSystem.Laws.pub_node (hS : S.Laws) (base : Finset S.Site) (hk : S.kind v = .node) :
    Pub S base v :=
  Pub.of_readable (by rw [hk]; exact fun h => nomatch h)
    fun u hu => Or.inl (hS.node_parents v hk u hu)

/-! ### The parents the handler may not read -/

open Classical in
/-- The parents of a site that are not readable, in order. -/
noncomputable def hiddenParents (S : SiteSystem) (base : Finset S.Site) (v : S.Site) :
    List S.Site :=
  (S.parents v).filter fun u => ¬ Readable S base u

theorem mem_hiddenParents :
    u ∈ hiddenParents S base v ↔ u ∈ S.parents v ∧ ¬ Readable S base u := by
  simp [hiddenParents]

/-- No parent is hidden exactly when every parent is readable. -/
theorem hiddenParents_eq_nil :
    hiddenParents S base v = [] ↔ ∀ u ∈ S.parents v, Readable S base u := by
  simp [hiddenParents, List.filter_eq_nil_iff]

/-- A hidden parent is a slot label outside the closure. -/
theorem slot_of_mem_hiddenParents (h : u ∈ hiddenParents S base v) :
    S.width u = .w129 ∧ ¬ Pub S base u := by
  have hr := (mem_hiddenParents.mp h).2
  refine ⟨?_, fun hp => hr (Or.inr hp)⟩
  cases hw : S.width u with
  | w128 => exact absurd (Or.inl hw) hr
  | w129 => rfl

theorem hiddenParents_nodup (h : (S.parents v).Nodup) : (hiddenParents S base v).Nodup :=
  h.filter _

end ShrincsGolfCandidate.BigRung.Sec.BlindSystem

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSystem.Pub.mono
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSystem.pub_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSystem.SiteSystem.Laws.pub_node
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSystem.hiddenParents_eq_nil
