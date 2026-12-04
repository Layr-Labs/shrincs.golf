/-
GAME stream, hops H5-H7 of `big/HOPS.md` (section 1, "Sites and labels"): the laws of the scheme's
sites. The data (`Site`, `sites`, `addr`, `field`, `siteRate`) is in `Sec/Sites`.

Results.
* `sites_laws : sites.Laws`: the laws of `BlindSystem.SiteSystem` for the scheme. The parser round
  trips of `Spec/Parse` give `addr_wire`; the inputs read only `T129` / `T128` of the parents'
  labels (`wire_local`, `field_wire`); chain ends, group-chain ends, children and roots are pairwise
  different (`parents_nodup`).
* `addr_iff_wire`: a query addresses a site exactly when the site is not a source and the query is
  the honest input of the site for some table of labels. So `addr` is `none` on every other query:
  malformed inputs, chains, groups, positions or heights out of range, and the classes that are not
  site classes (`addr_eq_none_of_classOf`). `addr_spec` is the finer form: the query is the input
  of the site for the slot values `field` reads from it.
* `rank_lt_of_mem_parents`, `parents_wf`: the site graph is acyclic (`Site.rank` falls along it).
* `tuple_two_parents`: a tuple site has at least two parents.
* `classOf_wire`, `classOf_of_addr`: the honest input of a site that is not a source, and every
  query that addresses a site, has the call class of the site.
* `fee_eq`, `addr_fee_le`: the fee `BlindSites.fee` of a site is the rate `siteRate` of its class,
  so a query that addresses a site is charged at most the rate of its own class.
  `charged_by_class` is `BlindSites.sites_charged` for the scheme with these rates.

What this file does NOT contain: the honest values (labels as functions of a secret key and an
oracle) and the label-reading forms of key generation and signing; what a signature discloses and
the all-or-nothing property of the disclosures (`BlindSitesSound.AON`), hence no instance of
`BlindSitesSound.real_le_blind`; the classes ODIG, RAND and MDIG (not sites) and the real inputs of
OSEED and FSEED (hop H2); the lazy-oracle bridge.
-/
import ShrincsGolfCandidate.BigRung.Sec.Sites
import ShrincsGolfCandidate.BigRung.Sec.BlindSites

namespace ShrincsGolfCandidate.BigRung.Sec.Sites

open ShrincsGolf ENNReal
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem

namespace Site

/-! ### Chain values and nodes as sites: kept bits, index, rank -/

section Basic

variable (i : Fin LAYERS) (q : BitVec 40) (idx : BitVec 40) (gc : BitVec 12)

theorem width_oslot (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    (oslot i q c p).width = .w129 := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem width_fslot (g : Fin child.k) (c : Fin child.s) (p : Fin child.w) :
    (fslot idx gc g c p).width = .w129 := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem width_gslot (g : Fin child.k) (p : Fin child.w2) : (gslot idx gc g p).width = .w129 := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem width_onodeAt (e : Fin ((layer i).height + 1)) (g : BitVec 40) :
    (onodeAt i e g).width = .w128 := by
  rcases e with ⟨_ | e, he⟩ <;> rfl

theorem width_fnodeAt (e : Fin (FOREST_HEIGHT + 1)) (y : BitVec 12) :
    (fnodeAt idx e y).width = .w128 := by
  rcases e with ⟨_ | e, he⟩ <;> rfl

theorem index_oslot (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    (oslot i q c p).index = c.val := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem index_fslot (g : Fin child.k) (c : Fin child.s) (p : Fin child.w) :
    (fslot idx gc g c p).index = c.val := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem index_gslot (g : Fin child.k) (p : Fin child.w2) : (gslot idx gc g p).index = g.val := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem index_onodeAt (e : Fin ((layer i).height + 1)) (g : BitVec 40) :
    (onodeAt i e g).index = g.toNat := by
  rcases e with ⟨_ | e, he⟩ <;> rfl

theorem index_fnodeAt (e : Fin (FOREST_HEIGHT + 1)) (y : BitVec 12) :
    (fnodeAt idx e y).index = y.toNat := by
  rcases e with ⟨_ | e, he⟩ <;> rfl

/-- The end of chain `c` is at place `c` of the tuple an OPK input packs. -/
theorem index_oend (c : Fin (layer i).chains) : (oend i q c).index = c.val := index_oslot ..

/-- The end of chain `c` of a group is at place `c` of the tuple an FGRP input packs. -/
theorem index_fend (g : Fin child.k) (c : Fin child.s) : (fend idx gc g c).index = c.val :=
  index_fslot ..

/-- The end of the group chain of group `g` is at place `g` of the tuple an FPK input packs. -/
theorem index_gend (g : Fin child.k) : (gend idx gc g).index = g.val := index_gslot ..

/-- The root of tree `t` is at place `t` of the list an FROOT input holds. -/
theorem index_rootAt (t : Fin FOREST_TREES) : (rootAt idx t).index = t.val := by
  rw [rootAt, index_fnodeAt]
  exact toNat_ofNat_of_lt (lt_trans t.isLt (by decide))

theorem rank_oslot (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    (oslot i q c p).rank = p.val := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem rank_fslot (g : Fin child.k) (c : Fin child.s) (p : Fin child.w) :
    (fslot idx gc g c p).rank = p.val := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem rank_gslot (g : Fin child.k) (p : Fin child.w2) :
    (gslot idx gc g p).rank = child.w + p.val := by
  rcases p with ⟨_ | p, hp⟩ <;> rfl

theorem rank_onodeAt (e : Fin ((layer i).height + 1)) (g : BitVec 40) :
    (onodeAt i e g).rank = (layer i).radix + e.val := by
  rcases e with ⟨_ | e, he⟩ <;> rfl

theorem rank_fnodeAt (e : Fin (FOREST_HEIGHT + 1)) (y : BitVec 12) :
    (fnodeAt idx e y).rank = child.w + child.w2 + e.val := by
  rcases e with ⟨_ | e, he⟩ <;> rfl

theorem oend_injective : Function.Injective (oend i q) := fun c c' h =>
  Fin.ext (by simpa only [index_oend] using congrArg index h)

theorem fend_injective (g : Fin child.k) : Function.Injective (fend idx gc g) := fun c c' h =>
  Fin.ext (by simpa only [index_fend] using congrArg index h)

theorem gend_injective : Function.Injective (gend idx gc) := fun g g' h =>
  Fin.ext (by simpa only [index_gend] using congrArg index h)

theorem onodeAt_injective (e : Fin ((layer i).height + 1)) : Function.Injective (onodeAt i e) :=
  fun g g' h => BitVec.eq_of_toNat_eq (by simpa only [index_onodeAt] using congrArg index h)

theorem fnodeAt_injective (e : Fin (FOREST_HEIGHT + 1)) : Function.Injective (fnodeAt idx e) :=
  fun y y' h => BitVec.eq_of_toNat_eq (by simpa only [index_fnodeAt] using congrArg index h)

theorem rootAt_injective : Function.Injective (rootAt idx) := fun t t' h =>
  Fin.ext (by simpa only [index_rootAt] using congrArg index h)

/-- The two children of a hypertree node are different sites (their indices `2 g` and `2 g + 1`
differ in bit 0, also when `2 g` wraps). -/
theorem onode_children_ne (e : Fin ((layer i).height + 1)) (g : BitVec 40) :
    onodeAt i e (2 * g) ≠ onodeAt i e (2 * g + 1) := fun h =>
  absurd (onodeAt_injective i e h) (by bv_omega)

/-- The two children of a forest node are different sites. -/
theorem fnode_children_ne (e : Fin (FOREST_HEIGHT + 1)) (y : BitVec 12) :
    fnodeAt idx e (2 * y) ≠ fnodeAt idx e (2 * y + 1) := fun h =>
  absurd (fnodeAt_injective idx e h) (by bv_omega)

end Basic

/-! ### Kinds, parents and kept bits -/

/-- No site reads the same parent twice. -/
theorem parents_nodup (v : Site) : v.parents.Nodup := by
  cases v with
  | oseed i q c => exact List.nodup_nil
  | ostep i q c p => exact List.nodup_singleton _
  | opk i q => exact List.nodup_ofFn.mpr (oend_injective i q)
  | onode i e g =>
    simp only [parents, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact onode_children_ne i _ g
  | fseed idx gc g c => exact List.nodup_nil
  | fstep idx gc g c p => exact List.nodup_singleton _
  | fgrp idx gc g => exact List.nodup_ofFn.mpr (fend_injective idx gc g)
  | fgstep idx gc g p => exact List.nodup_singleton _
  | fpk idx gc => exact List.nodup_ofFn.mpr (gend_injective idx gc)
  | fnode idx e y =>
    simp only [parents, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact fnode_children_ne idx _ y
  | froot idx => exact List.nodup_ofFn.mpr (rootAt_injective idx)

/-- A source reads nothing. -/
theorem source_parents (v : Site) (h : v.kind = .source) : v.parents = [] := by
  cases v <;> first | rfl | cases h

/-- A step site reads exactly one label, a slot label. -/
theorem step_parent (v : Site) (h : v.kind = .step) :
    ∃ u, v.parents = [u] ∧ u.width = .w129 := by
  cases v with
  | ostep i q c p => exact ⟨_, rfl, width_oslot ..⟩
  | fstep idx gc g c p => exact ⟨_, rfl, width_fslot ..⟩
  | fgstep idx gc g p => exact ⟨_, rfl, width_gslot ..⟩
  | _ => cases h

/-- A tuple site reads slot labels. -/
theorem tuple_parents (v : Site) (h : v.kind = .tuple) : ∀ u ∈ v.parents, u.width = .w129 := by
  intro u hu
  cases v with
  | opk i q => obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu; exact width_oslot ..
  | fgrp idx gc g => obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu; exact width_fslot ..
  | fpk idx gc => obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hu; exact width_gslot ..
  | _ => cases h

/-- A node-input site reads node labels. -/
theorem node_parents (v : Site) (h : v.kind = .node) : ∀ u ∈ v.parents, u.width = .w128 := by
  intro u hu
  cases v with
  | onode i e g =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact width_onodeAt ..
  | fnode idx e y =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact width_fnodeAt ..
  | froot idx => obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hu; exact width_fnodeAt ..
  | _ => cases h

/-- **The site graph is acyclic**: the rank of a parent is below the rank of the site that reads
it. -/
theorem rank_lt_of_mem_parents {u v : Site} (h : u ∈ v.parents) : u.rank < v.rank := by
  cases v with
  | oseed i q c => cases h
  | ostep i q c p =>
    obtain rfl := List.mem_singleton.mp h
    rw [rank_oslot]; exact Nat.lt_succ_self _
  | opk i q =>
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp h
    rw [oend, rank_oslot]; exact Nat.sub_one_lt (radix_pos i).ne'
  | onode i e g =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rw [rank_onodeAt] <;> exact Nat.lt_succ_self _
  | fseed idx gc g c => cases h
  | fstep idx gc g c p =>
    obtain rfl := List.mem_singleton.mp h
    rw [rank_fslot]; exact Nat.lt_succ_self _
  | fgrp idx gc g =>
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp h
    rw [fend, rank_fslot]; exact Nat.sub_one_lt child_radix_pos.1.ne'
  | fgstep idx gc g p =>
    obtain rfl := List.mem_singleton.mp h
    rw [rank_gslot]; exact Nat.lt_succ_self _
  | fpk idx gc =>
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp h
    rw [gend, rank_gslot]
    exact Nat.add_lt_add_left (Nat.sub_one_lt child_radix_pos.2.ne') _
  | fnode idx e y =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rw [rank_fnodeAt] <;> exact Nat.lt_succ_self _
  | froot idx =>
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp h
    rw [rootAt, rank_fnodeAt]; exact Nat.lt_succ_self _

/-- The relation "is a parent of" is well founded: values can be assigned to the sites by
recursion on the parents. -/
theorem parents_wf : WellFounded fun u v : Site => u ∈ v.parents :=
  Subrelation.wf (fun h => rank_lt_of_mem_parents h) (measure rank).wf

/-- The input of a site depends only on the values of its parents: `slot` at the parents whose
label is a slot label, `node` at the parents whose label is a node label. -/
theorem input_congr (v : Site) {slot slot' : Site → BitVec 129} {node node' : Site → BitVec 128}
    (hs : ∀ u ∈ v.parents, u.width = .w129 → slot u = slot' u)
    (hn : ∀ u ∈ v.parents, u.width = .w128 → node u = node' u) :
    v.input slot node = v.input slot' node' := by
  cases v with
  | oseed i q c => rfl
  | ostep i q c p =>
    simp only [input]
    rw [hs _ (List.mem_singleton_self _) (width_oslot ..)]
  | opk i q =>
    simp only [input]
    congr 1; funext c
    exact hs _ (List.mem_ofFn.mpr ⟨c, rfl⟩) (width_oslot ..)
  | onode i e g =>
    simp only [input]
    rw [hn _ (List.mem_cons_self ..) (width_onodeAt ..),
      hn _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (width_onodeAt ..)]
  | fseed idx gc g c => rfl
  | fstep idx gc g c p =>
    simp only [input]
    rw [hs _ (List.mem_singleton_self _) (width_fslot ..)]
  | fgrp idx gc g =>
    simp only [input]
    congr 1; funext c
    exact hs _ (List.mem_ofFn.mpr ⟨c, rfl⟩) (width_fslot ..)
  | fgstep idx gc g p =>
    simp only [input]
    rw [hs _ (List.mem_singleton_self _) (width_gslot ..)]
  | fpk idx gc =>
    simp only [input]
    congr 1; funext g
    exact hs _ (List.mem_ofFn.mpr ⟨g, rfl⟩) (width_gslot ..)
  | fnode idx e y =>
    simp only [input]
    rw [hn _ (List.mem_cons_self ..) (width_fnodeAt ..),
      hn _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (width_fnodeAt ..)]
  | froot idx =>
    simp only [input]
    congr 1; funext t
    exact hn _ (List.mem_ofFn.mpr ⟨t, rfl⟩) (width_fnodeAt ..)

/-- The input of a source is the all-zero block. -/
theorem input_source (v : Site) (h : v.kind = .source) (slot : Site → BitVec 129)
    (node : Site → BitVec 128) : v.input slot node = noInput := by
  cases v <;> first | rfl | cases h

set_option exponentiation.threshold 1024 in
/-- The all-zero block has no class (its tag is 0). -/
theorem classOf_noInput : classOf noInput = none := by decide

end Site

open Site

/-! ### Address fields in range -/

theorem below_eq_some {n x : ℕ} {c : Fin n} : below n x = some c ↔ x = c.val := by
  unfold below
  constructor
  · intro h
    split at h
    · exact congrArg Fin.val (Option.some.inj h)
    · cases h
  · rintro rfl
    rw [dif_pos c.isLt]

theorem belowPred_eq_some {n x : ℕ} {e : Fin n} : belowPred n x = some e ↔ x = e.val + 1 := by
  cases x with
  | zero => simp [belowPred]
  | succ x => simp [belowPred, below_eq_some]

theorem pick_val {n w : ℕ} (f : Fin n → BitVec w) (c : Fin n) : pick f c.val = f c := by
  unfold pick
  rw [dif_pos c.isLt]

private theorem eq_ofNat_of_toNat {w : ℕ} {x : BitVec w} {n : ℕ} (h : x.toNat = n) :
    x = BitVec.ofNat w n := by
  subst h; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The chain, position and height bytes of the hypertree classes hold every value of the honest
ranges. -/
theorem layer_ranges (i : Fin LAYERS) :
    (layer i).chains ≤ 2 ^ 8 ∧ (layer i).radix - 1 ≤ 2 ^ 8 ∧ (layer i).height < 2 ^ 8 := by
  revert i; decide

/-- The group, chain, position and height fields of the few-time classes hold every value of the
honest ranges. -/
theorem child_ranges :
    child.k ≤ 2 ^ 4 ∧ child.s ≤ 2 ^ 8 ∧ child.w - 1 ≤ 2 ^ 8 ∧ child.w2 - 1 ≤ 2 ^ 8 ∧
      FOREST_HEIGHT < 2 ^ 4 := by
  decide

theorem toNat_chain (i : Fin LAYERS) (c : Fin (layer i).chains) :
    (BitVec.ofNat 8 c.val).toNat = c.val :=
  toNat_ofNat_of_lt (lt_of_lt_of_le c.isLt (layer_ranges i).1)

theorem toNat_position (i : Fin LAYERS) (p : Fin ((layer i).radix - 1)) :
    (BitVec.ofNat 8 p.val).toNat = p.val :=
  toNat_ofNat_of_lt (lt_of_lt_of_le p.isLt (layer_ranges i).2.1)

theorem toNat_height (i : Fin LAYERS) (e : Fin (layer i).height) :
    (BitVec.ofNat 8 (e.val + 1)).toNat = e.val + 1 :=
  toNat_ofNat_of_lt (lt_of_le_of_lt e.isLt (layer_ranges i).2.2)

theorem toNat_group (g : Fin child.k) : (BitVec.ofNat 4 g.val).toNat = g.val :=
  toNat_ofNat_of_lt (lt_of_lt_of_le g.isLt child_ranges.1)

theorem toNat_childChain (c : Fin child.s) : (BitVec.ofNat 8 c.val).toNat = c.val :=
  toNat_ofNat_of_lt (lt_of_lt_of_le c.isLt child_ranges.2.1)

theorem toNat_childPosition (p : Fin (child.w - 1)) : (BitVec.ofNat 8 p.val).toNat = p.val :=
  toNat_ofNat_of_lt (lt_of_lt_of_le p.isLt child_ranges.2.2.1)

theorem toNat_groupPosition (p : Fin (child.w2 - 1)) : (BitVec.ofNat 8 p.val).toNat = p.val :=
  toNat_ofNat_of_lt (lt_of_lt_of_le p.isLt child_ranges.2.2.2.1)

theorem toNat_forestHeight (e : Fin FOREST_HEIGHT) :
    (BitVec.ofNat 4 (e.val + 1)).toNat = e.val + 1 :=
  toNat_ofNat_of_lt (lt_of_le_of_lt e.isLt child_ranges.2.2.2.2)

/-! ### The site a query addresses, class by class

Each parser returns a site exactly on the inputs of that site: the honest framing at the address of
the site, with any payload. -/

variable {x : Query} {v : Site}

theorem addrOstep_eq_some :
    addrOstep x = some v ↔ ∃ i q c p val, v = .ostep i q c p ∧
      x = ostepQuery i q (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val) val := by
  simp only [addrOstep, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨i, q, c8, p8, val⟩, hx, c, hc, p, hp, h⟩
    cases h
    have hq := parseOstep_sound hx
    refine ⟨i, q, c, p, val, rfl, ?_⟩
    rw [← eq_ofNat_of_toNat (below_eq_some.mp hc), ← eq_ofNat_of_toNat (below_eq_some.mp hp)]
    exact hq
  · rintro ⟨i, q, c, p, val, rfl, rfl⟩
    exact ⟨(i, _, _, _, val), parseOstep_encode .., c, below_eq_some.mpr (toNat_chain i c), p,
      below_eq_some.mpr (toNat_position i p), rfl⟩

theorem addrOpk_eq_some :
    addrOpk x = some v ↔ ∃ i q ends, v = .opk i q ∧ x = opkQuery i q ends := by
  simp only [addrOpk, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨i, q, ends⟩, hx, h⟩
    cases h
    have hq := parseOpk_sound hx
    exact ⟨i, q, ends, rfl, hq⟩
  · rintro ⟨i, q, ends, rfl, rfl⟩
    exact ⟨⟨i, q, ends⟩, parseOpk_encode .., rfl⟩

theorem addrOnode_eq_some :
    addrOnode x = some v ↔ ∃ i e g l r, v = .onode i e g ∧
      x = onodeQuery i (BitVec.ofNat 8 (e.val + 1)) g l r := by
  simp only [addrOnode, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨i, e8, g, l, r⟩, hx, e, he, h⟩
    cases h
    have hq := parseOnode_sound hx
    refine ⟨i, e, g, l, r, rfl, ?_⟩
    rw [← eq_ofNat_of_toNat (belowPred_eq_some.mp he)]
    exact hq
  · rintro ⟨i, e, g, l, r, rfl, rfl⟩
    exact ⟨(i, _, g, l, r), parseOnode_encode .., e, belowPred_eq_some.mpr (toNat_height i e), rfl⟩

theorem addrFstep_eq_some :
    addrFstep x = some v ↔ ∃ idx gc g c p val, v = .fstep idx gc g c p ∧
      x = fstepQuery idx gc (BitVec.ofNat 4 g.val) (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val)
        val := by
  simp only [addrFstep, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, gc, g4, c8, p8, val⟩, hx, g, hg, c, hc, p, hp, h⟩
    cases h
    have hq := parseFstep_sound hx
    refine ⟨idx, gc, g, c, p, val, rfl, ?_⟩
    rw [← eq_ofNat_of_toNat (below_eq_some.mp hg), ← eq_ofNat_of_toNat (below_eq_some.mp hc),
      ← eq_ofNat_of_toNat (below_eq_some.mp hp)]
    exact hq
  · rintro ⟨idx, gc, g, c, p, val, rfl, rfl⟩
    exact ⟨(idx, gc, _, _, _, val), parseFstep_encode .., g, below_eq_some.mpr (toNat_group g), c,
      below_eq_some.mpr (toNat_childChain c), p, below_eq_some.mpr (toNat_childPosition p), rfl⟩

theorem addrFgrp_eq_some :
    addrFgrp x = some v ↔ ∃ idx gc g ends, v = .fgrp idx gc g ∧
      x = fgrpQuery idx gc (BitVec.ofNat 4 g.val) ends := by
  simp only [addrFgrp, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, gc, g4, ends⟩, hx, g, hg, h⟩
    cases h
    have hq := parseFgrp_sound hx
    refine ⟨idx, gc, g, ends, rfl, ?_⟩
    rw [← eq_ofNat_of_toNat (below_eq_some.mp hg)]
    exact hq
  · rintro ⟨idx, gc, g, ends, rfl, rfl⟩
    exact ⟨(idx, gc, _, ends), parseFgrp_encode .., g, below_eq_some.mpr (toNat_group g), rfl⟩

theorem addrFgstep_eq_some :
    addrFgstep x = some v ↔ ∃ idx gc g p val, v = .fgstep idx gc g p ∧
      x = fgstepQuery idx gc (BitVec.ofNat 4 g.val) (BitVec.ofNat 8 p.val) val := by
  simp only [addrFgstep, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, gc, g4, p8, val⟩, hx, g, hg, p, hp, h⟩
    cases h
    have hq := parseFgstep_sound hx
    refine ⟨idx, gc, g, p, val, rfl, ?_⟩
    rw [← eq_ofNat_of_toNat (below_eq_some.mp hg), ← eq_ofNat_of_toNat (below_eq_some.mp hp)]
    exact hq
  · rintro ⟨idx, gc, g, p, val, rfl, rfl⟩
    exact ⟨(idx, gc, _, _, val), parseFgstep_encode .., g, below_eq_some.mpr (toNat_group g), p,
      below_eq_some.mpr (toNat_groupPosition p), rfl⟩

theorem addrFpk_eq_some :
    addrFpk x = some v ↔ ∃ idx gc gends, v = .fpk idx gc ∧ x = fpkQuery idx gc gends := by
  simp only [addrFpk, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, gc, gends⟩, hx, h⟩
    cases h
    have hq := parseFpk_sound hx
    exact ⟨idx, gc, gends, rfl, hq⟩
  · rintro ⟨idx, gc, gends, rfl, rfl⟩
    exact ⟨(idx, gc, gends), parseFpk_encode .., rfl⟩

theorem addrFnode_eq_some :
    addrFnode x = some v ↔ ∃ idx e y l r, v = .fnode idx e y ∧
      x = fnodeQuery idx (BitVec.ofNat 4 (e.val + 1)) y l r := by
  simp only [addrFnode, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, e4, y, l, r⟩, hx, e, he, h⟩
    cases h
    have hq := parseFnode_sound hx
    refine ⟨idx, e, y, l, r, rfl, ?_⟩
    rw [← eq_ofNat_of_toNat (belowPred_eq_some.mp he)]
    exact hq
  · rintro ⟨idx, e, y, l, r, rfl, rfl⟩
    exact ⟨(idx, _, y, l, r), parseFnode_encode .., e,
      belowPred_eq_some.mpr (toNat_forestHeight e), rfl⟩

theorem addrFroot_eq_some :
    addrFroot x = some v ↔ ∃ idx roots, v = .froot idx ∧ x = frootQuery idx roots := by
  simp only [addrFroot, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨idx, roots⟩, hx, h⟩
    cases h
    have hq := parseFroot_sound hx
    exact ⟨idx, roots, rfl, hq⟩
  · rintro ⟨idx, roots, rfl, rfl⟩
    exact ⟨(idx, roots), parseFroot_encode .., rfl⟩

/-! ### The slot values a query carries -/

section Field

variable (u : Site)

/-- An OSTEP input carries its value field for every site. -/
theorem field_ostep (i q c p val) : field (ostepQuery i q c p val) u = val := by
  simp only [field, classOf_ostep, parseOstep_encode]

/-- An OPK input carries, for a site with index `k`, entry `k` of its packed tuple. -/
theorem field_opk (i q ends) : field (opkQuery i q ends) u = pick ends u.index := by
  simp only [field, classOf_opk, parseOpk_encode]

/-- An FSTEP input carries its value field for every site. -/
theorem field_fstep (idx gc g c p val) : field (fstepQuery idx gc g c p val) u = val := by
  simp only [field, classOf_fstep, parseFstep_encode]

/-- An FGRP input carries, for a site with index `k`, entry `k` of its packed tuple. -/
theorem field_fgrp (idx gc g ends) : field (fgrpQuery idx gc g ends) u = pick ends u.index := by
  simp only [field, classOf_fgrp, parseFgrp_encode]

/-- An FGSTEP input carries its value field for every site. -/
theorem field_fgstep (idx gc g p val) : field (fgstepQuery idx gc g p val) u = val := by
  simp only [field, classOf_fgstep, parseFgstep_encode]

/-- An FPK input carries, for a site with index `k`, entry `k` of its packed tuple. -/
theorem field_fpk (idx gc gends) : field (fpkQuery idx gc gends) u = pick gends u.index := by
  simp only [field, classOf_fpk, parseFpk_encode]

end Field

/-! ### Round trips -/

/-- The input of a site that is not a source addresses that site, whatever values it holds. -/
theorem addr_input (v : Site) (hv : v.kind ≠ .source) (slot : Site → BitVec 129)
    (node : Site → BitVec 128) : addr (v.input slot node) = some v := by
  cases v with
  | oseed i q c => exact absurd rfl hv
  | ostep i q c p =>
    simp only [Site.input, addr, classOf_ostep]
    exact addrOstep_eq_some.mpr ⟨i, q, c, p, _, rfl, rfl⟩
  | opk i q =>
    simp only [Site.input, addr, classOf_opk]
    exact addrOpk_eq_some.mpr ⟨i, q, _, rfl, rfl⟩
  | onode i e g =>
    simp only [Site.input, addr, classOf_onode]
    exact addrOnode_eq_some.mpr ⟨i, e, g, _, _, rfl, rfl⟩
  | fseed idx gc g c => exact absurd rfl hv
  | fstep idx gc g c p =>
    simp only [Site.input, addr, classOf_fstep]
    exact addrFstep_eq_some.mpr ⟨idx, gc, g, c, p, _, rfl, rfl⟩
  | fgrp idx gc g =>
    simp only [Site.input, addr, classOf_fgrp]
    exact addrFgrp_eq_some.mpr ⟨idx, gc, g, _, rfl, rfl⟩
  | fgstep idx gc g p =>
    simp only [Site.input, addr, classOf_fgstep]
    exact addrFgstep_eq_some.mpr ⟨idx, gc, g, p, _, rfl, rfl⟩
  | fpk idx gc =>
    simp only [Site.input, addr, classOf_fpk]
    exact addrFpk_eq_some.mpr ⟨idx, gc, _, rfl, rfl⟩
  | fnode idx e y =>
    simp only [Site.input, addr, classOf_fnode]
    exact addrFnode_eq_some.mpr ⟨idx, e, y, _, _, rfl, rfl⟩
  | froot idx =>
    simp only [Site.input, addr, classOf_froot]
    exact addrFroot_eq_some.mpr ⟨idx, _, rfl, rfl⟩

/-- **What a query that addresses a site is.** It has the call class of the site, the site is not
a source, and the query is the input of the site for the slot values it carries (`field`) and some
node values. -/
theorem addr_spec (h : addr x = some v) :
    classOf x = some v.callClass ∧ v.kind ≠ .source ∧
      ∃ node, v.input (field x) node = x := by
  unfold addr at h
  split at h
  · rename_i hc
    obtain ⟨i, q, c, p, val, rfl, rfl⟩ := addrOstep_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun _ => 0, by simp only [Site.input, field_ostep]⟩
  · rename_i hc
    obtain ⟨i, q, ends, rfl, rfl⟩ := addrOpk_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun _ => 0, by
      simp only [Site.input, field_opk, index_oend, pick_val]⟩
  · rename_i hc
    obtain ⟨i, e, g, l, r, rfl, rfl⟩ := addrOnode_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk),
      Function.update (fun _ => l) (onodeAt i e.castSucc (2 * g + 1)) r, by
      simp only [Site.input, Function.update_self,
        Function.update_of_ne (onode_children_ne i _ g)]⟩
  · rename_i hc
    obtain ⟨idx, gc, g, c, p, val, rfl, rfl⟩ := addrFstep_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun _ => 0, by simp only [Site.input, field_fstep]⟩
  · rename_i hc
    obtain ⟨idx, gc, g, ends, rfl, rfl⟩ := addrFgrp_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun _ => 0, by
      simp only [Site.input, field_fgrp, index_fend, pick_val]⟩
  · rename_i hc
    obtain ⟨idx, gc, g, p, val, rfl, rfl⟩ := addrFgstep_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun _ => 0, by simp only [Site.input, field_fgstep]⟩
  · rename_i hc
    obtain ⟨idx, gc, gends, rfl, rfl⟩ := addrFpk_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun _ => 0, by
      simp only [Site.input, field_fpk, index_gend, pick_val]⟩
  · rename_i hc
    obtain ⟨idx, e, y, l, r, rfl, rfl⟩ := addrFnode_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk),
      Function.update (fun _ => l) (fnodeAt idx e.castSucc (2 * y + 1)) r, by
      simp only [Site.input, Function.update_self,
        Function.update_of_ne (fnode_children_ne idx _ y)]⟩
  · rename_i hc
    obtain ⟨idx, roots, rfl, rfl⟩ := addrFroot_eq_some.mp h
    exact ⟨hc, (fun hk => by cases hk), fun u => pick roots u.index, by
      simp only [Site.input, index_rootAt, pick_val]⟩
  · cases h

/-- A query addresses a site exactly when the site is not a source and the query is the input of
the site for some values of its parents. -/
theorem addr_eq_some_iff :
    addr x = some v ↔ v.kind ≠ .source ∧ ∃ slot node, v.input slot node = x :=
  ⟨fun h => ⟨(addr_spec h).2.1, field x, (addr_spec h).2.2⟩,
    fun ⟨hv, slot, node, hx⟩ => hx ▸ addr_input v hv slot node⟩

/-- In the input of a site, the value carried for a slot parent is the value given for that
parent. -/
theorem field_input (v : Site) (slot : Site → BitVec 129) (node : Site → BitVec 128) {u : Site}
    (hu : u ∈ v.parents) (hw : u.width = .w129) : field (v.input slot node) u = slot u := by
  cases v with
  | oseed i q c => cases hu
  | ostep i q c p =>
    obtain rfl := List.mem_singleton.mp hu
    simp only [Site.input, field_ostep]
  | opk i q =>
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
    simp only [Site.input, field_opk, index_oend, pick_val]
  | onode i e g =>
    rw [node_parents _ rfl u hu] at hw
    cases hw
  | fseed idx gc g c => cases hu
  | fstep idx gc g c p =>
    obtain rfl := List.mem_singleton.mp hu
    simp only [Site.input, field_fstep]
  | fgrp idx gc g =>
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hu
    simp only [Site.input, field_fgrp, index_fend, pick_val]
  | fgstep idx gc g p =>
    obtain rfl := List.mem_singleton.mp hu
    simp only [Site.input, field_fgstep]
  | fpk idx gc =>
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hu
    simp only [Site.input, field_fpk, index_gend, pick_val]
  | fnode idx e y =>
    rw [node_parents _ rfl u hu] at hw
    cases hw
  | froot idx =>
    rw [node_parents _ rfl u hu] at hw
    cases hw

/-! ### The laws -/

private theorem slot_congr {t t' : Table Site} {u : Site} (hw : u.width = .w129)
    (h : low u.width (t u) = low u.width (t' u)) : T129 (t u) = T129 (t' u) := by
  rw [hw] at h; exact h

private theorem node_congr {t t' : Table Site} {u : Site} (hw : u.width = .w128)
    (h : low u.width (t u) = low u.width (t' u)) : T128 (t u) = T128 (t' u) := by
  rw [hw] at h; exact h

/-- The honest input of a site depends only on the kept bits of its parents' labels. -/
theorem wire_local (v : Site) (t t' : Table Site)
    (h : ∀ u ∈ v.parents, low u.width (t u) = low u.width (t' u)) : v.wire t = v.wire t' :=
  input_congr v (slot := fun u => T129 (t u)) (slot' := fun u => T129 (t' u))
    (node := fun u => T128 (t u)) (node' := fun u => T128 (t' u))
    (fun u hu hw => slot_congr hw (h u hu)) (fun u hu hw => node_congr hw (h u hu))

/-- The honest input of a site that is not a source addresses that site. -/
theorem addr_wire (v : Site) (t : Table Site) (hv : v.kind ≠ .source) :
    addr (v.wire t) = some v :=
  addr_input v hv (fun u => T129 (t u)) (fun u => T128 (t u))

/-- In the honest input of a site, the value carried for a slot parent is the kept part of that
parent's label. -/
theorem field_wire (v : Site) (t : Table Site) (u : Site) (hu : u ∈ v.parents)
    (hw : u.width = .w129) : field (v.wire t) u = low .w129 (t u) :=
  field_input v (fun u => T129 (t u)) (fun u => T128 (t u)) hu hw

/-- **The scheme's sites obey the laws of a system of sites.** -/
theorem sites_laws : sites.Laws where
  parents_nodup := parents_nodup
  source_parents := source_parents
  step_parent := step_parent
  tuple_parents := tuple_parents
  node_parents := node_parents
  wire_local := wire_local
  addr_wire := addr_wire
  addr_not_source := fun _ _ h => (addr_spec h).2.1
  field_wire := field_wire

/-! ### `addr` is exact -/

/-- A table of labels with given kept bits: `slot u` at a site whose label is a slot label, `node u`
at a site whose label is a node label; the bits above are zero. -/
def tableOf (slot : Site → BitVec 129) (node : Site → BitVec 128) : Table Site := fun u =>
  match u.width with
  | .w129 => (slot u).setWidth 256
  | .w128 => (node u).setWidth 256

private theorem T129_setWidth (y : BitVec 129) : T129 (y.setWidth 256) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [T129, hj, show j < 256 by omega]

private theorem T128_setWidth (y : BitVec 128) : T128 (y.setWidth 256) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [T128, hj, show j < 256 by omega]

/-- The honest input for the table `tableOf slot node` is the input for the values `slot` and
`node`. -/
theorem wire_tableOf (v : Site) (slot : Site → BitVec 129) (node : Site → BitVec 128) :
    v.wire (tableOf slot node) = v.input slot node :=
  input_congr v (slot := fun u => T129 (tableOf slot node u)) (slot' := slot)
    (node := fun u => T128 (tableOf slot node u)) (node' := node)
    (fun u _ hw => by simp only [tableOf, hw, T129_setWidth])
    (fun u _ hw => by simp only [tableOf, hw, T128_setWidth])

/-- **`addr` is exact.** A query addresses a site exactly when the site is not a source and the
query is the honest input of the site for some table of labels. In particular `addr` is `none` on a
malformed input and on an input whose chain, group, position or height is out of range: no table
gives such an input. -/
theorem addr_iff_wire :
    sites.addr x = some v ↔ sites.kind v ≠ .source ∧ ∃ t, sites.wire v t = x := by
  constructor
  · intro h
    obtain ⟨-, hv, node, hx⟩ := addr_spec h
    exact ⟨hv, tableOf (field x) node, (wire_tableOf v (field x) node).trans hx⟩
  · rintro ⟨hv, t, rfl⟩
    exact addr_wire v t hv

/-- A query with no class, and a query of class OSEED, ODIG, FSEED, RAND or MDIG, addresses no
site. -/
theorem addr_eq_none_of_classOf
    (h : classOf x = none ∨ classOf x = some .oseed ∨ classOf x = some .odig ∨
      classOf x = some .fseed ∨ classOf x = some .rand ∨ classOf x = some .mdig) :
    sites.addr x = none := by
  show addr x = none
  rcases h with h | h | h | h | h | h <;> simp only [addr, h]

/-- The input `wire` gives a source (the all-zero block) addresses no site. -/
theorem addr_wire_source (v : Site) (t : Table Site) (hv : sites.kind v = .source) :
    sites.addr (sites.wire v t) = none := by
  refine addr_eq_none_of_classOf (Or.inl ?_)
  rw [sites_wire, Site.wire, input_source v hv]
  exact classOf_noInput

/-- A tuple site has at least two parents (`l ≥ 2` chains, `s ≥ 2` chains of a group, `k ≥ 2`
groups): the hypothesis `hlen` of `BlindSitesSound.aon_of_all_or_none`. -/
theorem tuple_two_parents (v : Site) (h : sites.kind v = .tuple) :
    2 ≤ (sites.parents v).length := by
  cases v with
  | opk i q => exact (List.length_ofFn (f := fun c => oend i q c)).symm ▸ (layer_security_side i).1
  | fgrp idx gc g =>
    exact (List.length_ofFn (f := fun c => fend idx gc g c)).symm ▸ child_security_side.2.1
  | fpk idx gc =>
    exact (List.length_ofFn (f := fun g => gend idx gc g)).symm ▸ child_security_side.1
  | _ => cases h

/-! ### Classes and rates -/

/-- A query that addresses a site has the call class of the site. -/
theorem classOf_of_addr (h : sites.addr x = some v) : classOf x = some v.callClass :=
  (addr_spec h).1

/-- The honest input of a site that is not a source has the call class of the site. -/
theorem classOf_wire (v : Site) (t : Table Site) (hv : sites.kind v ≠ .source) :
    classOf (sites.wire v t) = some v.callClass :=
  classOf_of_addr (sites_laws.addr_wire v t hv)

/-- The fee of a site in the blind game (`BlindSites.fee`: by kind and kept bits) is the rate of
its call class. -/
theorem fee_eq (v : Site) : BlindSites.fee sites v = siteRate v.callClass := by
  cases v <;> rfl

/-- **A query that addresses a site is charged at most the rate of its own class.** This is the
hypothesis `hrate` of `BlindSites.sites_charged` for the rate `fun q => (classOf q).elim 0
siteRate`. -/
theorem addr_fee_le (h : sites.addr x = some v) :
    BlindSites.fee sites v ≤ (classOf x).elim 0 siteRate := by
  rw [classOf_of_addr h, fee_eq]
  exact le_rfl

open OracleComp OracleSpec OracleComp.EvalDist in
/-- **The blind game of the scheme's sites, charged by call class** (`BlindSites.sites_charged` for
`sites`). For every adversary (coins, hash calls, adaptive disclosures `slots` and node-label
reads), the probability that the blind game on a uniform planted table raises its silent flag is at
most the expected sum, over the adversary's hash calls, of the site rate of the class of the call
(0 for a call with no class and for the classes that are not site classes). -/
theorem charged_by_class {Disc : Type} (slots : Disc → Finset sites.Site) {α : Type}
    (a : OracleComp (BlindSites.AdvSpec sites Disc) α) :
    Pr[fun z => z.2.2 = true | BlindSites.law sites slots a] ≤
      expectedValue (BlindSites.law sites slots a)
        (fun z => (z.1.2.probes.map fun q => (classOf q).elim 0 siteRate).sum) :=
  BlindSites.sites_charged sites slots (fun q => (classOf q).elim 0 siteRate)
    (fun _ _ h => addr_fee_le h) a

end ShrincsGolfCandidate.BigRung.Sec.Sites

#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.sites_laws
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.addr_spec
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.addr_iff_wire
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.addr_eq_none_of_classOf
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.addr_wire_source
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.Site.rank_lt_of_mem_parents
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.Site.parents_wf
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.tuple_two_parents
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.classOf_of_addr
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.classOf_wire
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.fee_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.addr_fee_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.charged_by_class
