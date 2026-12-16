-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPkA
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.RedOverWots
import ShrincsGolfCandidate.S2795.RedDiscFts

/-! # `PlantSite.lean`, part 2 (`RedPlantSite2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2795.Wire (wireF wireWotsLeaf wireBgsGuard wireBgsMerge wireBgsNode)

open ShrincsGolfCandidate.S2795.Red (putT putT_lt putT_putT cap_pos cap_le roundL_pos roundL_le nOwners_le)

theorem shiftRaw_shiftRaw (l : Fin 4) (c : Nat) (y : BitVec 256) : shiftRaw l.val c (shiftRaw l.val c y) = y :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.shiftRaw_shiftRaw l c y

/-- The carries 0 and `c` swapped. -/
def shiftAns (l : Fin 4) (c : Nat) : BitVec 256 ≃ BitVec 256 := ⟨shiftRaw l.val c, shiftRaw l.val c, shiftRaw_shiftRaw l c, shiftRaw_shiftRaw l c⟩

theorem decode_shiftAns (l : Fin 4) {c : Nat} (hc : c < htCarryT l.val) (y : BitVec 256) :
    decodeHWotsTarget l.val c (shiftAns l c y) = decodeHWotsTarget l.val 0 y :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.decode_shiftRaw l c hc y

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) : labelDepth u < labelDepth (.inr s) :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.labelDepth_parent_lt s u hu

theorem labelDepth_le (s : Site) : labelDepth (.inr s) ≤ 2000 :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.labelDepth_le s

theorem siteQuery_inj {s t : Site} {xs ys : List Node} (hx : xs.length = (parents s).length) (hy : ys.length = (parents t).length)
    (h : siteQuery s xs = siteQuery t ys) : s = t ∧ xs = ys :=
  @ShrincsGolfCandidate.S2769.Red.PkACD.siteQuery_inj s t xs ys hx hy h

/-! ### The eight addresses above a masked child -/

theorem MergeGroup.num_lt (g : MergeGroup) (h : g.r.val ≠ 1) : g.t.val < 512 := by
  have hs := g.size
  have hr := g.round
  simp only [smGroups, if_neg h, if_pos (show 2 ≤ g.r.val ∧ g.r.val < 14 by omega)] at hs
  exact hs

theorem MergeGroup.child_eq (g : MergeGroup) (j : Fin 8) :
    child g.r.val (smOwnerAt g.r.val g.t.val j.val) g.leaf = g.t.val % 512 := by
  unfold child smOwnerAt smOwner leaf
  rw [g.width]
  by_cases e : g.r.val = 1 <;> simp only [e, ↓reduceIte] <;> norm_num <;> omega

theorem MergeGroup.lane_site (g : MergeGroup) (j : Fin 8) : (g.site j).lane = j.val := by
  change smLaneAt g.r.val (smOwnerAt g.r.val g.t.val j.val) = _
  unfold smLaneAt smOwnerAt smLane smOwner CodeW.lane1
  split_ifs with h
  · omega
  · have := g.num_lt h
    omega

theorem MergeGroup.shared_site (g : MergeGroup) (j : Fin 8) : (g.site j).shared = true := by
  change smMaskedAt (posU g.pos.val) g.r.val (child g.r.val (smOwnerAt g.r.val g.t.val j.val) g.leaf) = true
  rw [g.child_eq]
  exact g.masked

theorem MergeGroup.group_eq (g : MergeGroup) (j : Fin 8) :
    smGroup g.r.val (smOwnerAt g.r.val g.t.val j.val) g.leaf = g.t.val := by
  rw [smGroup, g.child_eq]
  by_cases h : g.r.val = 1
  · simp only [smOwnerAt, if_pos h]
    omega
  · rw [if_neg h, Nat.add_zero, Nat.mod_eq_of_lt (g.num_lt h)]

theorem MergeGroup.group_site (g : MergeGroup) (j : Fin 8) (h : (g.site j).shared = true) :
    (g.site j).group h = g := by
  have e := g.group_eq j
  cases g with
  | mk p r t hs hm =>
    apply MergeGroup.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr
    exact ⟨rfl, rfl, Fin.ext e⟩

/-- Distinct lanes, including the two stride-32 octets above one
child, cannot occupy the same physical address. -/
theorem MergeGroup.query_inj {g g' : MergeGroup} {i j : Fin 8} {x y : List Node}
    (hx : x.length = 2) (hy : y.length = 2)
    (e : siteQuery (g.site i) x = siteQuery (g'.site j) y) :
    g = g' ∧ i = j ∧ x = y := by
  obtain ⟨hs, hxy⟩ := siteQuery_inj (s := g.site i) (t := g'.site j) hx hy e
  have hl := congrArg Site.lane hs
  rw [g.lane_site, g'.lane_site] at hl
  refine ⟨?_, Fin.ext hl, hxy⟩
  rw [← g.group_site i (g.shared_site i), ← g'.group_site j (g'.shared_site j)]
  exact congrArg (fun s : {s : Site // s.shared = true} => s.val.group s.property)
    (show (⟨g.site i, g.shared_site i⟩ : {s : Site // s.shared = true}) =
      ⟨g'.site j, g'.shared_site j⟩ from Subtype.ext hs)

theorem MergeGroup.parents_eq (g : MergeGroup) (i j : Fin 8) :
    parents (g.site i) = parents (g.site j) := by
  refine congrArg (fun c : OwnerN g.pos.val (g.r.val + 1) =>
    [topEdge g.pos ⟨g.r.val + 1, by omega⟩ c 0,
     topEdge g.pos ⟨g.r.val + 1, by omega⟩ c 1])
      (a₁ := ⟨_, child_lt (g.owner_lt i) g.leaf_lt⟩)
      (a₂ := ⟨_, child_lt (g.owner_lt j) g.leaf_lt⟩) ?_
  exact Fin.ext ((g.child_eq i).trans (g.child_eq j).symm)

theorem MergeGroup.virtual_site (g : MergeGroup) (j : Fin 8) :
    (g.site j).virtual = decide (j.val < 3) := by
  simp only [Site.virtual, g.shared_site, g.lane_site, Bool.true_and]

theorem MergeGroup.sources_site (g : MergeGroup) (j : Fin 8) :
    (g.site j).sources = if j.val < 3 then
      some (g.site (firstLane j.val), g.site (secondLane j.val)) else none := by
  unfold Site.sources
  split_ifs with h hj
  · rw [g.group_site, g.lane_site]
  · simp [g.virtual_site, hj] at h
  · simp only [g.virtual_site, decide_eq_true_eq] at h; contradiction
  · rfl

theorem MergeGroup.value_site (g : MergeGroup) (v : CircuitVals) (j : Fin 8) :
    labelNode v (.inr (g.site j)) =
      smValue (fun k => v.av (g.site ⟨k % 8, Nat.mod_lt _ (by decide)⟩)) j.val := by
  have red : siteRed (g.site j) = mergeNodeOf := by
    change (if (g.site j).shared then mergeNodeOf else chainNodeOf) = _
    rw [if_pos (g.shared_site j)]
  simp only [labelNode, siteValue, g.sources_site, smValue, g.lane_site, red]
  split_ifs with hj
  · have hf : (⟨smFst j.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = firstLane j.val :=
      Fin.ext (Nat.mod_eq_of_lt (firstLane j.val).isLt)
    have hs : (⟨smSnd j.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = secondLane j.val :=
      Fin.ext (Nat.mod_eq_of_lt (secondLane j.val).isLt)
    rw [hf, hs]
  · rw [show (⟨j.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = j from
        Fin.ext (Nat.mod_eq_of_lt j.isLt)]

theorem lane_lt {p : PosN} {r : Fin 14} (o : OwnerN p.val r.val) :
    smLaneAt r.val o.val < 8 := by
  have := o.isLt.trans_le (nOwners_posU_le _ _)
  unfold smLaneAt smLane CodeW.lane1
  split <;> omega

theorem owner_group {p : PosN} {r : Fin 14} (hr : 1 ≤ r.val)
    (o : OwnerN p.val r.val) (x : Fin (2 ^ roundL r.val)) :
    smOwnerAt r.val (smGroup r.val o.val x.val) (smLaneAt r.val o.val) = o.val ∧
    smGroup r.val o.val x.val % 2 ^ roundL r.val = x.val := by
  have ho := o.isLt.trans_le (nOwners_posU_le _ _)
  have hx := x.isLt
  have hw : roundL r.val = if r.val = 1 then 4 else 3 := by
    unfold roundL; split_ifs <;> omega
  unfold smOwnerAt smGroup smLaneAt smOwner smLane child CodeW.lane1
  generalize x.val = u at hx ⊢
  rw [hw] at hx ⊢
  by_cases e : r.val = 1 <;> simp only [e, ↓reduceIte] at hx ⊢ <;> norm_num at hx ⊢ <;> omega

theorem Site.shared_index (s : Site) (h : s.shared = true) :
    ∃ j : Fin 8, (s.group h).site j = s := by
  cases s with
  | bgsMerge p r o x =>
    have hr : 1 ≤ r.val := ((Site.bgsMerge p r o x).group h).round
    have e := owner_group (p := p) (r := r) hr o x
    exact ⟨⟨_, lane_lt (p := p) (r := r) o⟩,
      congrArg₂ (Site.bgsMerge p r) (Fin.ext e.1) (Fin.ext e.2)⟩
  | _ => cases h

theorem Site.sources_ok {s a b : Site} (h : s.sources = some (a, b)) :
    a.virtual = false ∧ b.virtual = false ∧ a ≠ b ∧
    parents a = parents s ∧ parents b = parents s ∧
    labelDepth (.inr a) < labelDepth (.inr s) ∧ labelDepth (.inr b) < labelDepth (.inr s) := by
  have hv : s.virtual = true := by
    unfold Site.sources at h
    split at h
    · assumption
    · cases h
  obtain ⟨hs, _⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨j, hj⟩ := s.shared_index hs
  generalize s.group hs = g at hj
  subst s
  rw [g.sources_site] at h
  split at h
  case isFalse => cases h
  rename_i hj
  cases h
  have ends : ∀ i : Fin 8, i.val < 3 →
      ¬ (firstLane i.val).val < 3 ∧ ¬ (secondLane i.val).val < 3 ∧
        (firstLane i.val).val ≠ (secondLane i.val).val := by decide
  obtain ⟨hf, hs, hne⟩ := ends j hj
  have ha : (g.site (firstLane j.val)).virtual = false := by simp [g.virtual_site, hf]
  have hb : (g.site (secondLane j.val)).virtual = false := by simp [g.virtual_site, hs]
  refine ⟨ha, hb, fun e => hne ?_, g.parents_eq _ _, g.parents_eq _ _, ?_, ?_⟩
  · simpa only [g.lane_site] using congrArg Site.lane e
  · change (14 - g.r.val) * 100 + (if (g.site (firstLane j.val)).virtual then 1 else 0) <
      (14 - g.r.val) * 100 + (if (g.site j).virtual then 1 else 0)
    simp [ha, hv]
  · change (14 - g.r.val) * 100 + (if (g.site (secondLane j.val)).virtual then 1 else 0) <
      (14 - g.r.val) * 100 + (if (g.site j).virtual then 1 else 0)
    simp [hb, hv]

/-! ### Evaluation and programming in increasing order of depth -/

theorem labelDepth_wf : WellFounded (fun a b : Label => labelDepth a < labelDepth b) := by
  exact (measure labelDepth).wf

theorem readSites_depth {s a : Site} (h : a ∈ s.readSites) :
    a.virtual = false ∧ labelDepth (.inr a) ≤ labelDepth (.inr s) := by
  unfold Site.readSites at h
  rcases he : s.sources with _ | ⟨b, c⟩
  · rw [he] at h
    obtain rfl : a = s := List.mem_singleton.mp h
    refine ⟨?_, le_rfl⟩
    cases hv : a.virtual with
    | false => rfl
    | true => simp [Site.sources, hv] at he
  · rw [he] at h
    obtain ⟨hb, hc, _, _, _, db, dc⟩ := Site.sources_ok he
    rcases List.mem_cons.mp h with rfl | hh
    · exact ⟨hb, db.le⟩
    · obtain rfl := List.mem_singleton.mp hh
      exact ⟨hc, dc.le⟩

theorem siteValue_congr {f f' : Site → BitVec 256} (s : Site)
    (h : ∀ a ∈ s.readSites, f a = f' a) : siteValue f s = siteValue f' s := by
  unfold Site.readSites at h
  unfold siteValue
  rcases he : s.sources with _ | ⟨a, b⟩
  · rw [he] at h
    exact congrArg (siteRed s) (h s (by simp))
  · rw [he] at h
    exact congrArg₂ (smSyn (smA s.lane)) (h a (by simp)) (h b (by simp))

end ShrincsGolfCandidate.S2769.Red
