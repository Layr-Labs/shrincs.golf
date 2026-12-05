import Mathlib.Tactic

/-! Counting the conditional owner transitions of the V5 De Bruijn recurrence. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.OwnerTransition

/-- An owner tag is the residue modulo four. -/
def tag (owner : Nat) : Nat := owner % 4

/-- Follow one De Bruijn edge. -/
def next (owner : Nat) (leaf : Fin 32) : Nat := tag owner * 32 + leaf.val

theorem next_lt (owner : Nat) (leaf : Fin 32) : next owner leaf < 128 := by
  have ht := Nat.mod_lt owner (by decide : 0 < 4)
  have hl := leaf.isLt
  unfold next tag
  omega

theorem tag_next (owner : Nat) (leaf : Fin 32) : tag (next owner leaf) = tag leaf.val := by
  unfold tag next
  omega

theorem next_eq_iff {a b : Nat} {x y : Fin 32} :
    next a x = next b y ↔ tag a = tag b ∧ x = y := by
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro h
    unfold next at h
    exact ⟨by omega, Fin.ext (by omega)⟩
  · rintro ⟨h, rfl⟩
    simp [next, h]

/-- Initial owners conditioned to differ from the target owner. -/
def initialMiss (target : Fin 16) : Finset (Fin 16) := Finset.univ.erase target

theorem card_initialMiss (target : Fin 16) : (initialMiss target).card = 15 := by
  simp [initialMiss]

theorem card_initialMiss_tag (target : Fin 16) :
    ((initialMiss target).filter (fun a => tag a.val = tag target.val)).card = 3 := by
  fin_cases target <;> decide +kernel

/-- Previous leaves consistent with a miss at the current layer. -/
def missLeaves (prior target : Nat) (leaf : Fin 32) : Finset (Fin 32) :=
  Finset.univ.filter (fun x => next prior x ≠ next target leaf)

theorem missLeaves_eq (prior target : Nat) (leaf : Fin 32) :
    missLeaves prior target leaf =
      if tag prior = tag target then Finset.univ.erase leaf else Finset.univ := by
  ext x
  by_cases h : tag prior = tag target <;> simp [missLeaves, next_eq_iff, h]

theorem card_leaf_tag (leaf : Fin 32) :
    (Finset.univ.filter (fun x : Fin 32 => tag x.val = tag leaf.val)).card = 8 := by
  fin_cases leaf <;> decide +kernel

theorem card_missLeaves_tag (prior target : Nat) (leaf : Fin 32) :
    (((missLeaves prior target leaf).filter (fun x => tag x.val = tag leaf.val)).card,
      (missLeaves prior target leaf).card) =
      if tag prior = tag target then (7, 31) else (8, 32) := by
  rw [missLeaves_eq]
  split_ifs
  · rw [Finset.filter_erase]
    simp [Finset.card_erase_of_mem, card_leaf_tag]
  · simp [card_leaf_tag]

/-- A cold prior initially has three matching tags among fifteen possible owners.
    Its fresh leaf matches with probability one in thirty-two. -/
theorem initial_cold_probability (target : Fin 16) :
    ((((initialMiss target).filter (fun a => tag a.val = tag target.val)).card : ℚ) /
      (initialMiss target).card) / 32 = 1 / 160 := by
  rw [card_initialMiss_tag, card_initialMiss]
  norm_num

/-- After a miss, the number of eligible previous leaves with the target tag
    is at most a quarter of the eligible previous leaves. -/
theorem missed_tag_probability_le (prior target : Nat) (leaf : Fin 32) :
    (((missLeaves prior target leaf).filter
      (fun x => tag (next prior x) = tag (next target leaf))).card : ℚ) /
      (missLeaves prior target leaf).card ≤ 1 / 4 := by
  simp only [tag_next]
  have h := card_missLeaves_tag prior target leaf
  split_ifs at h <;> obtain ⟨hnum, hden⟩ := Prod.mk.inj h <;> rw [hnum, hden] <;> norm_num

/-- The probability of a fresh leaf match among eligible tag matches gives
    the cold-prior transition bound. -/
theorem later_cold_probability_le (prior target : Nat) (leaf : Fin 32) :
    ((((missLeaves prior target leaf).filter
      (fun x => tag (next prior x) = tag (next target leaf))).card : ℚ) /
      (missLeaves prior target leaf).card) / 32 ≤ 1 / 128 := by
  calc _ ≤ (1 / 4 : ℚ) / 32 :=
        div_le_div_of_nonneg_right (missed_tag_probability_le prior target leaf) (by norm_num)
    _ = _ := by norm_num

/-- The prior leaf is in the sibling subtree at the given depth. -/
def splitLeaves (depth : Fin 5) (target : Fin 32) : Finset (Fin 32) :=
  Finset.univ.filter (fun x =>
    x.val / 2 ^ (5 - depth.val) = target.val / 2 ^ (5 - depth.val) ∧
    x.val / 2 ^ (4 - depth.val) ≠ target.val / 2 ^ (4 - depth.val))

/-- The first three splits leave both tag bits uniform. Either of the last
    two splits forces a tag mismatch. The coverage test may reveal the split
    depth of a prior that leaves the target owner. -/
theorem splitLeaves_tag_bound (depth : Fin 5) (target : Fin 32) :
    4 * ((splitLeaves depth target).filter (fun x => tag x.val = tag target.val)).card ≤
      (splitLeaves depth target).card := by
  fin_cases depth <;> fin_cases target <;> decide +kernel

/-- Only one fresh leaf can hit a given successor. This also applies when
    a saturated state leaves the prior's tag unspecified. -/
theorem card_next_hit_le_one (prior target : Nat) (leaf : Fin 32) :
    (Finset.univ.filter (fun x => next prior x = next target leaf)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact ((next_eq_iff.mp (Finset.mem_filter.mp hx).2).2).trans
    ((next_eq_iff.mp (Finset.mem_filter.mp hy).2).2).symm

/-- At layer zero a prior outside two distinct target owners has at most
    three of fourteen possible owners with the tag of either target. -/
theorem initial_pair_miss_tag_bound (target other : Fin 16) :
    (((initialMiss target).erase other).filter (fun a => tag a.val = tag target.val)).card ≤ 3 := by
  rw [← card_initialMiss_tag target]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))

/-- At layer zero, two distinct targets have equal tags with probability
    three in fifteen. -/
theorem initial_distinct_equal_tag_probability (target : Fin 16) :
    (((initialMiss target).filter (fun a => tag a.val = tag target.val)).card : ℚ) /
      (initialMiss target).card = 1 / 5 := by
  rw [card_initialMiss_tag, card_initialMiss]
  norm_num

/-- The excluded previous leaves of a prior currently outside both target owners. -/
def pairExcluded (prior target other : Nat) (leaf otherLeaf : Fin 32) : Finset (Fin 32) :=
  (if tag prior = tag target then {leaf} else ∅) ∪
    (if tag prior = tag other then {otherLeaf} else ∅)

theorem mem_pairExcluded_iff (prior target other : Nat) (leaf otherLeaf x : Fin 32) :
    x ∈ pairExcluded prior target other leaf otherLeaf ↔
      next prior x = next target leaf ∨ next prior x = next other otherLeaf := by
  rw [pairExcluded, Finset.mem_union, next_eq_iff, next_eq_iff]
  apply or_congr <;> split_ifs <;> simp_all

theorem card_pairExcluded_le (prior target other : Nat) (leaf otherLeaf : Fin 32) :
    (pairExcluded prior target other leaf otherLeaf).card ≤ 2 := by
  unfold pairExcluded
  refine (Finset.card_union_le _ _).trans ?_
  split_ifs <;> simp

theorem target_mem_pairExcluded_of_card_two (prior target other : Nat) (leaf otherLeaf : Fin 32)
    (h : 2 ≤ (pairExcluded prior target other leaf otherLeaf).card) :
    leaf ∈ pairExcluded prior target other leaf otherLeaf := by
  unfold pairExcluded at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- Two excluded leaves include the first target leaf. With one or zero
    exclusions the remaining tag class has at most eight elements, and
    with two exclusions it has at most seven. -/
theorem later_pair_miss_tag_bound (prior target other : Nat) (leaf otherLeaf : Fin 32) :
    let excluded := pairExcluded prior target other leaf otherLeaf
    let available := Finset.univ \ excluded
    31 * (available.filter (fun x => tag x.val = tag leaf.val)).card ≤ 8 * available.card := by
  dsimp only
  let excluded := pairExcluded prior target other leaf otherLeaf
  let available := Finset.univ \ excluded
  let tagClass := (Finset.univ : Finset (Fin 32)).filter (fun x => tag x.val = tag leaf.val)
  have hexc : excluded.card ≤ 2 := card_pairExcluded_le prior target other leaf otherLeaf
  have havail : available.card = 32 - excluded.card := by
    rw [show available = Finset.univ \ excluded from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have htag : tagClass.card = 8 := card_leaf_tag leaf
  have hsub : (available.filter (fun x => tag x.val = tag leaf.val)) ⊆ tagClass :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hcard := Finset.card_le_card hsub
  change 31 * (available.filter (fun x => tag x.val = tag leaf.val)).card ≤ 8 * available.card
  by_cases h : excluded.card ≤ 1
  · omega
  · have hleaf : leaf ∈ excluded :=
      target_mem_pairExcluded_of_card_two prior target other leaf otherLeaf (by change 2 ≤ excluded.card; omega)
    have hsub' : (available.filter (fun x => tag x.val = tag leaf.val)) ⊆ tagClass.erase leaf := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
      intro heq
      subst x
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 hleaf
    have hcard' := Finset.card_le_card hsub'
    have hmem : leaf ∈ tagClass := by simp [tagClass]
    rw [Finset.card_erase_of_mem hmem, htag] at hcard'
    omega

/-- The probability of hitting either designated successor of a cold prior
    in the two-target model is bounded separately by `1/124`. -/
theorem later_pair_cold_probability_le (prior target other : Nat) (leaf otherLeaf : Fin 32) :
    let available := Finset.univ \ pairExcluded prior target other leaf otherLeaf
    (((available.filter (fun x => tag (next prior x) = tag (next target leaf))).card : ℚ) /
      available.card) / 32 ≤ 1 / 124 := by
  dsimp only
  simp only [tag_next]
  let available := Finset.univ \ pairExcluded prior target other leaf otherLeaf
  have hAvail : available.card = 32 - (pairExcluded prior target other leaf otherLeaf).card := by
    rw [show available = Finset.univ \ pairExcluded prior target other leaf otherLeaf from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hcard := card_pairExcluded_le prior target other leaf otherLeaf
  have hpos : (0 : ℚ) < available.card := by
    exact_mod_cast (show 0 < available.card by omega)
  have hc : (31 : ℚ) * (available.filter (fun x => tag x.val = tag leaf.val)).card ≤ 8 * available.card := by
    exact_mod_cast later_pair_miss_tag_bound prior target other leaf otherLeaf
  change (((available.filter (fun x => tag x.val = tag leaf.val)).card : ℚ) /
    available.card) / 32 ≤ 1 / 124
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 32), div_le_iff₀ hpos]
  linarith

/-- Conditional sampling of an eligible prior and an independent uniform fresh leaf. -/
def successorProbability {α : Type*} (eligible : Finset α) (owner : α → Nat)
    (target : Nat) (leaf : Fin 32) : ℚ :=
  (((eligible ×ˢ (Finset.univ : Finset (Fin 32))).filter
    (fun p => next (owner p.1) p.2 = next target leaf)).card : ℚ) /
    (eligible.card * 32 : Nat)

theorem successorProbability_eq {α : Type*} (eligible : Finset α) (owner : α → Nat)
    (target : Nat) (leaf : Fin 32) :
    successorProbability eligible owner target leaf =
      (((eligible.filter (fun a => tag (owner a) = tag target)).card : ℚ) / eligible.card) /
        32 := by
  have h : ((eligible ×ˢ (Finset.univ : Finset (Fin 32))).filter
      (fun p => next (owner p.1) p.2 = next target leaf)) =
      eligible.filter (fun a => tag (owner a) = tag target) ×ˢ {leaf} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      next_eq_iff, Finset.mem_singleton]
    exact and_assoc.symm
  rw [successorProbability, h, Finset.card_product, Finset.card_singleton, mul_one,
    Nat.cast_mul, Nat.cast_ofNat, div_div]

theorem initial_successorProbability (target : Fin 16) (leaf : Fin 32) :
    successorProbability (initialMiss target) Fin.val target.val leaf = 1 / 160 := by
  rw [successorProbability_eq, initial_cold_probability]

theorem later_successorProbability_le (prior target : Nat) (previous fresh : Fin 32) :
    successorProbability (missLeaves prior target previous) (next prior)
      (next target previous) fresh ≤ 1 / 128 := by
  rw [successorProbability_eq]
  exact later_cold_probability_le prior target previous

theorem split_successorProbability_le (prior : Nat) (depth : Fin 5)
    (previous fresh : Fin 32) :
    successorProbability (splitLeaves depth previous) (next prior)
      (next prior previous) fresh ≤ 1 / 128 := by
  rw [successorProbability_eq]
  simp only [tag_next]
  by_cases hempty : (splitLeaves depth previous).card = 0
  · simp [hempty]
  · have hpos : (0 : ℚ) < (splitLeaves depth previous).card := by exact_mod_cast Nat.pos_of_ne_zero hempty
    have hcard : (4 : ℚ) * ((splitLeaves depth previous).filter
        (fun x => tag x.val = tag previous.val)).card ≤ (splitLeaves depth previous).card := by
      exact_mod_cast splitLeaves_tag_bound depth previous
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 32), div_le_iff₀ hpos]
    linarith

theorem pair_successorProbability_le (prior target other : Nat)
    (previous otherPrevious fresh : Fin 32) :
    successorProbability (Finset.univ \ pairExcluded prior target other previous otherPrevious)
      (next prior) (next target previous) fresh ≤ 1 / 124 := by
  rw [successorProbability_eq]
  exact later_pair_cold_probability_le prior target other previous otherPrevious

/-- Given the observed source owner, equal tags make the next hit depend
    only on the fresh leaf. Distinct owners can have equal tags. -/
theorem successorProbability_of_same_tag (prior target : Nat) (leaf : Fin 32)
    (h : tag prior = tag target) :
    successorProbability ({prior} : Finset Nat) id target leaf = 1 / 32 := by
  rw [successorProbability_eq]
  have hs : ({prior} : Finset Nat).filter (fun a => tag (id a) = tag target) = {prior} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, id_eq]
    exact ⟨And.left, fun ha => ⟨ha, ha.symm ▸ h⟩⟩
  rw [hs]
  simp

theorem successorProbability_le_saturated {α : Type*} (eligible : Finset α)
    (owner : α → Nat) (target : Nat) (leaf : Fin 32) :
    successorProbability eligible owner target leaf ≤ 1 / 32 := by
  rw [successorProbability_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℚ) ≤ 32)
  by_cases hempty : eligible.card = 0
  · simp [hempty]
  · have hpos : (0 : ℚ) < eligible.card := by exact_mod_cast Nat.pos_of_ne_zero hempty
    apply (div_le_iff₀ hpos).2
    rw [one_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.OwnerTransition
