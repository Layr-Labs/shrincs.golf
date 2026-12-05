import ShrincsGolfCandidate.RhoB2.DeBruijnCoverage

/-! The information exposed by a covered layer and the fibers it leaves for the next one. -/

namespace ShrincsGolfCandidate.RhoB2.DeBruijn

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage
open scoped BigOperators
set_option maxRecDepth 8192

/-- An active leaf either equals the target or diverges at one of its five edges. -/
noncomputable def leafClass (target leaf : Fin 32) : Option (Fin 5) :=
  if h : leaf = target then none else some (BgsLocal.exists_unique_divergesAt target leaf h).choose

def classLeaves (target : Fin 32) : Option (Fin 5) → Finset (Fin 32)
  | none => {target}
  | some d => OwnerTransition.splitLeaves d target

theorem leafClass_eq_iff (target leaf : Fin 32) (c : Option (Fin 5)) :
    leafClass target leaf = c ↔ leaf ∈ classLeaves target c := by
  classical
  by_cases h : leaf = target
  · subst leaf
    cases c with
    | none => simp [leafClass, classLeaves]
    | some d =>
      simp only [leafClass, ↓reduceDIte, reduceCtorEq, false_iff, classLeaves, OccLocal.mem_splitLeaves_iff]
      exact fun he => he.2 rfl
  · have hc := (BgsLocal.exists_unique_divergesAt target leaf h).choose_spec
    cases c with
    | none => simp [leafClass, classLeaves, h]
    | some d =>
      rw [leafClass, dif_neg h, Option.some.injEq, classLeaves, OccLocal.mem_splitLeaves_iff]
      exact ⟨fun he => he ▸ hc.1, fun hd => (hc.2 d hd).symm⟩

abbrev Observation := (Option (Fin 5) × Fin BGS_NK) ⊕ Bool

/-- For an active prior record its divergence class and rank. For other
    priors record only whether they enter the next target owner. -/
noncomputable def observe (record : Bool) (owner target : Nat) (leaf : Fin 32) (x : LeafRank) : Observation :=
  if record then .inl (leafClass leaf x.1, x.2)
  else .inr (decide (child owner x = OwnerTransition.next target leaf))

def observedLeaves (record : Bool) (owner target : Nat) (leaf : Fin 32) :
    Observation → Finset (Fin 32)
  | .inl (c, _) => if record then classLeaves leaf c else ∅
  | .inr hit =>
    if record then ∅
    else Finset.univ.filter fun x => decide (OwnerTransition.next owner x = OwnerTransition.next target leaf) = hit

def observedRanks : Observation → Finset (Fin BGS_NK)
  | .inl (_, rank) => {rank}
  | .inr _ => Finset.univ

theorem observe_eq_iff (record : Bool) (owner target : Nat) (leaf : Fin 32) (x : LeafRank)
    (b : Observation) :
    observe record owner target leaf x = b ↔
      x.1 ∈ observedLeaves record owner target leaf b ∧ x.2 ∈ observedRanks b := by
  rcases b with ⟨c, rank⟩ | hit <;> cases record <;>
    simp [observe, observedLeaves, observedRanks, child, leafClass_eq_iff, Finset.mem_singleton]
  by_cases h : OwnerTransition.next owner x.1 = OwnerTransition.next target leaf <;> simp [h]

def Observation.hit (b : Observation) : Bool :=
  match b with
  | .inl (c, _) => c.isNone
  | .inr hit => hit

theorem observe_isHit (record : Bool) (owner target : Nat) (leaf : Fin 32) (x : LeafRank)
    (h : record = true → owner = target) :
    (observe record owner target leaf x).hit = true ↔ child owner x = OwnerTransition.next target leaf := by
  cases record with
  | false => simp [observe, Observation.hit]
  | true =>
    have he := h rfl
    subst owner
    rw [observe, if_pos rfl, Observation.hit, child, OwnerTransition.next_eq_iff]
    simp only [true_and, eq_self_iff_true]
    by_cases hleaf : x.1 = leaf <;> simp [leafClass, hleaf]

/-- Every local coverage flag of an active prior can be recovered from its observation. -/
def observationCovers (digits : Fin BGS_NK → Codebook.BgsDigits) (targetRank : Fin BGS_NK) (i : Fin 6) :
    Observation → Prop
  | .inl (none, rank) => (digits targetRank i).val ≤ (digits rank i).val
  | .inl (some d, rank) =>
    i.val = d.val ∨ (i.val < d.val ∧ (digits targetRank i).val ≤ (digits rank i).val)
  | .inr _ => False

theorem localCoverage_observe (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owner target : Nat) (t x : LeafRank) (i : Fin 6) :
    observationCovers digits t.2 i (observe true owner target t.1 x) ↔
      BgsLocal.priorCoversReq (t.1, digits t.2) (x.1, digits x.2) i := by
  classical
  rw [observe, if_pos rfl]
  cases hc : leafClass t.1 x.1 with
  | none =>
    have h : x.1 = t.1 := by
      simpa [classLeaves] using (leafClass_eq_iff t.1 x.1 none).mp hc
    unfold BgsLocal.priorCoversReq
    split_ifs <;> simp [observationCovers, h, BgsLocal.divergesAt, BgsLocal.sharesPrefix]
  | some d =>
    have h : BgsLocal.divergesAt d x.1 t.1 :=
      (OccLocal.mem_splitLeaves_iff d t.1 x.1).mp ((leafClass_eq_iff t.1 x.1 (some d)).mp hc)
    exact (OccLocal.priorCoversReq_iff_of_divergence h _ _ i).symm

/-- With both the owner and the target leaf fixed, the fiber of the recorded
    observation is the product of its eligible leaves and eligible ranks. -/
theorem observation_fiber (record : Bool) (owner target : Nat) (leaf : Fin 32) (b : Observation) :
    (Finset.univ.filter fun x : LeafRank => observe record owner target leaf x = b) =
      observedLeaves record owner target leaf b ×ˢ observedRanks b := by
  ext x
  simp [observe_eq_iff]

theorem uniformMass_event {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, if p x then uniformMass α x else 0) =
      ((Finset.univ.filter p).card : ℚ) / Fintype.card α := by
  rw [← Finset.sum_filter]
  simp [uniformMass, div_eq_mul_inv, nsmul_eq_mul]

theorem observationMass_eq (record : Bool) (owner target : Nat) (leaf : Fin 32) (b : Observation) :
    observationMass (uniformMass LeafRank) (observe record owner target leaf) b =
      ((observedLeaves record owner target leaf b).card * (observedRanks b).card : ℚ) /
        Fintype.card LeafRank := by
  rw [observationMass, uniformMass_event, observation_fiber, Finset.card_product, Nat.cast_mul]

private theorem observedLeaves_pos {record : Bool} {owner target : Nat} {leaf : Fin 32} {b : Observation}
    (h : 0 < observationMass (uniformMass LeafRank) (observe record owner target leaf) b) :
    0 < (observedLeaves record owner target leaf b).card := by
  rw [observationMass_eq] at h
  by_contra hn
  rw [Nat.eq_zero_of_not_pos hn, Nat.cast_zero, zero_mul, zero_div] at h
  exact (lt_irrefl _ h)

/-- In a nonempty observation fiber the conditional leaf distribution is
    uniform over the allowed leaves. -/
theorem conditional_leaf_event (record : Bool) (owner target : Nat) (leaf : Fin 32) (b : Observation)
    (hb : 0 < observationMass (uniformMass LeafRank) (observe record owner target leaf) b)
    (p : Fin 32 → Prop) [DecidablePred p] :
    (∑ x : LeafRank, if p x.1 then conditionalMass (uniformMass LeafRank)
      (observe record owner target leaf) b x else 0) =
      (((observedLeaves record owner target leaf b).filter p).card : ℚ) /
        (observedLeaves record owner target leaf b).card := by
  classical
  let L := observedLeaves record owner target leaf b
  let K := observedRanks b
  let m := observationMass (uniformMass LeafRank) (observe record owner target leaf) b
  have hL : (L.card : ℚ) ≠ 0 := by exact_mod_cast (observedLeaves_pos hb).ne'
  have hK : (K.card : ℚ) ≠ 0 := by
    intro hk
    rw [observationMass_eq] at hb
    change 0 < ((L.card : ℚ) * K.card) / Fintype.card LeafRank at hb
    simp [hk] at hb
  have hbox : (Finset.univ.filter (fun x : LeafRank => p x.1 ∧ observe record owner target leaf x = b)) =
      L.filter p ×ˢ K := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, observe_eq_iff, Finset.mem_product, L, K]
    tauto
  calc
    _ = (∑ x : LeafRank, if p x.1 ∧ observe record owner target leaf x = b then uniformMass LeafRank x else 0) / m := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hp : p x.1 <;> by_cases he : observe record owner target leaf x = b <;>
        simp only [conditionalMass, m, hp, he, ↓reduceIte, true_and, false_and, and_false, zero_div]
    _ = (((L.filter p).card : ℚ) * K.card / Fintype.card LeafRank) / m := by
      rw [uniformMass_event, hbox, Finset.card_product, Nat.cast_mul]
    _ = _ := by
      dsimp only [m]
      rw [observationMass_eq]
      change ((↑(L.filter p).card * ↑K.card / ↑(Fintype.card LeafRank)) : ℚ) /
        ((↑L.card * ↑K.card / ↑(Fintype.card LeafRank)) : ℚ) = (↑(L.filter p).card : ℚ) / ↑L.card
      have hcard : Fintype.card LeafRank = 32 * 1120 := by
        change Fintype.card (Fin 32 × Fin 1120) = _
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hN : (Fintype.card LeafRank : ℚ) ≠ 0 := by rw [hcard]; norm_num
      field_simp [hN, hL, hK]

theorem conditional_cold_tag_le (record : Bool) (owner target : Nat) (leaf : Fin 32) (b : Observation)
    (hMiss : b.hit = false)
    (hb : 0 < observationMass (uniformMass LeafRank) (observe record owner target leaf) b) :
    (∑ x : LeafRank,
      if OwnerTransition.tag (child owner x) = OwnerTransition.tag (OwnerTransition.next target leaf)
      then conditionalMass (uniformMass LeafRank) (observe record owner target leaf) b x else 0) ≤ 1 / 4 := by
  unfold child
  rw [conditional_leaf_event record owner target leaf b hb
    (fun x => OwnerTransition.tag (OwnerTransition.next owner x) =
      OwnerTransition.tag (OwnerTransition.next target leaf))]
  simp only [OwnerTransition.tag_next]
  have hpos := observedLeaves_pos hb
  rcases b with ⟨branch, rank⟩ | isHit
  · cases branch with
    | none => simp [Observation.hit] at hMiss
    | some depth =>
      have hr : record = true := by
        cases record <;> simp [observedLeaves] at hpos ⊢
      simp only [observedLeaves, hr, ↓reduceIte, classLeaves] at hpos ⊢
      rw [div_le_iff₀ (by exact_mod_cast hpos : (0 : ℚ) < (OwnerTransition.splitLeaves depth leaf).card)]
      have hc : (4 : ℚ) * (((OwnerTransition.splitLeaves depth leaf).filter
          (fun x => OwnerTransition.tag x.val = OwnerTransition.tag leaf.val)).card : ℚ) ≤
            ((OwnerTransition.splitLeaves depth leaf).card : ℚ) := by
        exact_mod_cast OwnerTransition.splitLeaves_tag_bound depth leaf
      linarith
  · have hh : isHit = false := hMiss
    subst isHit
    have hr : record = false := by cases record <;> simp [observedLeaves] at hpos ⊢
    simp only [observedLeaves, hr, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    simpa [OwnerTransition.tag_next, OwnerTransition.missLeaves] using
      OwnerTransition.missed_tag_probability_le owner target leaf

end ShrincsGolfCandidate.RhoB2.DeBruijn
