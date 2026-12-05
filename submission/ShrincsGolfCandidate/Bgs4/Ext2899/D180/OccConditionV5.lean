import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLawV5

/-! Conditional reduction of a covered layer to the next active count. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.RhoB2.DeBruijn
open TransitionAverage
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def coversOne {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Owner) (t : LeafRank) (fresh : Fin q → LeafRank) : Prop :=
  ∀ i : Fin 6, ∃ a : Fin q, owners a = target ∧
    BgsLocal.priorCoversReq (t.1, digits t.2) ((fresh a).1, digits (fresh a).2) i

theorem coversLayer_one {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Owner) (t : LeafRank) (fresh : Fin q → LeafRank) :
    coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) fresh (fun _ : Fin 1 => t) ↔
      coversOne digits owners target t fresh := by
  simp [coversOne, coversLayer, Fin.ext_iff]

def coversObservation {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Owner) (rank : Fin BGS_NK) (seen : Fin q → Observation) : Prop :=
  ∀ i : Fin 6, ∃ a : Fin q, owners a = target ∧ observationCovers digits rank i (seen a)

noncomputable def observeAt {q : ℕ} (owners : Fin q → Owner) (target : Owner) (t : LeafRank)
    (a : Fin q) (x : LeafRank) : Observation :=
  observe (decide (owners a = target)) (owners a).val target.val t.1 x

theorem coversObservation_iff {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Owner) (t : LeafRank) (fresh : Fin q → LeafRank) :
    coversObservation digits owners target t.2 (fun a => observeAt owners target t a (fresh a)) ↔
      coversOne digits owners target t fresh := by
  unfold coversObservation coversOne
  refine forall_congr' fun i => exists_congr fun a => ?_
  apply and_congr_right
  intro h
  simp only [observeAt, h, decide_true]
  exact localCoverage_observe digits target.val target.val t (fresh a) i

theorem coversObservation_hit {q : ℕ} {digits : Fin BGS_NK → Codebook.BgsDigits}
    {owners : Fin q → Owner} {target : Owner} {rank : Fin BGS_NK} {seen : Fin q → Observation}
    (h : coversObservation digits owners target rank seen) :
    (observedHits seen).Nonempty := by
  obtain ⟨a, _, hc⟩ := h ⟨5, by decide⟩
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  cases hs : seen a with
  | inl v =>
    obtain ⟨d, k⟩ := v
    cases d with
    | none => simp [hs, Observation.hit]
    | some j =>
      have hj := j.isLt
      simp only [hs, observationCovers] at hc
      omega
  | inr h => simp [hs, observationCovers] at hc

/-- Average the exact remaining experiment over an independent owner law. -/
noncomputable def lawRun {q : ℕ} {target : Owner} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (r : ℕ) (law : OwnerLaw q target) : ℚ :=
  productMean law.mass (fun curr => run digits r (fun a => (curr a).val) (fun _ : Fin 1 => target.val))

theorem lawRun_zero {q : ℕ} {target : Owner} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (law : OwnerLaw q target) : lawRun digits 0 law = 1 := by
  change productMean law.mass (fun _ => 1) = 1
  exact productMean_const _ law.mass_sum 1

/-- For any bound on the continuations from nonempty posterior active sets,
    a covered current layer contributes at most that bound at its next count. -/
theorem conditional_step_le {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (G : ℕ → ℚ) (hG : ∀ (target' : Owner) (law : OwnerLaw q target'),
      law.active.Nonempty → lawRun digits r law ≤ G law.active.card)
    (owners : Fin q → Owner) (target : Owner) (t : LeafRank) :
    productMean (fun _ : Fin q => uniformMass LeafRank)
      (fun xs => if coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t)
        then run digits r (fun a => child (owners a).val (xs a)) (fun _ : Fin 1 => child target.val t)
        else 0) ≤
    productMean (fun _ : Fin q => uniformMass LeafRank)
      (fun xs => if coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t)
        then G (Finset.univ.filter fun a => nextOwner (owners a) (xs a).1 = nextOwner target t.1).card
        else 0) := by
  classical
  let obs := observeAt owners target t
  let p (_ : Fin q) := uniformMass LeafRank
  let w (a : Fin q) := observationMass (p a) (obs a)
  let c (seen : Fin q → Observation) (a : Fin q) := conditionalMass (p a) (obs a) (seen a)
  let cover (seen : Fin q → Observation) := coversObservation digits owners target t.2 seen
  let L (xs : Fin q → LeafRank) :=
    if coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t)
    then run digits r (fun a => child (owners a).val (xs a)) (fun _ : Fin 1 => child target.val t)
    else 0
  let R (seen : Fin q → Observation) := if cover seen then G (observedHits seen).card else 0
  have hc : ∀ xs, cover (fun a => obs a (xs a)) ↔
      coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t) :=
    fun xs => (coversObservation_iff digits owners target t xs).trans (coversLayer_one digits owners target t xs).symm
  have hn : ∀ xs : Fin q → LeafRank,
      observedHits (fun a => obs a (xs a)) =
        Finset.univ.filter (fun a => nextOwner (owners a) (xs a).1 = nextOwner target t.1) := by
    intro xs
    ext a
    simp only [observedHits, Finset.mem_filter, Finset.mem_univ, true_and, obs, observeAt]
    rw [observe_isHit (decide (owners a = target)) (owners a).val target.val t.1 (xs a)]
    · exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    · intro he
      exact congrArg Fin.val (of_decide_eq_true he)
  have heq : (fun xs : Fin q → LeafRank => R (fun a => obs a (xs a))) =
      fun xs => if coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t)
        then G (Finset.univ.filter fun a => nextOwner (owners a) (xs a).1 = nextOwner target t.1).card else 0 := by
    funext xs
    simp only [R, hc xs, hn xs]
  rw [← heq]
  change productMean p L ≤ productMean p (fun xs => R (fun a => obs a (xs a)))
  rw [productMean_condition p (fun _ => uniformLeafRank_nonneg) obs L, productMean_map p obs R]
  apply productMean_le_on_support (p := w) (fun _ => observationMass_nonneg uniformLeafRank_nonneg _)
  intro seen hs
  have hnC : ∀ a x, 0 ≤ c seen a x := fun _ => conditionalMass_nonneg uniformLeafRank_nonneg _ _
  have hx : ∀ xs : Fin q → LeafRank, (∀ a, 0 < c seen a (xs a)) → (fun a => obs a (xs a)) = seen := by
    intro xs hxs
    funext a
    by_contra he
    have hh := hxs a
    simp only [c, conditionalMass, if_neg he, lt_irrefl] at hh
  have hr : ∀ a, decide (owners a = target) = true → owners a = target := fun a => of_decide_eq_true
  let law := posteriorLaw (fun a => decide (owners a = target)) owners target t.1 seen hr hs
  by_cases hv : cover seen
  · have hpos : law.active.Nonempty := coversObservation_hit hv
    have hpost : productMean (c seen) L =
        productMean (c seen) (fun xs => run digits r
          (fun a => (nextOwner (owners a) (xs a).1).val) (fun _ : Fin 1 => (nextOwner target t.1).val)) := by
      apply productMean_eq_on_support hnC
      intro xs hxs
      have hh := (hc xs).mp (hx xs hxs ▸ hv)
      simp [L, hh, nextOwner, child]
    rw [hpost, productMean_map_on (c seen) hnC (fun a x => nextOwner (owners a) x.1)
      (fun ys => run digits r (fun a => (ys a).val) (fun _ : Fin 1 => (nextOwner target t.1).val))]
    change lawRun digits r law ≤ R seen
    simp only [R, hv, ↓reduceIte]
    exact hG _ law hpos
  · have hzero : productMean (c seen) L = productMean (c seen) (fun _ => 0) := by
      apply productMean_eq_on_support hnC
      intro xs hxs
      have hh : ¬ coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t) :=
        fun hc' => hv (hx xs hxs ▸ (hc xs).mpr hc')
      simp [L, hh]
    rw [hzero]
    simp [productMean, R, hv]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
