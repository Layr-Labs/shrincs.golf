import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairInitialV5
import ShrincsGolfCandidate.Fable.T1.PairContinuationV5
import ShrincsGolfCandidate.Fable.T1.PairTagMixtureV5

/-! Initial-owner averaging for the V5 pair recurrence. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ TransitionAverage
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Fable.T1.PairDP.V5
open scoped BigOperators

noncomputable def initialContinuation {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (targets : Fin 2 → Fin 16) (law : PairOwnerLaw q (fun i => pairInitialOwner (targets i))
      (if targets 0 = targets 1 then 1 / 5 else 3 / 14)) : ℚ :=
  productMean law.mass (fun owners => run digits 9 (fun a => (owners a).val) (fun i => (targets i).val))

def countInitial {q : ℕ} (seen : Fin q → Option Bool) (b : Bool) : ℕ :=
  ∑ a, if seen a = some b then 1 else 0

private theorem initial_pair_target_average_le (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (g : ℕ → ℚ) (hg : Monotone g)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (targets : Fin 2 → Fin 16)
    (hBound : ∀ (seen : Fin q → Option Bool)
      (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16))
        (observeInitialPair (targets 0) (targets 1)) (seen a)),
      initialContinuation digits targets (pairInitialLaw targets seen hseen) ≤
        if targets 0 = targets 1 then g (countInitial seen false)
        else f (countInitial seen false) (countInitial seen true)) :
    productMean (fun _ : Fin q => uniformMass (Fin 16))
      (fun priors => run digits 9 (fun a => (priors a).val) (fun i => (targets i).val)) ≤
      if targets 0 = targets 1 then average (1 / 16) q g else pairAverage q (fun _ => 1 / 16) f := by
  classical
  let u := uniformMass (Fin 16)
  have hu (x : Fin 16) : 0 ≤ u x := by unfold u uniformMass; positivity
  let obs := observeInitialPair (targets 0) (targets 1)
  let p (_ : Fin q) := u
  let m (_ : Fin q) := observationMass u obs
  let F (priors : Fin q → Owner) := run digits 9 (fun a => (priors a).val) (fun i => (targets i).val)
  let G (seen : Fin q → Option Bool) := if targets 0 = targets 1 then g (countInitial seen false)
    else f (countInitial seen false) (countInitial seen true)
  change productMean p (fun priors => F (fun a => pairInitialOwner (priors a))) ≤ _
  rw [productMean_condition p (fun _ => hu) (fun _ => obs)]
  have hstep : productMean m (fun seen =>
      productMean (fun a => conditionalMass u obs (seen a))
        (fun priors => F (fun a => pairInitialOwner (priors a)))) ≤ productMean m G := by
    refine productMean_le_on_support (p := m) (fun _ => observationMass_nonneg hu obs) fun seen hs => ?_
    rw [productMean_map_on (fun a => conditionalMass u obs (seen a))
      (fun _ => conditionalMass_nonneg hu obs _) (fun _ => pairInitialOwner) F]
    exact hBound seen hs
  refine hstep.trans ?_
  rw [← productMean_map_on p (fun _ => hu) (fun _ => obs) G]
  by_cases h : targets 0 = targets 1
  · let hit (_ : Fin q) (x : Fin 16) := decide (obs x = some false)
    have hcap (a : Fin q) : (∑ x : Fin 16, if hit a x then p a x else 0) ≤ 1 / 16 := by
      change (∑ x : Fin 16, if decide (obs x = some false) = true then u x else 0) ≤ _
      simp only [decide_eq_true_eq]
      exact (observeInitialPair_leftMass (targets 0) (targets 1)).le
    have hsum : ∀ a, ∑ x, p a x = 1 := fun _ => uniformMass_total
    have hb := independent_hits_le p hit (1 / 16) (fun _ => hu) hsum hcap
      (by norm_num) (by norm_num) g hg 0
    simp only [G, h, ↓reduceIte]
    simpa only [countInitial, hit, decide_eq_true_eq, zero_add, Fintype.card_fin] using hb
  · have hsum : ∀ a, ∑ x, p a x = 1 := fun _ => uniformMass_total
    have hb := observed_pair_le p (fun _ => obs) (fun _ => (1 : ℚ) / 16) (fun _ => hu) hsum
      (fun _ => (observeInitialPair_leftMass (targets 0) (targets 1)).le)
      (fun _ => (observeInitialPair_rightMass (targets 0) (targets 1) h).le)
      (fun _ => by norm_num) f hf₁ hf₂ 0 0
    simp only [G, h, ↓reduceIte]
    simpa only [countInitial, zero_add] using hb

/-- Average the layer-zero continuations over the first-layer prior and
    target owners. Each owner is initially uniform among sixteen choices. -/
theorem initial_pair_average_le (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (g : ℕ → ℚ) (hg : Monotone g)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (hBound : ∀ (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
      (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16))
        (observeInitialPair (targets 0) (targets 1)) (seen a)),
      initialContinuation digits targets (pairInitialLaw targets seen hseen) ≤
        if targets 0 = targets 1 then g (countInitial seen false)
        else f (countInitial seen false) (countInitial seen true)) :
    initialRun q 2 digits ≤ (average (1 / 16) q g + 15 * pairAverage q (fun _ => 1 / 16) f) / 16 := by
  classical
  let u := uniformMass (Fin 16)
  let same := average (1 / 16) q g
  let distinct := pairAverage q (fun _ => 1 / 16) f
  have hu (x : Fin 16) : 0 ≤ u x := by unfold u uniformMass; positivity
  have htarget (targets : Fin 2 → Fin 16) := initial_pair_target_average_le q digits g hg f hf₁ hf₂ targets (hBound targets)
  unfold initialRun
  refine (productMean_mono (fun _ => hu) htarget).trans_eq ?_
  rw [productMean_succ]
  simp_rw [productMean_succ, productMean_zero]
  change (∑ a : Fin 16, u a * ∑ b : Fin 16, u b * (if a = b then same else distinct)) =
    (same + 15 * distinct) / 16
  have hsum (a : Fin 16) : (∑ b, u b * if a = b then same else distinct) =
      (same + 15 * distinct) / 16 := by
    have he (b : Fin 16) : u b * (if a = b then same else distinct) =
        u b * distinct + (if a = b then u b * (same - distinct) else 0) := by
      split_ifs <;> ring
    simp only [he, Finset.sum_add_distrib]
    rw [← Finset.sum_mul]
    simp only [u, uniformMass_total, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [uniformMass, Fintype.card_fin, Nat.cast_ofNat]
    ring
  simp only [hsum, ← Finset.sum_mul, u, uniformMass_total, one_mul]

/-- Average the initial owner tags with the target draw. Distinct owners
    have equal tags in three of the fifteen possible cases. -/
theorem initial_pair_average_tags_le (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (g : ℕ → ℚ) (hg : Monotone g)
    (f : Bool → ℕ → ℕ → ℚ) (hf₁ : ∀ t b, Monotone (fun a => f t a b))
    (hf₂ : ∀ t a, Monotone (f t a))
    (hBound : ∀ (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
      (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16))
        (observeInitialPair (targets 0) (targets 1)) (seen a)),
      initialContinuation digits targets (pairInitialLaw targets seen hseen) ≤
        if targets 0 = targets 1 then g (countInitial seen false)
        else f (decide (OwnerTransition.tag (targets 0).val = OwnerTransition.tag (targets 1).val))
          (countInitial seen false) (countInitial seen true)) :
    initialRun q 2 digits ≤
      (average (1 / 16) q g + 3 * pairAverage q (fun _ => 1 / 16) (f true) +
        12 * pairAverage q (fun _ => 1 / 16) (f false)) / 16 := by
  classical
  let u := uniformMass (Fin 16)
  let same := average (1 / 16) q g
  let pair (t : Bool) := pairAverage q (fun _ => 1 / 16) (f t)
  let aligned (a b : Fin 16) := OwnerTransition.tag a.val = OwnerTransition.tag b.val
  have hu (x : Fin 16) : 0 ≤ u x := by unfold u uniformMass; positivity
  have htarget (targets : Fin 2 → Fin 16) :=
    initial_pair_target_average_le q digits g hg (f (decide (aligned (targets 0) (targets 1))))
      (hf₁ _) (hf₂ _) targets (hBound targets)
  unfold initialRun
  refine (productMean_mono (fun _ => hu) htarget).trans_eq ?_
  rw [productMean_succ]
  simp_rw [productMean_succ, productMean_zero]
  change (∑ a : Fin 16, u a * ∑ b : Fin 16, u b * (if a = b then same else pair (decide (aligned a b)))) =
    (same + 3 * pair true + 12 * pair false) / 16
  have hsum (a : Fin 16) : (∑ b, u b * (if a = b then same else pair (decide (aligned a b)))) =
      (same + 3 * pair true + 12 * pair false) / 16 := by
    let M := (OwnerTransition.initialMiss a).filter (fun b => OwnerTransition.tag b.val = OwnerTransition.tag a.val)
    have hm (b : Fin 16) : b ∈ M ↔ a ≠ b ∧ aligned a b := by
      simp [M, OwnerTransition.initialMiss, aligned, eq_comm, and_comm]
    have he (b : Fin 16) : u b * (if a = b then same else pair (decide (aligned a b))) =
        u b * pair false + (if a = b then u b * (same - pair false) else 0) +
          (if b ∈ M then u b * (pair true - pair false) else 0) := by
      by_cases h : a = b
      · have hb : b ∉ M := fun hb => ((hm b).mp hb).1 h
        simp only [if_pos h, if_neg hb]
        ring
      · by_cases ht : aligned a b
        · have hb : b ∈ M := (hm b).mpr ⟨h, ht⟩
          simp only [if_neg h, if_pos hb, ht, decide_true]
          ring
        · have hb : b ∉ M := fun hz => ht ((hm b).mp hz).2
          simp only [if_neg h, if_neg hb, ht, decide_false, add_zero]
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, u, uniformMass_total, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hM : Finset.univ.filter (· ∈ M) = M := by ext b; simp
    rw [← Finset.sum_filter, hM]
    simp only [uniformMass, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, M, OwnerTransition.card_initialMiss_tag]
    ring
  simp only [hsum, ← Finset.sum_mul, u, uniformMass_total, one_mul]

theorem fromInitialOwners_bounds (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (V : Values) (hSingle : Monotone (value1 V.single))
    (hLeft : ∀ b, Monotone (fun a => value2 (V.atHot 0) a b))
    (hRight : ∀ a, Monotone (value2 (V.atHot 0) a))
    (hBound : ∀ (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
      (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16))
        (observeInitialPair (targets 0) (targets 1)) (seen a)),
      initialContinuation digits targets (pairInitialLaw targets seen hseen) ≤
        if targets 0 = targets 1 then (value1 V.single (countInitial seen false) : ℚ) / scale
        else (value2 (V.atHot 0) (countInitial seen false) (countInitial seen true) : ℚ) / scale) :
    initialRun q 2 digits ≤ (fromInitialOwners q V : ℚ) / scale := by
  let g (a : ℕ) := (value1 V.single a : ℚ) / scale
  let f (a b : ℕ) := (value2 (V.atHot 0) a b : ℚ) / scale
  have hG : Monotone g := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast hSingle h) (by positivity)
  have hF₁ (b : ℕ) : Monotone (fun a => f a b) := fun _ _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast hLeft b h) (by positivity)
  have hF₂ (a : ℕ) : Monotone (f a) := fun _ _ h =>
    div_le_div_of_nonneg_right (by exact_mod_cast hRight a h) (by positivity)
  refine (initial_pair_average_le q digits g hG f hF₁ hF₂ hBound).trans ?_
  let a := value1 (iter (addSingle 16) q V.single) 0
  let b := value2 (iter (addPair 16) q (V.atHot 0)) 0 0
  have ha : average (1 / 16) q g ≤ (a : ℚ) / scale := by
    simpa only [g, a, zero_add, Nat.cast_ofNat] using iter_addSingle_bounds 16 q (by decide) V.single 0
  have hb : pairAverage q (fun _ => 1 / 16) f ≤ (b : ℚ) / scale := by
    simpa only [f, b, zero_add, Nat.cast_ofNat] using iter_addPair_bounds 16 (by decide) q (V.atHot 0) 0 0
  calc
    _ ≤ ((a : ℚ) / scale + 15 * ((b : ℚ) / scale)) / 16 := by
      gcongr
    _ = (1 / 16 : ℚ) * ((a : ℚ) / scale) + (1 - 1 / 16) * ((b : ℚ) / scale) := by ring
    _ ≤ _ := mixture_bounds 16 a b (by decide)

theorem average_mono_range {p : ℚ} (hp : 0 ≤ p) (h₁ : p ≤ 1) (n : ℕ)
    {f g : ℕ → ℚ} (h : ∀ a ≤ n, f a ≤ g a) : average p n f ≤ average p n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    simp only [average]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun a ha => h a (by omega))) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left (ih (fun a ha => h (a + 1) (by omega))) hp)

/-- Initialise the evaluator from separate bounds for aligned and
    unaligned source tags at distinct initial owners. -/
theorem fromInitialOwners_tags_bounds_of_support (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (V : Values) (g : ℕ → ℚ) (hg : Monotone g)
    (hSingle : ∀ a ≤ q, g a ≤ (value1 V.single a : ℚ) / scale)
    (f : Bool → ℕ → ℕ → ℚ) (hf₁ : ∀ t b, Monotone (fun a => f t a b))
    (hf₂ : ∀ t a, Monotone (f t a))
    (hMerge : ∀ a b, a + b ≤ q → (1 / 5 : ℚ) * f true a b + (4 / 5 : ℚ) * f false a b ≤
      (value2 (V.atHot 0) a b : ℚ) / scale)
    (hBound : ∀ (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
      (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16))
        (observeInitialPair (targets 0) (targets 1)) (seen a)),
      initialContinuation digits targets (pairInitialLaw targets seen hseen) ≤
        if targets 0 = targets 1 then g (countInitial seen false)
        else f (decide (OwnerTransition.tag (targets 0).val = OwnerTransition.tag (targets 1).val))
          (countInitial seen false) (countInitial seen true)) :
    initialRun q 2 digits ≤ (fromInitialOwners q V : ℚ) / scale := by
  let F (a b : ℕ) := (value2 (V.atHot 0) a b : ℚ) / scale
  let p (_ : Fin q) := (1 : ℚ) / 16
  have hStart := initial_pair_average_tags_le q digits g hg f hf₁ hf₂ hBound
  have hPair : (1 / 5 : ℚ) * pairAverage q p (f true) + (4 / 5 : ℚ) * pairAverage q p (f false) ≤
      pairAverage q p F := by
    rw [← pairAverage_linear]
    exact pairAverage_mono_triangle p (fun _ => by norm_num [p]) hMerge
  let a := value1 (iter (addSingle 16) q V.single) 0
  let b := value2 (iter (addPair 16) q (V.atHot 0)) 0 0
  have ha : average (1 / 16) q g ≤ (a : ℚ) / scale := by
    refine (average_mono_range (by norm_num) (by norm_num) q hSingle).trans ?_
    simpa only [a, zero_add, Nat.cast_ofNat] using iter_addSingle_bounds 16 q (by decide) V.single 0
  have hb : pairAverage q p F ≤ (b : ℚ) / scale := by
    simpa only [p, F, b, zero_add, Nat.cast_ofNat] using iter_addPair_bounds 16 (by decide) q (V.atHot 0) 0 0
  refine hStart.trans ?_
  calc
    _ = (1 / 16 : ℚ) * average (1 / 16) q g + (1 - 1 / 16) *
        ((1 / 5 : ℚ) * pairAverage q p (f true) + (4 / 5 : ℚ) * pairAverage q p (f false)) := by
      unfold p
      ring
    _ ≤ (1 / 16 : ℚ) * ((a : ℚ) / scale) + (1 - 1 / 16) * ((b : ℚ) / scale) := by
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left (hPair.trans hb) (by norm_num))
    _ ≤ _ := mixture_bounds 16 a b (by decide)

/-- Initialise the evaluator from separate bounds for aligned and
    unaligned source tags at distinct initial owners. -/
theorem fromInitialOwners_tags_bounds (q : ℕ) (digits : Fin BGS_NK → Codebook.BgsDigits)
    (V : Values) (hSingle : Monotone (value1 V.single))
    (f : Bool → ℕ → ℕ → ℚ) (hf₁ : ∀ t b, Monotone (fun a => f t a b))
    (hf₂ : ∀ t a, Monotone (f t a))
    (hMerge : ∀ a b, (1 / 5 : ℚ) * f true a b + (4 / 5 : ℚ) * f false a b ≤
      (value2 (V.atHot 0) a b : ℚ) / scale)
    (hBound : ∀ (targets : Fin 2 → Fin 16) (seen : Fin q → Option Bool)
      (hseen : ∀ a, 0 < observationMass (uniformMass (Fin 16))
        (observeInitialPair (targets 0) (targets 1)) (seen a)),
      initialContinuation digits targets (pairInitialLaw targets seen hseen) ≤
        if targets 0 = targets 1 then (value1 V.single (countInitial seen false) : ℚ) / scale
        else f (decide (OwnerTransition.tag (targets 0).val = OwnerTransition.tag (targets 1).val))
          (countInitial seen false) (countInitial seen true)) :
    initialRun q 2 digits ≤ (fromInitialOwners q V : ℚ) / scale := by
  let g (a : ℕ) := (value1 V.single a : ℚ) / scale
  have hg : Monotone g := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast hSingle h) (by positivity)
  exact fromInitialOwners_tags_bounds_of_support q digits V g hg (fun _ _ => le_rfl) f hf₁ hf₂
    (fun a b _ => hMerge a b) hBound

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
