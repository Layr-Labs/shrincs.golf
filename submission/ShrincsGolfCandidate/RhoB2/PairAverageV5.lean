import ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage

/-! Dominance for independent entries into two distinct target owners. -/

namespace ShrincsGolfCandidate.RhoB2.DeBruijn

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage
open scoped BigOperators

/-- Each slot enters either owner with the given marginal, or enters neither. -/
def pairAverage : (n : ℕ) → (Fin n → ℚ) → (ℕ → ℕ → ℚ) → ℚ
  | 0, _, f => f 0 0
  | n + 1, p, f =>
    let tail := fun i : Fin n => p i.succ
    (1 - 2 * p 0) * pairAverage n tail f +
      p 0 * pairAverage n tail (fun a b => f (a + 1) b) +
      p 0 * pairAverage n tail (fun a b => f a (b + 1))

theorem pairAverage_const (n : ℕ) (p : Fin n → ℚ) (c : ℚ) : pairAverage n p (fun _ _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairAverage, ih]
    ring

theorem pairAverage_mono {n : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2)
    {f g : ℕ → ℕ → ℚ} (h : ∀ a b, f a b ≤ g a b) :
    pairAverage n p f ≤ pairAverage n p g := by
  induction n generalizing f g with
  | zero => exact h 0 0
  | succ n ih =>
    simp only [pairAverage]
    have h0 := mul_le_mul_of_nonneg_left (ih _ (fun i => hp i.succ) h)
      (by linarith [(hp 0).2] : 0 ≤ 1 - 2 * p 0)
    have h1 := mul_le_mul_of_nonneg_left (ih _ (fun i => hp i.succ) (fun a b => h (a + 1) b)) (hp 0).1
    have h2 := mul_le_mul_of_nonneg_left (ih _ (fun i => hp i.succ) (fun a b => h a (b + 1))) (hp 0).1
    exact add_le_add (add_le_add h0 h1) h2

theorem pairAverage_linear {n : ℕ} (p : Fin n → ℚ) (c d : ℚ) (f g : ℕ → ℕ → ℚ) :
    pairAverage n p (fun a b => c * f a b + d * g a b) = c * pairAverage n p f + d * pairAverage n p g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pairAverage, ih]
    ring

/-- Mutually exclusive hits from `n` priors only use continuation
    entries whose two counts sum to at most `n`. -/
theorem pairAverage_mono_triangle {n : ℕ} (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2)
    {f g : ℕ → ℕ → ℚ} (h : ∀ a b, a + b ≤ n → f a b ≤ g a b) :
    pairAverage n p f ≤ pairAverage n p g := by
  induction n generalizing f g with
  | zero => exact h 0 0 (by decide)
  | succ n ih =>
    simp only [pairAverage]
    have h0 := mul_le_mul_of_nonneg_left (ih _ (fun i => hp i.succ) (fun a b hab => h a b (by omega)))
      (by linarith [(hp 0).2] : 0 ≤ 1 - 2 * p 0)
    have h1 := mul_le_mul_of_nonneg_left (ih _ (fun i => hp i.succ) (fun a b hab => h (a + 1) b (by omega))) (hp 0).1
    have h2 := mul_le_mul_of_nonneg_left (ih _ (fun i => hp i.succ) (fun a b hab => h a (b + 1) (by omega))) (hp 0).1
    exact add_le_add (add_le_add h0 h1) h2

theorem pairAverage_marginal_mono (p p' : ℚ) (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1 / 2)
    (n : ℕ) (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a)) :
    pairAverage n (fun _ => p) f ≤ pairAverage n (fun _ => p') f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    let F (a b : ℕ) := pairAverage n (fun _ => p') (fun x y => f (x + a) (y + b))
    have h₀ := mul_le_mul_of_nonneg_left (ih f hf₁ hf₂) (by linarith : 0 ≤ 1 - 2 * p)
    have h₁ := mul_le_mul_of_nonneg_left
      (ih (fun a b => f (a + 1) b) (fun b _ _ h => hf₁ b (by omega)) (fun a => hf₂ (a + 1))) hp
    have h₂ := mul_le_mul_of_nonneg_left
      (ih (fun a b => f a (b + 1)) (fun b => hf₁ (b + 1)) (fun a _ _ h => hf₂ a (by omega))) hp
    have hm₁ : F 0 0 ≤ F 1 0 := pairAverage_mono _ (fun _ => ⟨le_trans hp hpp, hp'⟩)
      (fun a b => hf₁ (b + 0) (by omega))
    have hm₂ : F 0 0 ≤ F 0 1 := pairAverage_mono _ (fun _ => ⟨le_trans hp hpp, hp'⟩)
      (fun a b => hf₂ (a + 0) (by omega))
    calc
      _ ≤ (1 - 2 * p) * F 0 0 + p * F 1 0 + p * F 0 1 := by
        simpa only [pairAverage, F, Nat.add_zero] using add_le_add (add_le_add h₀ h₁) h₂
      _ ≤ (1 - 2 * p') * F 0 0 + p' * F 1 0 + p' * F 0 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr hm₁),
          mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr hm₂)]
      _ = _ := by simp only [F, pairAverage, Nat.add_zero]

/-- A mutually exclusive pair transition is dominated by increasing both
    marginals to a common bound. The bound may differ between priors. -/
theorem independent_pair_le (n : ℕ) (left right upper : Fin n → ℚ)
    (hl : ∀ i, 0 ≤ left i ∧ left i ≤ upper i)
    (hr : ∀ i, 0 ≤ right i ∧ right i ≤ upper i) (hu : ∀ i, upper i ≤ 1 / 2)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    productMean (fun i (hit : Option Bool) => match hit with
        | none => 1 - left i - right i
        | some false => left i
        | some true => right i)
      (fun hits => f (a₀ + ∑ i, if hits i = some false then 1 else 0)
        (b₀ + ∑ i, if hits i = some true then 1 else 0)) ≤
      pairAverage n upper (fun a b => f (a₀ + a) (b₀ + b)) := by
  induction n generalizing a₀ b₀ with
  | zero => simp [productMean_zero, pairAverage]
  | succ n ih =>
    rw [productMean_succ]
    have hcnt (x : Option Bool) (xs : Fin n → Option Bool) (bit : Bool) :
        (∑ i : Fin (n + 1), if (Fin.cons x xs : Fin (n + 1) → Option Bool) i = some bit then (1 : ℕ) else 0) =
          (if x = some bit then 1 else 0) + ∑ i, if xs i = some bit then 1 else 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hcnt, ← Nat.add_assoc]
    simp only [Fintype.sum_option, Fintype.sum_bool, reduceCtorEq, Option.some.injEq,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    let U (a b : ℕ) := pairAverage n (fun i => upper i.succ) (fun x y => f (a + x) (b + y))
    have ih0 : _ ≤ U a₀ b₀ :=
      ih (fun i => left i.succ) (fun i => right i.succ) (fun i => upper i.succ)
        (fun i => hl i.succ) (fun i => hr i.succ) (fun i => hu i.succ) a₀ b₀
    have ih1 : _ ≤ U (a₀ + 1) b₀ :=
      ih (fun i => left i.succ) (fun i => right i.succ) (fun i => upper i.succ)
        (fun i => hl i.succ) (fun i => hr i.succ) (fun i => hu i.succ) (a₀ + 1) b₀
    have ih2 : _ ≤ U a₀ (b₀ + 1) :=
      ih (fun i => left i.succ) (fun i => right i.succ) (fun i => upper i.succ)
        (fun i => hl i.succ) (fun i => hr i.succ) (fun i => hu i.succ) a₀ (b₀ + 1)
    have hzero : (0 : ℚ) ≤ 1 - left 0 - right 0 := by linarith [(hl 0).2, (hr 0).2, hu 0]
    have h1 : U a₀ b₀ ≤ U (a₀ + 1) b₀ :=
      pairAverage_mono _ (fun i => ⟨le_trans (hl i.succ).1 (hl i.succ).2, hu i.succ⟩)
        (fun x y => hf₁ (b₀ + y) (by omega))
    have h2 : U a₀ b₀ ≤ U a₀ (b₀ + 1) :=
      pairAverage_mono _ (fun i => ⟨le_trans (hl i.succ).1 (hl i.succ).2, hu i.succ⟩)
        (fun x y => hf₂ (a₀ + x) (by omega))
    have hstep : pairAverage (n + 1) upper (fun a b => f (a₀ + a) (b₀ + b)) =
        (1 - 2 * upper 0) * U a₀ b₀ + upper 0 * U (a₀ + 1) b₀ + upper 0 * U a₀ (b₀ + 1) := by
      simp only [pairAverage, U]
      rw [show (fun x y => f (a₀ + (x + 1)) (b₀ + y)) =
            (fun x y => f (a₀ + 1 + x) (b₀ + y)) from funext fun _ => funext fun _ => congrArg (fun z => f z _) (by omega),
          show (fun x y => f (a₀ + x) (b₀ + (y + 1))) =
            (fun x y => f (a₀ + x) (b₀ + 1 + y)) from funext fun _ => funext fun _ => congrArg (f _) (by omega)]
    rw [hstep]
    have hcomp := add_le_add (mul_le_mul_of_nonneg_left ih0 hzero)
      (add_le_add (mul_le_mul_of_nonneg_left ih2 (hr 0).1) (mul_le_mul_of_nonneg_left ih1 (hl 0).1))
    refine hcomp.trans ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr (hl 0).2) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr (hr 0).2) (sub_nonneg.mpr h2)]

/-- Apply pair dominance to independent samples with three possible observed outcomes. -/
theorem observed_pair_le {α : Type*} [Fintype α] {n : ℕ}
    (p : Fin n → α → ℚ) (obs : Fin n → α → Option Bool) (upper : Fin n → ℚ)
    (hp : ∀ i x, 0 ≤ p i x) (hTotal : ∀ i, ∑ x, p i x = 1)
    (hLeft : ∀ i, observationMass (p i) (obs i) (some false) ≤ upper i)
    (hRight : ∀ i, observationMass (p i) (obs i) (some true) ≤ upper i)
    (hu : ∀ i, upper i ≤ 1 / 2)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    productMean p
      (fun x => f (a₀ + ∑ i, if obs i (x i) = some false then 1 else 0)
        (b₀ + ∑ i, if obs i (x i) = some true then 1 else 0)) ≤
      pairAverage n upper (fun a b => f (a₀ + a) (b₀ + b)) := by
  let w (i : Fin n) := observationMass (p i) (obs i)
  let l (i : Fin n) := w i (some false)
  let r (i : Fin n) := w i (some true)
  let F (hits : Fin n → Option Bool) :=
    f (a₀ + ∑ i, if hits i = some false then 1 else 0)
      (b₀ + ∑ i, if hits i = some true then 1 else 0)
  change productMean p (fun x => F (fun i => obs i (x i))) ≤ _
  rw [productMean_map_on p hp obs F]
  have hw (i : Fin n) (b : Option Bool) : w i b = match b with
      | none => 1 - l i - r i
      | some false => l i
      | some true => r i := by
    rcases b with _ | b
    · have h := (observationMass_sum (p i) (obs i)).trans (hTotal i)
      simp only [Fintype.sum_option, Fintype.sum_bool] at h
      change w i none + _ = 1 at h
      change w i none = 1 - l i - r i
      linarith
    · cases b <;> rfl
  change productMean w F ≤ _
  rw [show w = (fun i b => match b with
      | none => 1 - l i - r i
      | some false => l i
      | some true => r i) from funext fun i => funext (hw i)]
  exact independent_pair_le n l r upper
    (fun i => ⟨observationMass_nonneg (hp i) (obs i) _, hLeft i⟩)
    (fun i => ⟨observationMass_nonneg (hp i) (obs i) _, hRight i⟩) hu f hf₁ hf₂ a₀ b₀

/-- Use the same entry marginal for every prior in a finite cohort. -/
theorem observed_pair_const_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → α → ℚ) (obs : ι → α → Option Bool) (upper : ℚ)
    (hp : ∀ i x, 0 ≤ p i x) (hTotal : ∀ i, ∑ x, p i x = 1)
    (hLeft : ∀ i, observationMass (p i) (obs i) (some false) ≤ upper)
    (hRight : ∀ i, observationMass (p i) (obs i) (some true) ≤ upper)
    (hu : upper ≤ 1 / 2)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    productMean p
      (fun x => f (a₀ + ∑ i, if obs i (x i) = some false then 1 else 0)
        (b₀ + ∑ i, if obs i (x i) = some true then 1 else 0)) ≤
      pairAverage (Fintype.card ι) (fun _ => upper) (fun a b => f (a₀ + a) (b₀ + b)) := by
  let e := Fintype.equivFin ι
  rw [productMean_index e p]
  have hcount (y : Fin (Fintype.card ι) → α) (b : Bool) :
      (∑ i, if obs i (y (e i)) = some b then (1 : ℕ) else 0) =
        ∑ j : Fin (Fintype.card ι), if obs (e.symm j) (y j) = some b then (1 : ℕ) else 0 :=
    Fintype.sum_equiv e _ _ fun i => by simp
  simp only [hcount]
  exact observed_pair_le (fun i => p (e.symm i)) (fun i => obs (e.symm i)) (fun _ => upper)
    (fun i => hp (e.symm i)) (fun i => hTotal (e.symm i)) (fun i => hLeft (e.symm i)) (fun i => hRight (e.symm i))
    (fun _ => hu) f hf₁ hf₂ a₀ b₀

/-- Average the two mutually exclusive hits in separate hot and cold
    cohorts. The hot count determines how many warm steps the evaluator uses. -/
theorem observed_pair_mixed_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → α → ℚ) (obs : ι → α → Option Bool)
    (isHot : ι → Prop) [DecidablePred isHot] [Fintype {i // isHot i}] [Fintype {i // ¬ isHot i}]
    (hot cold : ℚ) (hHot : 0 ≤ hot ∧ hot ≤ 1 / 2) (hCold : 0 ≤ cold ∧ cold ≤ 1 / 2)
    (hp : ∀ i x, 0 ≤ p i x) (hTotal : ∀ i, ∑ x, p i x = 1)
    (hMarginal : ∀ (i : ι) (bit : Bool),
      observationMass (p i) (obs i) (some bit) ≤ if isHot i then hot else cold)
    (f : ℕ → ℕ → ℚ) (hf₁ : ∀ b, Monotone (fun a => f a b)) (hf₂ : ∀ a, Monotone (f a))
    (a₀ b₀ : ℕ) :
    productMean p
      (fun x => f (a₀ + ∑ i, if obs i (x i) = some false then 1 else 0)
        (b₀ + ∑ i, if obs i (x i) = some true then 1 else 0)) ≤
      pairAverage (Fintype.card {i // isHot i}) (fun _ => hot) (fun a b =>
        pairAverage (Fintype.card {i // ¬ isHot i}) (fun _ => cold) (fun x y => f (a₀ + a + x) (b₀ + b + y))) := by
  let H := {i // isHot i}
  let C := {i // ¬ isHot i}
  let hsum (xs : H → α) (bit : Bool) := ∑ i : H, if obs i.val (xs i) = some bit then (1 : ℕ) else 0
  let csum (ys : C → α) (bit : Bool) := ∑ i : C, if obs i.val (ys i) = some bit then (1 : ℕ) else 0
  let W (a b : ℕ) := pairAverage (Fintype.card C) (fun _ => cold) (fun x y => f (a + x) (b + y))
  have hsumSplit (xs : H → α) (ys : C → α) (bit : Bool) :
      (∑ i, if obs i (if h : isHot i then xs ⟨i, h⟩ else ys ⟨i, h⟩) = some bit then (1 : ℕ) else 0) =
        hsum xs bit + csum ys bit := by
    rw [sum_split isHot]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.property]
    · exact Finset.sum_congr rfl fun i _ => by rw [dif_neg i.property]
  rw [productMean_split isHot]
  simp only [hsumSplit, ← Nat.add_assoc]
  refine (productMean_mono (p := fun i : H => p i.val) (fun i => hp i.val)
    (g := fun xs => W (a₀ + hsum xs false) (b₀ + hsum xs true)) ?_).trans ?_
  · intro xs
    have h := observed_pair_const_le (fun i : C => p i.val) (fun i => obs i.val) cold
      (fun i => hp i.val) (fun i => hTotal i.val)
      (fun i => by simpa only [if_neg i.property] using hMarginal i.val false)
      (fun i => by simpa only [if_neg i.property] using hMarginal i.val true)
      hCold.2 f hf₁ hf₂ (a₀ + hsum xs false) (b₀ + hsum xs true)
    simpa only [Nat.add_assoc, W, hsum, csum] using h
  · have hW₁ (b : ℕ) : Monotone (fun a => W a b) := fun _ _ h =>
      pairAverage_mono _ (fun _ => hCold) (fun _ y => hf₁ (b + y) (Nat.add_le_add_right h _))
    have hW₂ (a : ℕ) : Monotone (W a) := fun _ _ h =>
      pairAverage_mono _ (fun _ => hCold) (fun x _ => hf₂ (a + x) (Nat.add_le_add_right h _))
    exact observed_pair_const_le (fun i : H => p i.val) (fun i => obs i.val) hot
      (fun i => hp i.val) (fun i => hTotal i.val)
      (fun i => by simpa only [if_pos i.property] using hMarginal i.val false)
      (fun i => by simpa only [if_pos i.property] using hMarginal i.val true)
      hHot.2 W hW₁ hW₂ a₀ b₀

end ShrincsGolfCandidate.RhoB2.DeBruijn
