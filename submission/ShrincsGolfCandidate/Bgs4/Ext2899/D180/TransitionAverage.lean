import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Expectations for independent prior entries and the corresponding binomial bound. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage

open scoped BigOperators

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]

/-- Expectation with independent coordinates and the given finite probability masses. -/
noncomputable def productMean (p : ι → α → ℚ) (f : (ι → α) → ℚ) : ℚ :=
  ∑ x : ι → α, (∏ i : ι, p i (x i)) * f x

theorem productMean_zero (p : Fin 0 → α → ℚ) (f : (Fin 0 → α) → ℚ) :
    productMean p f = f Fin.elim0 := by
  classical
  unfold productMean
  rw [Finset.sum_eq_single Fin.elim0]
  · simp
  · intro x _ h
    exact (h (funext fun i => Fin.elim0 i)).elim
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem productMean_succ {n : ℕ} (p : Fin (n + 1) → α → ℚ) (f : (Fin (n + 1) → α) → ℚ) :
    productMean p f =
      ∑ a : α, p 0 a * productMean (fun i => p i.succ) (fun x => f (Fin.cons a x)) := by
  classical
  let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun x => Fin.cons x.1 x.2
      left_inv := fun x => funext (Fin.cases (by simp) (fun i => by simp))
      right_inv := fun x => by simp }
  unfold productMean
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro x
  simp only [Fin.prod_univ_succ, e, Equiv.coe_fn_mk, ← mul_assoc]
  rw [show Fin.cons (x 0) (fun i => x i.succ) = x from e.left_inv x]

theorem productMean_mono {p : ι → α → ℚ} (hp : ∀ i a, 0 ≤ p i a)
    {f g : (ι → α) → ℚ} (h : ∀ a, f a ≤ g a) : productMean p f ≤ productMean p g := by
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (Finset.prod_nonneg fun i _ => hp i (a i))

theorem productMean_scaled (w : ι → ℚ) (p : ι → α → ℚ) (f : (ι → α) → ℚ) :
    productMean (fun i a => w i * p i a) f = (∏ i, w i) * productMean p f := by
  simp only [productMean, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]

theorem productMean_sum (p : ι → α → ℚ) (f : β → (ι → α) → ℚ) :
    productMean p (fun x => ∑ y, f y x) = ∑ y, productMean p (f y) := by
  simp only [productMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem productMean_mul (p : ι → α → ℚ) (f : (ι → α) → ℚ) (c : ℚ) :
    productMean p (fun x => c * f x) = c * productMean p f := by
  simp only [productMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem productMean_comm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : ι → α → ℚ) (w : κ → β → ℚ) (f : (ι → α) → (κ → β) → ℚ) :
    productMean p (fun x => productMean w (f x)) =
      productMean w (fun y => productMean p (fun x => f x y)) := by
  simp only [productMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem productMean_const (p : ι → α → ℚ) (hp : ∀ i, ∑ a, p i a = 1) (c : ℚ) :
    productMean p (fun _ => c) = c := by
  rw [productMean, ← Finset.sum_mul, ← Fintype.prod_sum, show ∏ i, ∑ a, p i a = 1 by simp [hp], one_mul]

private def sumPartition (P : ι → Prop) [DecidablePred P] : ({i // P i} ⊕ {i // ¬ P i}) ≃ ι :=
  { toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun i => if h : P i then .inl ⟨i, h⟩ else .inr ⟨i, h⟩
    left_inv := fun i => by cases i using Sum.rec <;> rename_i a <;> simp [a.2]
    right_inv := fun i => by dsimp only; by_cases h : P i <;> simp [h] }

theorem sum_split {R : Type*} [AddCommMonoid R] (P : ι → Prop) [DecidablePred P]
    [Fintype {i // P i}] [Fintype {i // ¬ P i}] (f : ι → R) :
    (∑ a : ι, f a) = (∑ a : {i // P i}, f a.val) + ∑ a : {i // ¬ P i}, f a.val := by
  have h := Fintype.sum_equiv (sumPartition P) (fun x => f (sumPartition P x)) f (fun _ => rfl)
  rw [← h, Fintype.sum_sum_type]
  rfl

/-- Split the product at a given subset of coordinate indices. -/
theorem productMean_split (P : ι → Prop) [DecidablePred P]
    [Fintype {i // P i}] [Fintype {i // ¬ P i}] (p : ι → α → ℚ) (f : (ι → α) → ℚ) :
    productMean p f =
      productMean (fun i : {i // P i} => p i.val) (fun x =>
        productMean (fun i : {i // ¬ P i} => p i.val) (fun y =>
          f (fun i => if h : P i then x ⟨i, h⟩ else y ⟨i, h⟩))) := by
  classical
  let e : (ι → α) ≃ ({i // P i} → α) × ({i // ¬ P i} → α) :=
    (Equiv.arrowCongr (sumPartition P).symm (Equiv.refl α)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  unfold productMean
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro x
  have hm : (fun i => if h : P i then (e x).1 ⟨i,h⟩ else (e x).2 ⟨i,h⟩) = x := by
    funext i
    by_cases h : P i <;> simp [e, sumPartition, h, Equiv.sumArrowEquivProdArrow]
  rw [hm, ← mul_assoc]
  congr 1
  symm
  calc
    _ = ∏ z : {i // P i} ⊕ {i // ¬ P i}, p (sumPartition P z) (x (sumPartition P z)) := by
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := Fintype.prod_equiv (sumPartition P) _ _ (fun _ => rfl)

/-- Reindex a product expectation along an equivalence of the coordinate types. -/
theorem productMean_index {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (p : ι → α → ℚ) (f : (ι → α) → ℚ) :
    productMean p f = productMean (fun i a => p (e.symm i) a) (fun y => f (fun i => y (e i))) := by
  unfold productMean
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl α))
  intro x
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, e.symm_apply_apply]
  congr 1
  exact Fintype.prod_equiv e _ _ (fun i => by simp)

/-- The mass of a single observation in one coordinate. -/
noncomputable def observationMass [DecidableEq β] (p : α → ℚ) (obs : α → β) (b : β) : ℚ :=
  ∑ x, if obs x = b then p x else 0

/-- Conditional mass of an outcome given its observation. An empty fiber has mass zero. -/
noncomputable def conditionalMass [DecidableEq β] (p : α → ℚ) (obs : α → β) (b : β) (x : α) : ℚ :=
  if obs x = b then p x / observationMass p obs b else 0

theorem observationMass_nonneg [DecidableEq β] {p : α → ℚ} (hp : ∀ x, 0 ≤ p x) (obs : α → β) (b : β) :
    0 ≤ observationMass p obs b := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> first | exact hp _ | exact le_rfl

theorem observationMass_event [DecidableEq β] (p : α → ℚ) (obs : α → β)
    (P : β → Prop) [DecidablePred P] :
    (∑ b, if P b then observationMass p obs b else 0) = ∑ a, if P (obs a) then p a else 0 := by
  have h (b : β) : (if P b then observationMass p obs b else 0) =
      ∑ a, if obs a = b then (if P b then p a else 0) else 0 := by
    by_cases hp : P b <;> simp [hp, observationMass]
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

theorem observationMass_sum [DecidableEq β] (p : α → ℚ) (obs : α → β) :
    ∑ b, observationMass p obs b = ∑ a, p a := by
  simpa only [if_true] using observationMass_event p obs (fun _ => True)

theorem mass_mul_conditional [DecidableEq β] {p : α → ℚ} (hp : ∀ x, 0 ≤ p x)
    (obs : α → β) (b : β) (x : α) :
    observationMass p obs b * conditionalMass p obs b x = if obs x = b then p x else 0 := by
  unfold conditionalMass
  split_ifs with h
  · by_cases hm : observationMass p obs b = 0
    · have hle : (if obs x = b then p x else 0) ≤ observationMass p obs b :=
        Finset.single_le_sum (f := fun a => if obs a = b then p a else 0)
          (fun a _ => by split_ifs <;> first | exact hp _ | exact le_rfl) (Finset.mem_univ _)
      simp only [h, ↓reduceIte, hm] at hle
      simp only [hm, zero_mul, le_antisymm hle (hp x)]
    · rw [mul_div_left_comm, div_self hm, mul_one]
  · exact mul_zero _

theorem conditionalMass_nonneg [DecidableEq β] {p : α → ℚ} (hp : ∀ x, 0 ≤ p x)
    (obs : α → β) (b : β) (x : α) : 0 ≤ conditionalMass p obs b x := by
  unfold conditionalMass
  split_ifs
  · exact div_nonneg (hp x) (observationMass_nonneg hp obs b)
  · exact le_rfl

theorem conditionalMass_sum [DecidableEq β] {p : α → ℚ} (hp : ∀ x, 0 ≤ p x)
    (obs : α → β) (b : β) (hb : 0 < observationMass p obs b) :
    ∑ a, conditionalMass p obs b a = 1 := by
  apply mul_left_cancel₀ hb.ne'
  rw [Finset.mul_sum, mul_one]
  simp_rw [mass_mul_conditional hp]
  rfl

theorem productMean_le_on_support {p : ι → α → ℚ} (hp : ∀ i a, 0 ≤ p i a)
    {f g : (ι → α) → ℚ} (h : ∀ a, (∀ i, 0 < p i (a i)) → f a ≤ g a) : productMean p f ≤ productMean p g := by
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : ∀ i, 0 < p i (a i)
  · exact mul_le_mul_of_nonneg_left (h a ha) (Finset.prod_nonneg fun i _ => hp i (a i))
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hp i (a i))), zero_mul, zero_mul]

theorem productMean_eq_on_support {p : ι → α → ℚ} (hp : ∀ i a, 0 ≤ p i a)
    {f g : (ι → α) → ℚ} (h : ∀ a, (∀ i, 0 < p i (a i)) → f a = g a) : productMean p f = productMean p g :=
  le_antisymm (productMean_le_on_support hp fun a ha => (h a ha).le)
    (productMean_le_on_support hp fun a ha => (h a ha).ge)

theorem productMean_product (p : ι → α → ℚ) (w : ι → β → ℚ) (f : (ι → α × β) → ℚ) :
    productMean p (fun x => productMean w (fun y => f (fun i => (x i, y i)))) =
      productMean (fun i z => p i z.1 * w i z.2) f := by
  unfold productMean
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
  intro x
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Prod.map_fst, Prod.map_snd,
    Function.comp_apply, Finset.prod_mul_distrib, mul_assoc]
  rfl

/-- Conditioning each independent coordinate on its own observation preserves
    the product law, averaged over the vector of observations. -/
theorem productMean_condition [DecidableEq β] (p : ι → α → ℚ) (hp : ∀ i a, 0 ≤ p i a)
    (obs : ι → α → β) (f : (ι → α) → ℚ) :
    productMean p f =
      productMean (fun i => observationMass (p i) (obs i))
        (fun bs => productMean (fun i => conditionalMass (p i) (obs i) (bs i)) f) := by
  classical
  unfold productMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro xs _
  rw [Finset.sum_eq_single (fun i => obs i (xs i))]
  · simp only [← mul_assoc, ← Finset.prod_mul_distrib, mass_mul_conditional (hp _), ↓reduceIte]
  · intro bs _ hb
    obtain ⟨i, hi⟩ : ∃ i, obs i (xs i) ≠ bs i := by
      by_contra h
      push Not at h
      exact hb (funext fun i => (h i).symm)
    have hzero : (∏ j, conditionalMass (p j) (obs j) (bs j) (xs j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [conditionalMass, hi]
    rw [hzero, zero_mul, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem productMean_map_on [DecidableEq β] (p : ι → α → ℚ) (hp : ∀ i a, 0 ≤ p i a)
    (obs : ι → α → β) (f : (ι → β) → ℚ) :
    productMean p (fun x => f (fun i => obs i (x i))) =
      productMean (fun i => observationMass (p i) (obs i)) f := by
  rw [productMean_condition p hp obs]
  apply productMean_eq_on_support (fun i => observationMass_nonneg (hp i) (obs i))
  intro y hy
  have he : productMean (fun i => conditionalMass (p i) (obs i) (y i)) (fun x => f (fun i => obs i (x i))) =
      productMean (fun i => conditionalMass (p i) (obs i) (y i)) (fun _ => f y) := by
    apply productMean_eq_on_support (fun i => conditionalMass_nonneg (hp i) (obs i) (y i))
    intro x hx
    congr 1
    funext i
    by_contra hn
    have := hx i
    simp [conditionalMass, hn] at this
  rw [he, productMean_const _ (fun i => conditionalMass_sum (hp i) (obs i) (y i) (hy i))]

/-- Push each independent coordinate through its own observation map. -/
theorem productMean_map [DecidableEq β] {n : ℕ} (p : Fin n → α → ℚ)
    (obs : Fin n → α → β) (f : (Fin n → β) → ℚ) :
    productMean p (fun x => f fun i => obs i (x i)) =
      productMean (fun i b => ∑ a : α, if obs i a = b then p i a else 0) f := by
  classical
  induction n with
  | zero =>
    rw [productMean_zero, productMean_zero]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [productMean_succ, productMean_succ]
    have hcons : ∀ (a : α) (x : Fin n → α),
        (fun i => obs i ((Fin.cons a x : Fin (n + 1) → α) i)) =
          Fin.cons (obs 0 a) (fun i => obs i.succ (x i)) := by
      intro a x
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    let F (b : β) := productMean (fun i b' => ∑ a, if obs i.succ a = b' then p i.succ a else 0)
      (fun x => f (Fin.cons b x))
    trans ∑ a, p 0 a * F (obs 0 a)
    · apply Finset.sum_congr rfl
      intro a _
      refine congrArg (p 0 a * ·) ?_
      simp only [F]
      have heq : (fun x : Fin n → α => f (fun i => obs i ((Fin.cons a x : Fin (n + 1) → α) i))) =
          fun x => f (Fin.cons (obs 0 a) (fun i => obs i.succ (x i))) :=
        funext fun x => congrArg f (hcons a x)
      rw [heq]
      exact ih (fun i => p i.succ) (fun i => obs i.succ) (fun x => f (Fin.cons (obs 0 a) x))
    · change (∑ a, p 0 a * F (obs 0 a)) = ∑ b, (∑ a, if obs 0 a = b then p 0 a else 0) * F b
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]

/-- The expected value of a monotone function of the number of successes can
    only increase when independent Bernoulli parameters are replaced by a
    common upper bound. -/
theorem independent_count_le (n : ℕ) (ps : Fin n → ℚ) (b : ℚ)
    (hps : ∀ i, 0 ≤ ps i ∧ ps i ≤ b) (hb : b ≤ 1) (hb0 : 0 ≤ b)
    (f : ℕ → ℚ) (hf : Monotone f) (offset : ℕ) :
    productMean (fun i (hit : Bool) => if hit then ps i else 1 - ps i)
        (fun hits => f (offset + ∑ i, if hits i then 1 else 0)) ≤
      Occ.average b n (fun v => f (offset + v)) := by
  induction n generalizing f offset with
  | zero => simp [productMean_zero, Occ.average]
  | succ n ih =>
    rw [productMean_succ]
    have hcount : ∀ (hit : Bool) (x : Fin n → Bool),
        (∑ i : Fin (n + 1), if (Fin.cons hit x : Fin (n + 1) → Bool) i then (1 : ℕ) else 0) =
          (if hit then 1 else 0) + ∑ i, if x i then 1 else 0 := by
      intros
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [hcount, ← Nat.add_assoc]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hm := Occ.average_mono hb0 hb n (f := fun v => f (offset + v))
      (g := fun v => f (offset + 1 + v)) (fun v => hf (by omega))
    have ih0 := ih (fun i => ps i.succ) (fun i => hps i.succ) f hf offset
    have ih1 := ih (fun i => ps i.succ) (fun i => hps i.succ) f hf (offset + 1)
    have h0 := mul_le_mul_of_nonneg_left ih0 (sub_nonneg.mpr ((hps 0).2.trans hb))
    have h1 := mul_le_mul_of_nonneg_left ih1 (hps 0).1
    change _ ≤ (1-b) * Occ.average b n (fun v => f (offset + v)) +
      b * Occ.average b n (fun v => f (offset + (v + 1)))
    calc
      _ ≤ ps 0 * Occ.average b n (fun v => f (offset + 1 + v)) +
          (1 - ps 0) * Occ.average b n (fun v => f (offset + v)) := add_le_add h1 h0
      _ ≤ (1-b) * Occ.average b n (fun v => f (offset + v)) +
          b * Occ.average b n (fun v => f (offset + (v+1))) := by
        have he : (fun v => f (offset + 1 + v)) = (fun v => f (offset + (v + 1))) :=
          funext fun v => congrArg f (by omega)
        rw [he] at hm ⊢
        nlinarith [mul_nonneg (sub_nonneg.mpr (hps 0).2) (sub_nonneg.mpr hm)]

theorem independent_hits_le (p : ι → α → ℚ) (hit : ι → α → Bool) (b : ℚ)
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hHit : ∀ i, (∑ a, if hit i a then p i a else 0) ≤ b)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (f : ℕ → ℚ) (hf : Monotone f) (offset : ℕ) :
    productMean p (fun x => f (offset + ∑ i, if hit i (x i) then 1 else 0)) ≤
      Occ.average b (Fintype.card ι) (fun v => f (offset + v)) := by
  let e := Fintype.equivFin ι
  rw [productMean_index e p]
  have hcount (y : Fin (Fintype.card ι) → α) :
      (∑ i, if hit i (y (e i)) then (1 : ℕ) else 0) =
        ∑ j : Fin (Fintype.card ι), if hit (e.symm j) (y j) then (1 : ℕ) else 0 :=
    Fintype.sum_equiv e _ _ fun i => by simp
  simp_rw [hcount]
  rw [productMean_map (fun j => p (e.symm j)) (fun j => hit (e.symm j))
    (fun hs => f (offset + ∑ j, if hs j then 1 else 0))]
  let ps (j : Fin (Fintype.card ι)) := observationMass (p (e.symm j)) (hit (e.symm j)) true
  have hObs (j : Fin (Fintype.card ι)) (a : Bool) :
      (∑ x : α, if hit (e.symm j) x = a then p (e.symm j) x else 0) =
        if a then ps j else 1 - ps j := by
    change observationMass (p (e.symm j)) (hit (e.symm j)) a = _
    cases a with
    | true => rfl
    | false =>
      have h := observationMass_sum (p (e.symm j)) (hit (e.symm j))
      rw [Fintype.sum_bool, hp1] at h
      change observationMass (p (e.symm j)) (hit (e.symm j)) false = 1 - ps j
      unfold ps
      linarith
  simp_rw [hObs]
  exact independent_count_le _ ps b
    (fun j => ⟨observationMass_nonneg (hp0 _) _ _, hHit (e.symm j)⟩) hb1 hb0 f hf offset

/-- Bound a hit count with different probabilities in two independent
    subsets of priors. -/
theorem independent_hits_mixed_le (p : ι → α → ℚ) (hit : ι → α → Bool)
    (isHot : ι → Prop) [DecidablePred isHot] [Fintype {i // isHot i}] [Fintype {i // ¬ isHot i}]
    (hot cold : ℚ) (hHot : 0 ≤ hot ∧ hot ≤ 1) (hCold : 0 ≤ cold ∧ cold ≤ 1)
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hHit : ∀ i, (∑ a, if hit i a then p i a else 0) ≤ if isHot i then hot else cold)
    (f : ℕ → ℚ) (hf : Monotone f) (offset : ℕ) :
    productMean p (fun x => f (offset + ∑ i, if hit i (x i) then 1 else 0)) ≤
      Occ.average hot (Fintype.card {i // isHot i}) (fun a =>
        Occ.average cold (Fintype.card {i // ¬ isHot i}) (fun b => f (offset + a + b))) := by
  let H := {i // isHot i}
  let C := {i // ¬ isHot i}
  let hsum (xs : H → α) := ∑ i : H, if hit i.val (xs i) then (1 : ℕ) else 0
  let csum (ys : C → α) := ∑ i : C, if hit i.val (ys i) then (1 : ℕ) else 0
  let F (a : ℕ) := Occ.average cold (Fintype.card C) (fun b => f (a + b))
  have hcnt (xs : H → α) (ys : C → α) :
      (∑ i, if hit i (if h : isHot i then xs ⟨i, h⟩ else ys ⟨i, h⟩) then (1 : ℕ) else 0) =
        hsum xs + csum ys := by
    rw [sum_split isHot]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.property]
    · exact Finset.sum_congr rfl fun i _ => by rw [dif_neg i.property]
  rw [productMean_split isHot]
  simp only [hcnt, ← Nat.add_assoc]
  refine (productMean_mono (p := fun i : H => p i.val) (fun i => hp0 i.val)
    (g := fun xs => F (offset + hsum xs)) ?_).trans ?_
  · intro xs
    exact independent_hits_le (fun i : C => p i.val) (fun i => hit i.val) cold
      (fun i => hp0 i.val) (fun i => hp1 i.val)
      (fun i => by simpa only [if_neg i.property] using hHit i.val) hCold.1 hCold.2 f hf (offset + hsum xs)
  · have hF : Monotone F := fun _ _ h =>
      Occ.average_mono hCold.1 hCold.2 _ (fun b => hf (Nat.add_le_add_right h b))
    exact independent_hits_le (fun i : H => p i.val) (fun i => hit i.val) hot
      (fun i => hp0 i.val) (fun i => hp1 i.val)
      (fun i => by simpa only [if_pos i.property] using hHit i.val) hHot.1 hHot.2 F hF offset

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.TransitionAverage
