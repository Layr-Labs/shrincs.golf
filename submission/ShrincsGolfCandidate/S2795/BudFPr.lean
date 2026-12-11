import ShrincsGolfCandidate.S2795.Infra

/-!
# Uniform tables: shares and independence (`BudFPr.lean`)

`pr P` is the share of the tables `g : α → V` (or of any finite type) with `P`. Two tables `g`, `g0` mixed along a set of places are again a
uniform table (`pr_ov`); this gives conditioning (`pr_le_ov`) and independence (`pr_and_le`) without splitting the table into parts.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

section Share
variable {Ω : Type} [Fintype Ω]

/-- Share of the elements with `P`. -/
noncomputable def pr (P : Ω → Prop) : ℝ≥0∞ := ((Finset.univ.filter P).card : ℝ≥0∞) / Fintype.card Ω

theorem pr_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : pr P ≤ pr Q :=
  ENNReal.div_le_div_right (Nat.cast_le.2 (Finset.card_le_card fun x hx => by
    rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.2⟩)) _

theorem pr_congr {P Q : Ω → Prop} (h : ∀ x, P x ↔ Q x) : pr P = pr Q := by rw [funext fun x => propext (h x)]

theorem pr_le_one (P : Ω → Prop) : pr P ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Finset.card_le_univ _)

theorem pr_false : pr (fun _ : Ω => False) = 0 := by simp [pr]

theorem filter_or' [DecidableEq Ω] (P Q : Ω → Prop) [DecidablePred fun x => P x ∨ Q x] : Finset.univ.filter (fun x => P x ∨ Q x) = Finset.univ.filter P ∪ Finset.univ.filter Q := by
  ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pr_or_le (P Q : Ω → Prop) : pr (fun x => P x ∨ Q x) ≤ pr P + pr Q := by
  let _ : DecidableEq Ω := Classical.decEq Ω
  unfold pr; rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [filter_or']; exact_mod_cast Finset.card_union_le _ _

theorem pr_exists_le {ι : Type} (s : Finset ι) (P : ι → Ω → Prop) : pr (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, pr (P i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, pr_congr (Q := fun _ => False) (by simp), pr_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_of_eq (pr_congr fun x => ?_)) ((pr_or_le (P a) _).trans (add_le_add le_rfl ih))
    simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left]

theorem card_ne_top : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
theorem card_ne_zero [Nonempty Ω] : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

theorem pr_add_not [Nonempty Ω] (P : Ω → Prop) : pr P + pr (fun x => ¬ P x) = 1 := by
  unfold pr
  rw [← ENNReal.add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ, ENNReal.div_self card_ne_zero card_ne_top]

/-- Two disjoint events and the rest. -/
theorem pr_split3 [Nonempty Ω] (P Q : Ω → Prop) (h : ∀ x, P x → ¬ Q x) : pr P + pr Q + pr (fun x => ¬ P x ∧ ¬ Q x) = 1 := by
  let _ : DecidableEq Ω := Classical.decEq Ω
  have e : pr P + pr Q = pr fun x => P x ∨ Q x := by
    unfold pr
    rw [← ENNReal.add_div, filter_or', Finset.card_union_of_disjoint, Nat.cast_add]
    exact Finset.disjoint_filter.2 fun x _ => h x
  rw [e, pr_congr (P := fun x => ¬ P x ∧ ¬ Q x) (Q := fun x => ¬ (P x ∨ Q x)) fun x => not_or.symm, pr_add_not]

theorem pr_equiv {Ω' : Type} [Fintype Ω'] (e : Ω ≃ Ω') (P : Ω' → Prop) : pr (fun x => P (e x)) = pr P := by
  unfold pr; rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun x _ => e x) (fun x hx => by simpa using hx) (fun _ _ _ _ h => e.injective h)
    fun y hy => ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩

/-- Share on a product, first coordinate fixed first. -/
theorem pr_prod {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (P : A × B → Prop) :
    pr P = (∑ a, pr fun b => P (a, b)) / Fintype.card A := by
  have h : ((Finset.univ.filter P).card : ℝ≥0∞) = ∑ a : A, ((Finset.univ.filter fun b => P (a, b)).card : ℝ≥0∞) := by
    rw [← Nat.cast_sum, Finset.card_filter, Fintype.sum_prod_type]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm)
  unfold pr
  rw [h, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [ENNReal.mul_inv (Or.inr card_ne_top) (Or.inl card_ne_top)]; ring

theorem sum_div_card_le {A : Type} [Fintype A] (f : A → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ a, f a ≤ c) : (∑ a, f a) / Fintype.card A ≤ c := by
  refine ENNReal.div_le_of_le_mul ((Finset.sum_le_card_nsmul _ _ c fun a _ => h a).trans ?_)
  rw [nsmul_eq_mul, Finset.card_univ, mul_comm]

end Share

/-! ### Tables -/

section Table
variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [Nonempty V]

/-- `g` on the places `T`, `g0` elsewhere. -/
noncomputable def ov (T : α → Prop) (g g0 : α → V) : α → V := fun x => if T x then g x else g0 x

omit [Fintype α] [DecidableEq α] [Fintype V] [Nonempty V] in
theorem ov_pos {T : α → Prop} {g g0 : α → V} {x : α} (h : T x) : ov T g g0 x = g x := if_pos h
omit [Fintype α] [DecidableEq α] [Fintype V] [Nonempty V] in
theorem ov_neg {T : α → Prop} {g g0 : α → V} {x : α} (h : ¬ T x) : ov T g g0 x = g0 x := if_neg h

/-- Exchanging the two tables on `T` is an involution. -/
noncomputable def ovSwap (T : α → Prop) : (α → V) × (α → V) ≃ (α → V) × (α → V) where
  toFun p := (ov T p.2 p.1, ov T p.1 p.2)
  invFun p := (ov T p.2 p.1, ov T p.1 p.2)
  left_inv p := by refine Prod.ext ?_ ?_ <;> funext x <;> by_cases h : T x <;> simp [ov, h]
  right_inv p := by refine Prod.ext ?_ ?_ <;> funext x <;> by_cases h : T x <;> simp [ov, h]

theorem pr_ov (T : α → Prop) (P : (α → V) → Prop) :
    pr P = (∑ g0, pr fun g => P (ov T g g0)) / Fintype.card (α → V) := by
  have h1 : pr P = pr fun p : (α → V) × (α → V) => P p.1 := by
    rw [pr_prod]
    have : ∀ a : α → V, pr (fun _ : α → V => P a) = if P a then 1 else 0 := fun a => by
      split_ifs with h
      · have := pr_add_not fun _ : α → V => P a
        rw [pr_congr (P := fun _ : α → V => ¬ P a) (Q := fun _ => False) (by simp [h]), pr_false, add_zero] at this; exact this
      · rw [pr_congr (Q := fun _ => False) (by simp [h]), pr_false]
    simp only [this, Finset.sum_boole]; rfl
  rw [h1, ← pr_equiv (ovSwap T), pr_prod]; rfl

/-- Conditioning: if the bound holds for every choice outside `T`, it holds. -/
theorem pr_le_ov (T : α → Prop) (P : (α → V) → Prop) (c : ℝ≥0∞) (h : ∀ g0, pr (fun g => P (ov T g g0)) ≤ c) : pr P ≤ c := by
  rw [pr_ov T]; exact sum_div_card_le _ _ h

/-- Independence: `A` does not read `T`. -/
theorem pr_and_le (T : α → Prop) (A B : (α → V) → Prop) (c : ℝ≥0∞) (hA : ∀ g g0, A (ov T g g0) ↔ A g0)
    (hB : ∀ g0, A g0 → pr (fun g => B (ov T g g0)) ≤ c) : pr (fun g => A g ∧ B g) ≤ pr A * c := by
  rw [pr_ov T]
  have e : ∀ g0, pr (fun g => A (ov T g g0) ∧ B (ov T g g0)) ≤ (if A g0 then 1 else 0) * c := fun g0 => by
    simp only [hA]
    split_ifs with h
    · rw [one_mul]; exact (pr_mono fun _ h => h.2).trans (hB g0 h)
    · rw [zero_mul, pr_congr (Q := fun _ => False) (by simp [h]), pr_false]
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun g0 _ => e g0) _).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, Finset.sum_boole, ENNReal.mul_div_right_comm]; rfl

/-- One place of a uniform table is uniform. -/
theorem pr_place (q : α) (A : V → Prop) : pr (fun g : α → V => A (g q)) = pr A := by
  have e := pr_equiv (Equiv.funSplitAt q V) fun p => A p.1
  rw [show (fun g : α → V => A (g q)) = fun g => A ((Equiv.funSplitAt q V) g).1 from rfl, e, pr_prod]
  have : ∀ a : V, pr (fun _ : {j // j ≠ q} → V => A a) = if A a then 1 else 0 := fun a => by
    split_ifs with h
    · have := pr_add_not fun _ : {j // j ≠ q} → V => A a
      rw [pr_congr (P := fun _ : {j // j ≠ q} → V => ¬ A a) (Q := fun _ => False) (by simp [h]), pr_false, add_zero] at this; exact this
    · rw [pr_congr (Q := fun _ => False) (by simp [h]), pr_false]
  simp only [this, Finset.sum_boole]; rfl

/-- A place and a list of other places. -/
theorem pr_cons_le (q : α) (qs : List α) (hq : q ∉ qs) (A : V → Prop) (K : List V → Prop) :
    pr (fun g : α → V => A (g q) ∧ K (qs.map g)) ≤ pr A * pr fun g : α → V => K (qs.map g) := by
  rw [mul_comm, pr_congr (Q := fun g : α → V => K (qs.map g) ∧ A (g q)) fun _ => and_comm]
  refine pr_and_le (fun x => x = q) _ _ _ (fun g g0 => ?_) fun g0 _ => ?_
  · rw [show qs.map (ov (fun x => x = q) g g0) = qs.map g0 from List.map_congr_left fun x hx => ov_neg fun e => hq (e ▸ hx)]
  · rw [pr_congr (Q := fun g : α → V => A (g q)) fun g => by rw [ov_pos (T := fun x => x = q) rfl], pr_place]

/-- All places of a list avoid the good answers. -/
theorem pr_none_le (G : V → Prop) : ∀ qs : List α, qs.Nodup → pr (fun g : α → V => ∀ u ∈ qs.map g, ¬ G u) ≤ pr (fun u => ¬ G u) ^ qs.length
  | [], _ => by rw [List.length_nil, pow_zero]; exact pr_le_one _
  | q :: qs, h => by
    rw [pr_congr (Q := fun g : α → V => ¬ G (g q) ∧ ∀ u ∈ qs.map g, ¬ G u) fun g => by rw [List.map_cons, List.forall_mem_cons],
      List.length_cons, pow_succ']
    exact (pr_cons_le q qs (List.nodup_cons.1 h).1 (fun u => ¬ G u) fun us => ∀ u ∈ us, ¬ G u).trans
      (mul_le_mul' le_rfl (pr_none_le G qs (List.nodup_cons.1 h).2))

/-! ### Patterns before the first good answer -/

/-- The answers hit `A`, later `K`, and nothing good before. -/
def EBaux (G A : V → Prop) (K : List V → Prop) : List V → Prop
  | [] => False
  | u :: us => (A u ∧ K us) ∨ (¬ G u ∧ EBaux G A K us)
/-- The answers hit all events of the list in this order, before the first good one. -/
def EB (G : V → Prop) : List (V → Prop) → List V → Prop
  | [], _ => True
  | A :: As, us => EBaux G A (EB G As) us

/-- Event `i` has at most the share `ρ i` times the share of the good answers. -/
theorem pr_EB_le {ι : Type} (G : V → Prop) (A : ι → V → Prop) (ρ : ι → ℝ≥0∞) : ∀ qs : List α, qs.Nodup → ∀ is : List ι,
    (∀ i ∈ is, pr (A i) ≤ ρ i * pr G) → pr (fun g : α → V => EB G (is.map A) (qs.map g)) ≤ (is.map ρ).prod
  | _, _, [], _ => by rw [List.map_nil, List.map_nil, List.prod_nil]; exact pr_le_one _
  | [], _, i :: is, _ => by
    exact (pr_mono (Q := fun _ => False) fun g hg => hg).trans (pr_false.le.trans bot_le)
  | q :: qs, h, i :: is, hA => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have ih1 := pr_EB_le G A ρ qs h2 is fun j hj => hA j (List.mem_cons_of_mem _ hj)
    have ih2 := pr_EB_le G A ρ qs h2 (i :: is) hA
    rw [show ((i :: is).map ρ).prod = ρ i * (is.map ρ).prod by rw [List.map_cons, List.prod_cons]] at ih2 ⊢
    have e1 := (pr_cons_le q qs h1 (A i) (EB G (is.map A))).trans (mul_le_mul' (hA i List.mem_cons_self) ih1)
    have e2 := (pr_cons_le q qs h1 (fun u => ¬ G u) (EB G ((i :: is).map A))).trans (mul_le_mul' le_rfl ih2)
    refine (pr_or_le (fun g : α → V => A i (g q) ∧ EB G (is.map A) (qs.map g)) _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    calc _ = ρ i * (is.map ρ).prod * (pr G + pr fun u => ¬ G u) := by ring
      _ = _ := by rw [pr_add_not, mul_one]

/-- `k + 1` skipped answers come before the first good one. -/
def skips (G S : V → Prop) : Nat → List V → Prop
  | _, [] => False
  | 0, u :: us => S u ∨ (¬ G u ∧ ¬ S u ∧ skips G S 0 us)
  | k + 1, u :: us => (S u ∧ skips G S k us) ∨ (¬ G u ∧ ¬ S u ∧ skips G S (k + 1) us)

theorem pr_skips_le (G S : V → Prop) (hd : ∀ u, G u → ¬ S u) (ρ : ℝ≥0∞) (hρ : pr S ≤ ρ * (pr G + pr S)) : ∀ qs : List α, qs.Nodup → ∀ k,
    pr (fun g : α → V => skips G S k (qs.map g)) ≤ ρ ^ (k + 1)
  | [], _, k => by exact (pr_mono (Q := fun _ => False) fun g hg => by cases k <;> exact hg).trans (pr_false.le.trans bot_le)
  | q :: qs, h, k => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have ih := pr_skips_le G S hd ρ hρ qs h2
    have e2 := (pr_cons_le q qs h1 (fun u => ¬ G u ∧ ¬ S u) (skips G S k)).trans (mul_le_mul' le_rfl (ih k))
    have e1 : pr (fun g : α → V => S (g q) ∧ (k = 0 ∨ skips G S (k - 1) (qs.map g))) ≤ ρ * (pr G + pr S) * ρ ^ k := by
      refine (pr_cons_le q qs h1 S fun us => k = 0 ∨ skips G S (k - 1) us).trans (mul_le_mul' hρ ?_)
      rcases k with _ | k
      · rw [pow_zero]; exact pr_le_one _
      · exact (pr_mono fun g hg => hg.resolve_left (Nat.succ_ne_zero k)).trans (ih k)
    refine (pr_mono fun g hg => ?_).trans ((pr_or_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_)))
    · rcases k with _ | k
      · exact hg.imp (fun x => ⟨x, Or.inl rfl⟩) fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      · exact hg.imp (fun x => ⟨x.1, Or.inr x.2⟩) fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    · calc _ = ρ ^ (k + 1) * (pr G + pr S + pr fun u => ¬ G u ∧ ¬ S u) := by ring
        _ = _ := by rw [pr_split3 G S hd, mul_one]

end Table

end ShrincsGolfCandidate.S2795.BudF
