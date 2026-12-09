import ShrincsGolfCandidate.S2795.Cover

/-!
# Coverage by owner paths (`CenPath.lean`)

Direct coverage is a mean over owner paths. The path and pair tables split it into a heavy part (first moment) and a light part
(second moment: same path and two different paths).
-/

namespace ShrincsGolfCandidate.S2795.Cen

open scoped BigOperators

attribute [local instance 10] Classical.propDecidable

/-! ### Direct coverage -/

theorem opened_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) {r o : Nat} : opened U S r o → opened U T r o :=
  fun ⟨c, hc, e⟩ => ⟨c, h hc, e⟩

theorem coveredD_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) {t : Choice} (c : coveredD U S t) : coveredD U T t := by
  refine ⟨fun r hr => ⟨fun d hd => ?_, (c.1 r hr).2.imp (opened_mono h) (opened_mono h)⟩, fun d hd => ?_⟩
  · exact ((c.1 r hr).1 d hd).imp (fun ⟨i, hi, e⟩ => ⟨i, h hi, e⟩) fun a x hx h1 h2 => opened_mono h (a x hx h1 h2)
  · obtain ⟨i, hi, e⟩ := c.2 d hd
    exact ⟨i, h hi, e⟩

theorem not_coveredD_empty {U : Nat} {t : Choice} : ¬ coveredD U ∅ t := fun c => not_covered_empty (covered_of_direct c)

/-- Coverage depends on the target only through its owners, leaves and digits. -/
theorem coveredD_congr {U : Nat} {S : Set Choice} {t t' : Choice} (h0 : t.u.val % U = t'.u.val % U) (h1 : t.lf = t'.lf) (h2 : t.wd = t'.wd) :
    coveredD U S t ↔ coveredD U S t' := by
  have a : owner U t = owner U t' := by
    funext r
    induction r with
    | zero => exact h0
    | succ r ih => unfold owner; rw [ih, h1]
  have b : t.leaf = t'.leaf := by funext r; unfold Choice.leaf; rw [h1]
  have c : t.digit = t'.digit := by funext r d; unfold Choice.digit Choice.digits; rw [h2]
  unfold coveredD coveredAt coveredLast meets leafSent
  rw [a, b, c]

theorem covDir_nonneg (U : Nat) (S : Set Choice) : 0 ≤ covDir U S := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem covDir_le_one (U : Nat) (S : Set Choice) : covDir U S ≤ 1 := umean_le_one_of_ind _
theorem covDir_mono {U : Nat} {S T : Set Choice} (h : S ⊆ T) : covDir U S ≤ covDir U T :=
  umean_mono fun t => by
    by_cases c : coveredD U S t
    · rw [if_pos c, if_pos (coveredD_mono h c)]
    · rw [if_neg c]; split_ifs <;> norm_num
theorem covDir_empty (U : Nat) : covDir U ∅ = 0 := by
  unfold covDir; simp only [if_neg not_coveredD_empty]; exact umean_const _ 0

/-! ### Paths -/

abbrev Wds : Type := (r : Fin 15) → Fin (roundN r)

/-- Choices as path, last leaf, words and the unused top bits. -/
noncomputable def pathEquiv (U m : Nat) (h : m * U = 64) : Fin m × (Pth U × (Fin 4 × Wds)) ≃ Choice :=
  Equiv.ofBijective (fun x => (⟨Fin.cast h (finProdFinEquiv (x.1, x.2.1.1)),
      fun r => if hr : r.val < 14 then x.2.1.2 ⟨r.val, hr⟩ else Fin.ofNat _ x.2.2.1.val, x.2.2.2⟩ : Choice)) (by
    constructor
    · rintro ⟨a, ⟨b, c⟩, d, e⟩ ⟨a', ⟨b', c'⟩, d', e'⟩ hh
      simp only [Choice.mk.injEq] at hh
      obtain ⟨h1, h2, h3⟩ := hh
      have h1' := finProdFinEquiv.injective (Fin.cast_injective h h1)
      simp only [Prod.mk.injEq] at h1'
      have hc : c = c' := funext fun i => by
        have := congrFun h2 ⟨i.val, by omega⟩
        simpa using this
      have hd : d = d' := by
        have := congrArg Fin.val (congrFun h2 ⟨14, by decide⟩)
        have h4 : 2 ^ roundL 14 = 4 := by decide
        simp only [lt_irrefl, dite_false, Fin.ofNat, h4] at this
        exact Fin.ext (by omega)
      rw [h1'.1, h1'.2, hc, hd, h3]
    · rintro ⟨u, lf, wd⟩
      refine ⟨((finProdFinEquiv.symm (Fin.cast h.symm u)).1, ((finProdFinEquiv.symm (Fin.cast h.symm u)).2, fun i => lf ⟨i.val, by omega⟩),
        Fin.cast (show 2 ^ roundL (14 : Fin 15).val = 4 by decide) (lf (14 : Fin 15)), wd), ?_⟩
      simp only [Choice.mk.injEq, and_true]
      constructor
      · rw [Prod.mk.eta, Equiv.apply_symm_apply]; rfl
      · funext r
        by_cases hr : r.val < 14
        · rw [dif_pos hr]
        · rw [dif_neg hr]
          have : r = (14 : Fin 15) := Fin.ext (by have := r.isLt; change r.val = 14; omega)
          subst this
          exact Fin.ext (Nat.mod_eq_of_lt (lf _).isLt))

/-- **Mean over paths.** -/
theorem covDir_eq (U m : Nat) [NeZero U] (h : m * U = 64) (S : Set Choice) : covDir U S = umean (Pth U) (pathCov U S) := by
  have hm : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  unfold covDir pathCov
  rw [← umean_equiv (pathEquiv U m h), umean_prod]
  have e : ∀ (a : Fin m) (z : Pth U × (Fin 4 × Wds)), (if coveredD U S (pathEquiv U m h (a, z)) then (1 : ℚ) else 0) =
      if coveredD U S (ofPath z.1 z.2.1 z.2.2) then 1 else 0 := fun a z => by
    refine if_congr (coveredD_congr ?_ rfl rfl) rfl rfl
    have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
    have h64 : z.1.1.val < 64 := lt_of_lt_of_le z.1.1.isLt (Nat.le_of_dvd (by decide) ⟨m, by rw [← h, mul_comm]⟩)
    change (z.1.1.val + U * a.val) % U = (z.1.1.val % 64) % U
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h64]
  simp only [e]
  rw [umean_const, umean_prod]

theorem card_path (U : Nat) : Fintype.card (Pth U) = U * 2 ^ 44 := by
  have h : ∏ r : Fin 14, 2 ^ roundL r.val = 2 ^ 44 := by
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]; decide +kernel
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  simp only [Fintype.card_fin]; rw [h]

theorem pathCov_nonneg (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : 0 ≤ pathCov U S p := umean_nonneg fun _ => by split_ifs <;> norm_num

/-- Square of a mean over paths: same path, then two different paths. -/
theorem sq_mean {A : Type} [Fintype A] [DecidableEq A] (f g : A → ℚ) (h0 : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ g a) :
    umean A f ^ 2 ≤ (umean A (fun a => f a ^ 2) + umean A fun a => ∑ b : A, if b = a then 0 else g a * g b) / Fintype.card A := by
  have e : umean A f ^ 2 = umean A (fun a => f a ^ 2 + ∑ b : A, if b = a then 0 else f a * f b) / Fintype.card A := by
    have e1 : ∀ a, f a ^ 2 + (∑ b : A, if b = a then 0 else f a * f b) = f a * ∑ b, f b := fun a => by
      have : ∀ b, (if b = a then 0 else f a * f b) = f a * f b - if b = a then f a ^ 2 else 0 := fun b => by
        split_ifs with hb
        · rw [hb]; ring
        · ring
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a), Finset.mul_sum]; ring
    simp only [e1]
    rw [umean_mul_right]; unfold umean; ring
  rw [e, umean_add]
  refine div_le_div_of_nonneg_right (add_le_add le_rfl (umean_mono fun a => Finset.sum_le_sum fun b _ => ?_)) (Nat.cast_nonneg _)
  split_ifs
  · exact le_rfl
  · exact mul_le_mul (h a) (h b) (h0 b) ((h0 a).trans (h a))

/-- **Heavy and light part** of the direct coverage by `q` signatures. -/
theorem split_path (U m q : Nat) [NeZero U] (h : m * U = 64) {a b c : ℚ} (hp : PathLe U q a b) (hpair : PairLe U q c) :
    ∃ lt hv : (Fin q → Choice) → ℚ, (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir U (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ a ∧ umean _ (fun H => lt H ^ 2) ≤ (b + c) / (U * 2 ^ 44 : Nat) := by
  obtain ⟨heavy, h1, h2⟩ := hp
  refine ⟨fun H => umean (Pth U) fun p => if heavy H p then 0 else pathCov U (Set.range H) p,
    fun H => umean (Pth U) fun p => if heavy H p then pathCov U (Set.range H) p else 0, fun H => ⟨?_, ?_, ?_⟩, h1, ?_⟩
  · exact umean_nonneg fun p => by split_ifs; exacts [le_rfl, pathCov_nonneg U _ p]
  · exact umean_nonneg fun p => by split_ifs; exacts [pathCov_nonneg U _ p, le_rfl]
  · rw [covDir_eq U m h, ← umean_add]
    exact umean_congr fun p => by split_ifs <;> ring
  · have s : ∀ H : Fin q → Choice, _ := fun H =>
      sq_mean (fun p => if heavy H p then 0 else pathCov U (Set.range H) p) (pathCov U (Set.range H))
        (fun p => by split_ifs; exacts [le_rfl, pathCov_nonneg U _ p])
        (fun p => by split_ifs; exacts [pathCov_nonneg U _ p, le_rfl])
    refine (umean_mono s).trans ?_
    simp only [div_eq_mul_inv]
    rw [umean_mul_right, umean_add, card_path]
    refine mul_le_mul_of_nonneg_right (add_le_add (le_trans (le_of_eq ?_) h2) hpair) (by positivity)
    exact umean_congr fun H => umean_congr fun p => by split_ifs <;> norm_num

end ShrincsGolfCandidate.S2795.Cen
