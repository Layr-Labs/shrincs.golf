import ShrincsGolfCandidate.Match.CodeWFireF4
/-! # Weighted middle code: direct coverage by paths and by openings, true coverage by openings. Copies of `S2795/CenPath`, `CenCount`, `CrossCount` (`CodeWCen.lean`) -/
section
namespace ShrincsGolfCandidate.CodeW.Cen

open scoped BigOperators

attribute [local instance 10] Classical.propDecidable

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

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cen

open scoped BigOperators

set_option maxRecDepth 100000

attribute [local instance 10] Classical.propDecidable

theorem choice_lt (t : Choice) : t.u.val < 64 ∧ t.leaf 0 < 16 ∧ t.leaf 1 < 16 ∧ (∀ r, 2 ≤ r → r < 14 → t.leaf r < 8) ∧ t.leaf 14 < 4 := by
  have h : ∀ r (hr : r < 15), t.leaf r < 2 ^ roundL r := fun r hr => by unfold Choice.leaf; rw [dif_pos hr]; exact (t.lf ⟨r, hr⟩).isLt
  refine ⟨t.u.isLt, h 0 (by decide), h 1 (by decide), fun r h1 h2 => ?_, h 14 (by decide)⟩
  have := h r (by omega)
  unfold roundL at this; rwa [if_neg (by omega), if_pos h2] at this

/-- Owner of round `r + 3` from the leaves of rounds `r`, `r + 1`, `r + 2`. -/
def tri (t : Choice) (r : Nat) : Nat := 64 * t.leaf r + 8 * t.leaf (r + 1) + t.leaf (r + 2)
def two (t : Choice) : Nat := 256 * (t.u.val % 2) + 16 * t.leaf 0 + t.leaf 1

theorem owner_succ (U : Nat) (t : Choice) {r : Nat} (hr : r < 15) : owner U t (r + 1) = child r (owner U t r) (t.leaf r) := by
  rw [owner, dif_pos hr, Choice.leaf, dif_pos hr]

theorem owner_tri (U : Nat) (t : Choice) {r : Nat} (h1 : 2 ≤ r) (h2 : r + 2 < 14) : owner U t (r + 3) = tri t r := by
  have hc := (choice_lt t).2.2.2.1
  have a := hc r h1 (by omega)
  have b := hc (r + 1) (by omega) (by omega)
  have c := hc (r + 2) (by omega) h2
  have hL : ∀ s, 2 ≤ s → s < 14 → roundL s = 3 := fun s h3 h4 => by unfold roundL; rw [if_neg (by omega), if_pos h4]
  rw [owner_succ U t (r := r + 2) (by omega), owner_succ U t (r := r + 1) (by omega), owner_succ U t (r := r) (by omega)]
  unfold child tri
  rw [hL r h1 (by omega), hL (r + 1) (by omega) (by omega), hL (r + 2) (by omega) h2]
  omega

theorem owner_two (U m : Nat) (hU : 2 * m = U) (t : Choice) : owner U t 2 = two t := by
  have hc := choice_lt t
  rw [owner_succ U t (r := 1) (by omega), owner_succ U t (r := 0) (by omega)]
  have e : owner U t 0 % 2 = t.u.val % 2 := by rw [← hU]; exact Nat.mod_mul_right_mod _ _ _
  unfold child two
  rw [show roundL 0 = 4 from rfl, show roundL 1 = 4 from rfl]
  omega

abbrev F5 : Type := Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)

def five (t : Choice) : F5 := (Fin.ofNat 512 (two t), Fin.ofNat 512 (tri t 2), Fin.ofNat 512 (tri t 5), Fin.ofNat 512 (tri t 8), Fin.ofNat 512 (tri t 11),
  (Fin.ofNat 32 (t.u.val / 2), Fin.ofNat 4 (t.leaf 14), t.wd))

theorem five_inj : Function.Injective five := by
  intro s t h
  have hs := choice_lt s
  have ht := choice_lt t
  simp only [five, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have v : ∀ {n a b : Nat} [NeZero n], Fin.ofNat n a = Fin.ofNat n b → a % n = b % n := fun h => congrArg Fin.val h
  replace h1 := v h1; replace h2 := v h2; replace h3 := v h3; replace h4 := v h4; replace h5 := v h5; replace h6 := v h6; replace h7 := v h7
  unfold two at h1
  unfold tri at h2 h3 h4 h5
  have key : ∀ r, 2 ≤ r → r + 2 < 14 → (64 * s.leaf r + 8 * s.leaf (r + 1) + s.leaf (r + 2)) % 512 = (64 * t.leaf r + 8 * t.leaf (r + 1) + t.leaf (r + 2)) % 512 →
      s.leaf r = t.leaf r ∧ s.leaf (r + 1) = t.leaf (r + 1) ∧ s.leaf (r + 2) = t.leaf (r + 2) := fun r h1 h2 h => by
    have a1 := hs.2.2.2.1 r h1 (by omega); have a2 := hs.2.2.2.1 (r + 1) (by omega) (by omega); have a3 := hs.2.2.2.1 (r + 2) (by omega) h2
    have b1 := ht.2.2.2.1 r h1 (by omega); have b2 := ht.2.2.2.1 (r + 1) (by omega) (by omega); have b3 := ht.2.2.2.1 (r + 2) (by omega) h2
    omega
  have k2 := key 2 (by decide) (by decide) h2
  have k5 := key 5 (by decide) (by decide) h3
  have k8 := key 8 (by decide) (by decide) h4
  have k11 := key 11 (by decide) (by decide) h5
  have hu : s.u.val = t.u.val ∧ s.leaf 0 = t.leaf 0 ∧ s.leaf 1 = t.leaf 1 ∧ s.leaf 14 = t.leaf 14 := by omega
  have hl : ∀ r < 15, s.leaf r = t.leaf r := fun r hr => by
    interval_cases r
    exacts [hu.2.1, hu.2.2.1, k2.1, k2.2.1, k2.2.2, k5.1, k5.2.1, k5.2.2, k8.1, k8.2.1, k8.2.2, k11.1, k11.2.1, k11.2.2, hu.2.2.2]
  rcases s with ⟨u, lf, wd⟩
  rcases t with ⟨u', lf', wd'⟩
  have e1 : u = u' := Fin.ext hu.1
  have e2 : lf = lf' := funext fun r => Fin.ext (by
    have := hl r.val r.isLt
    unfold Choice.leaf at this; rwa [dif_pos r.isLt, dif_pos r.isLt] at this)
  have e3 : wd = wd' := h8
  rw [e1, e2, e3]

noncomputable def fiveEquiv : Choice ≃ F5 := Equiv.ofBijective five ((Fintype.bijective_iff_injective_and_card _).mpr ⟨five_inj, by
  have h : Fintype.card Wds = 173 * 167 * 255 ^ 12 * 143 := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]; decide +kernel
  rw [card_choice]
  simp only [Fintype.card_prod, Fintype.card_fin, h]
  decide +kernel⟩)

/-- Share of a set of owners. -/
theorem share (V : Finset Nat) : umean (Fin 512) (fun a => if a.val ∈ V then 1 else 0) ≤ (V.card : ℚ) / 512 := by
  unfold umean
  rw [Fintype.card_fin, Finset.sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact_mod_cast Finset.card_le_card_of_injOn Fin.val (fun a ha => (Finset.mem_filter.mp ha).2) (Fin.val_injective.injOn)

noncomputable def opn (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (l.map fun h => owner U h r).toFinset
theorem opn_card (U : Nat) (l : List Choice) (r : Nat) : (opn U l r).card ≤ l.length := (List.toFinset_card_le _).trans (by rw [List.length_map])
theorem mem_opn {U : Nat} {l : List Choice} {r o : Nat} : o ∈ opn U l r ↔ opened U {c | c ∈ l} r o := by
  unfold opn opened; simp only [List.mem_toFinset, List.mem_map]; rfl

/-- Owners whose 8 children are opened. -/
noncomputable def ful (U : Nat) (l : List Choice) (r : Nat) : Finset Nat :=
  @Finset.filter Nat (fun o => ∀ x < 8, (o * 8 + x) % 512 ∈ opn U l (r + 1)) (Classical.decPred _) (Finset.range 512)

theorem mem_ful {U : Nat} {l : List Choice} {r o : Nat} : o ∈ ful U l r ↔ o < 512 ∧ ∀ x < 8, (o * 8 + x) % 512 ∈ opn U l (r + 1) := by
  unfold ful; rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_range]

theorem ful_card (U : Nat) (l : List Choice) (r : Nat) : (ful U l r).card ≤ 8 * (l.length / 8) := by
  have h1 : (ful U l r).card ≤ ((ful U l r).image (· % 64)).card * 8 := by
    rw [← Finset.card_range 8, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun o => (o % 64, o / 64)) (fun o ho => ?_) fun a _ b _ h => ?_
    · have : o < 512 := (mem_ful.mp ho).1
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ho, Finset.mem_range.mpr (by change o / 64 < 8; omega)⟩
    · simp only [Prod.mk.injEq] at h; omega
  have h2 : ((ful U l r).image (· % 64)).card * 8 ≤ l.length := by
    refine le_trans ?_ (opn_card U l (r + 1))
    rw [← Finset.card_range 8, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => x.1 * 8 + x.2) (fun x hx => ?_) fun a ha b hb h => ?_
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨o, ho, e⟩ := Finset.mem_image.mp hx1
      have hx2 := Finset.mem_range.mp hx2
      have := (mem_ful.mp ho).2 x.2 hx2
      have e2 : (o * 8 + x.2) % 512 = x.1 * 8 + x.2 := by omega
      rwa [e2] at this
    · have ha2 := Finset.mem_range.mp (Finset.mem_product.mp ha).2
      have hb2 := Finset.mem_range.mp (Finset.mem_product.mp hb).2
      dsimp only at h
      exact Prod.ext (by omega) (by omega)
  omega

noncomputable def use (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := opn U l r ∪ ful U l r
theorem use_card (U : Nat) (l : List Choice) (r : Nat) : (use U l r).card ≤ l.length + 8 * (l.length / 8) :=
  (Finset.card_union_le _ _).trans (add_le_add (opn_card U l r) (ful_card U l r))

theorem levels : ∀ a < 8, ∀ x < 8, x ≠ a → ∃ d < 3, agr 3 d a x ∧ ¬ agr 3 (d + 1) a x := by decide

theorem owner_lt (U : Nat) (t : Choice) {r : Nat} (hr : r < 15) : owner U t (r + 1) < 512 := by rw [owner_succ U t hr]; exact Nat.mod_lt _ (by decide)

/-- The owner of a covered target is usable in rounds of 8 leaves. -/
theorem covered_use {U : Nat} {l : List Choice} {t : Choice} (c : coveredD U {c | c ∈ l} t) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 14) : owner U t r ∈ use U l r := by
  by_cases ho : opened U {c | c ∈ l} r (owner U t r)
  · exact Finset.mem_union_left _ (mem_opn.mpr ho)
  refine Finset.mem_union_right _ (mem_ful.mpr ⟨?_, fun x hx => mem_opn.mpr ?_⟩)
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    exact owner_lt U t (by omega)
  have hL : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos h2]
  obtain ⟨ca, cb⟩ := c.1 r h2
  have hch : ∀ z, child r (owner U t r) z = (owner U t r * 8 + z) % 512 := fun z => by unfold child; rw [hL]; rfl
  rw [← hch]
  by_cases hxa : x = t.leaf r
  · rw [hxa, ← owner_succ U t (by omega)]; exact cb.resolve_left ho
  · obtain ⟨d, hd, e1, e2⟩ := levels (t.leaf r) ((choice_lt t).2.2.2.1 r h1 h2) x hx hxa
    unfold coveredAt at ca
    rw [hL] at ca
    rcases ca d hd with ⟨h, hh, e, -⟩ | a
    · exact absurd ⟨h, hh, e⟩ ho
    · exact a x hx e1 e2

/-- **Pointwise bound.** -/
theorem covDir_le (U m : Nat) (hU : 2 * m = U) (l : List Choice) :
    covDir U {c | c ∈ l} ≤ (l.length * (l.length + 8 * (l.length / 8)) ^ 4 : Nat) / 2 ^ 45 := by
  set i5 : Finset Nat → Fin 512 → ℚ := fun V a => if a.val ∈ V then 1 else 0 with hi
  have i0 : ∀ V a, 0 ≤ i5 V a := fun V a => by rw [hi]; dsimp only; split_ifs <;> norm_num
  set g : F5 → ℚ := fun x => i5 (use U l 2) x.1 * (i5 (use U l 5) x.2.1 * (i5 (use U l 8) x.2.2.1 * (i5 (use U l 11) x.2.2.2.1 *
    (i5 (opn U l 14) x.2.2.2.2.1 * 1)))) with hg
  have h1 : covDir U {c | c ∈ l} ≤ umean Choice fun t => g (fiveEquiv t) := by
    refine umean_mono fun t => ?_
    by_cases c : coveredD U {c | c ∈ l} t
    · have e : ∀ (V : Finset Nat) (a b : Nat), b < 512 → b = a → b ∈ V → i5 V (Fin.ofNat 512 a) = 1 := fun V a b h1 h2 h3 => by
        rw [hi]; exact if_pos (by change a % 512 ∈ V; rw [← h2, Nat.mod_eq_of_lt h1]; exact h3)
      have c14 : owner U t 14 ∈ opn U l 14 := by
        obtain ⟨h, hh, e, -⟩ := c.2 0 (by decide)
        exact mem_opn.mpr ⟨h, hh, e⟩
      rw [if_pos c]
      change 1 ≤ i5 (use U l 2) (Fin.ofNat 512 (two t)) * (i5 (use U l 5) (Fin.ofNat 512 (tri t 2)) * (i5 (use U l 8) (Fin.ofNat 512 (tri t 5)) *
        (i5 (use U l 11) (Fin.ofNat 512 (tri t 8)) * (i5 (opn U l 14) (Fin.ofNat 512 (tri t 11)) * 1))))
      rw [e _ _ _ (owner_lt U t (r := 1) (by decide)) (owner_two U m hU t) (covered_use c (by decide) (by decide)),
        e _ _ _ (owner_lt U t (r := 4) (by decide)) (owner_tri U t (r := 2) (by decide) (by decide)) (covered_use c (by decide) (by decide)),
        e _ _ _ (owner_lt U t (r := 7) (by decide)) (owner_tri U t (r := 5) (by decide) (by decide)) (covered_use c (by decide) (by decide)),
        e _ _ _ (owner_lt U t (r := 10) (by decide)) (owner_tri U t (r := 8) (by decide) (by decide)) (covered_use c (by decide) (by decide)),
        e _ _ _ (owner_lt U t (r := 13) (by decide)) (owner_tri U t (r := 11) (by decide) (by decide)) c14]
      norm_num
    · rw [if_neg c]
      exact mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) zero_le_one))))
  refine h1.trans ?_
  rw [umean_equiv fiveEquiv g, hg]
  have p1 := umean_prod_mul (B := Fin 512 × Fin 512 × Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 (use U l 2)) fun x => i5 (use U l 5) x.1 *
    (i5 (use U l 8) x.2.1 * (i5 (use U l 11) x.2.2.1 * (i5 (opn U l 14) x.2.2.2.1 * 1)))
  have p2 := umean_prod_mul (B := Fin 512 × Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 (use U l 5)) fun x =>
    i5 (use U l 8) x.1 * (i5 (use U l 11) x.2.1 * (i5 (opn U l 14) x.2.2.1 * 1))
  have p3 := umean_prod_mul (B := Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 (use U l 8)) fun x => i5 (use U l 11) x.1 * (i5 (opn U l 14) x.2.1 * 1)
  have p4 := umean_prod_mul (B := Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 (use U l 11)) fun x => i5 (opn U l 14) x.1 * 1
  have p5 := umean_prod_mul (B := Fin 32 × Fin 4 × Wds) (i5 (opn U l 14)) fun _ => 1
  rw [p1, p2, p3, p4, p5, umean_const, mul_one]
  set n := l.length with hn
  have s : ∀ r, umean (Fin 512) (i5 (use U l r)) ≤ ((n + 8 * (n / 8) : Nat) : ℚ) / 512 := fun r =>
    (share _).trans (div_le_div_of_nonneg_right (by exact_mod_cast use_card U l r) (by norm_num))
  have s' : umean (Fin 512) (i5 (opn U l 14)) ≤ (n : ℚ) / 512 := (share _).trans (div_le_div_of_nonneg_right (by exact_mod_cast opn_card U l 14) (by norm_num))
  have z : ∀ V, 0 ≤ umean (Fin 512) (i5 V) := fun V => umean_nonneg (i0 V)
  have q0 : (0 : ℚ) ≤ ((n + 8 * (n / 8) : Nat) : ℚ) / 512 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  refine (mul_le_mul (s 2) (mul_le_mul (s 5) (mul_le_mul (s 8) (mul_le_mul (s 11) s' (z _) q0) (mul_nonneg (z _) (z _)) q0)
    (mul_nonneg (z _) (mul_nonneg (z _) (z _))) q0) (mul_nonneg (z _) (mul_nonneg (z _) (mul_nonneg (z _) (z _)))) q0).trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow]
  generalize ((n + 8 * (n / 8) : Nat) : ℚ) = A
  ring

end ShrincsGolfCandidate.CodeW.Cen

end
section
namespace ShrincsGolfCandidate.CodeW.Cross

open ShrincsGolfCandidate.CodeW.Cen
open scoped BigOperators

set_option maxRecDepth 100000

attribute [local instance 10] Classical.propDecidable

/-- Targets whose five independent owners lie in given sets. -/
theorem five_le {U m : Nat} (hU : 2 * m = U) (V : Nat → Finset Nat) (P : Choice → Prop) {A n : Nat} (hA : ∀ r ∈ [2, 5, 8, 11], (V r).card ≤ A)
    (hn : (V 14).card ≤ n) (hP : ∀ t, P t → ∀ r ∈ [2, 5, 8, 11, 14], owner U t r ∈ V r) :
    umean Choice (fun t => if P t then 1 else 0) ≤ (n * A ^ 4 : Nat) / 2 ^ 45 := by
  set i5 : Nat → Fin 512 → ℚ := fun r a => if a.val ∈ V r then 1 else 0 with hi
  have i0 : ∀ r a, 0 ≤ i5 r a := fun r a => by rw [hi]; dsimp only; split_ifs <;> norm_num
  set g : F5 → ℚ := fun x => i5 2 x.1 * (i5 5 x.2.1 * (i5 8 x.2.2.1 * (i5 11 x.2.2.2.1 * (i5 14 x.2.2.2.2.1 * 1)))) with hg
  have h1 : umean Choice (fun t => if P t then 1 else 0) ≤ umean Choice fun t => g (fiveEquiv t) := by
    refine umean_mono fun t => ?_
    by_cases c : P t
    · have e : ∀ (r a b : Nat), b < 512 → b = a → b ∈ V r → i5 r (Fin.ofNat 512 a) = 1 := fun r a b h1 h2 h3 => by
        rw [hi]; exact if_pos (by change a % 512 ∈ V r; rw [← h2, Nat.mod_eq_of_lt h1]; exact h3)
      have h := hP t c
      rw [if_pos c]
      change 1 ≤ i5 2 (Fin.ofNat 512 (two t)) * (i5 5 (Fin.ofNat 512 (tri t 2)) * (i5 8 (Fin.ofNat 512 (tri t 5)) *
        (i5 11 (Fin.ofNat 512 (tri t 8)) * (i5 14 (Fin.ofNat 512 (tri t 11)) * 1))))
      rw [e _ _ _ (owner_lt U t (r := 1) (by decide)) (owner_two U m hU t) (h 2 (by decide)),
        e _ _ _ (owner_lt U t (r := 4) (by decide)) (owner_tri U t (r := 2) (by decide) (by decide)) (h 5 (by decide)),
        e _ _ _ (owner_lt U t (r := 7) (by decide)) (owner_tri U t (r := 5) (by decide) (by decide)) (h 8 (by decide)),
        e _ _ _ (owner_lt U t (r := 10) (by decide)) (owner_tri U t (r := 8) (by decide) (by decide)) (h 11 (by decide)),
        e _ _ _ (owner_lt U t (r := 13) (by decide)) (owner_tri U t (r := 11) (by decide) (by decide)) (h 14 (by decide))]
      norm_num
    · rw [if_neg c]
      exact mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) (mul_nonneg (i0 _ _) zero_le_one))))
  refine h1.trans ?_
  rw [umean_equiv fiveEquiv g, hg]
  have p1 := umean_prod_mul (B := Fin 512 × Fin 512 × Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 2) fun x => i5 5 x.1 *
    (i5 8 x.2.1 * (i5 11 x.2.2.1 * (i5 14 x.2.2.2.1 * 1)))
  have p2 := umean_prod_mul (B := Fin 512 × Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 5) fun x => i5 8 x.1 * (i5 11 x.2.1 * (i5 14 x.2.2.1 * 1))
  have p3 := umean_prod_mul (B := Fin 512 × Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 8) fun x => i5 11 x.1 * (i5 14 x.2.1 * 1)
  have p4 := umean_prod_mul (B := Fin 512 × (Fin 32 × Fin 4 × Wds)) (i5 11) fun x => i5 14 x.1 * 1
  have p5 := umean_prod_mul (B := Fin 32 × Fin 4 × Wds) (i5 14) fun _ => 1
  rw [p1, p2, p3, p4, p5, umean_const, mul_one]
  have s : ∀ r ∈ [2, 5, 8, 11], umean (Fin 512) (i5 r) ≤ (A : ℚ) / 512 := fun r hr =>
    (share _).trans (div_le_div_of_nonneg_right (by exact_mod_cast hA r hr) (by norm_num))
  have s' : umean (Fin 512) (i5 14) ≤ (n : ℚ) / 512 := (share _).trans (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by norm_num))
  have z : ∀ r, 0 ≤ umean (Fin 512) (i5 r) := fun r => umean_nonneg (i0 r)
  have q0 : (0 : ℚ) ≤ (A : ℚ) / 512 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  refine (mul_le_mul (s 2 (by decide)) (mul_le_mul (s 5 (by decide)) (mul_le_mul (s 8 (by decide)) (mul_le_mul (s 11 (by decide)) s' (z _) q0)
    (mul_nonneg (z _) (z _)) q0) (mul_nonneg (z _) (mul_nonneg (z _) (z _))) q0) (mul_nonneg (z _) (mul_nonneg (z _) (mul_nonneg (z _) (z _)))) q0).trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow]
  ring

variable {U : Nat} {l : List Choice}

noncomputable def knw (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (Finset.range 512).filter fun o => known U {c | c ∈ l} r o
/-- At least 7 owners of group `g` are known. -/
def Sev (U : Nat) (l : List Choice) (r g : Nat) : Prop := ∃ a < 8, ∀ x < 8, x ≠ a → known U {c | c ∈ l} r (8 * g + x)
noncomputable def sev (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (Finset.range 64).filter (Sev U l r)

theorem low_card (G : Finset Nat) : ((Finset.range 512).filter fun o => o % 64 ∈ G).card ≤ 8 * G.card := by
  rw [mul_comm, ← Finset.card_range 8, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun o => (o % 64, o / 64)) (fun o ho => ?_) fun a _ b _ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ho
    have := Finset.mem_range.mp h1
    exact Finset.mem_product.mpr ⟨h2, Finset.mem_range.mpr (by change o / 64 < 8; omega)⟩
  · simp only [Prod.mk.injEq] at h; omega

theorem knw_card (hF : ¬ Fire.F4 U {c | c ∈ l}) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 14) : (knw U l r).card ≤ l.length + 24 := by
  have h3 : (Fire.fset U {c | c ∈ l} (r + 1)).card ≤ 3 := by
    by_contra h; exact hF ⟨r + 1, by omega, by omega, by omega⟩
  have h4 : knw U l r ⊆ opn U l r ∪ (Finset.range 512).filter fun o => o % 64 ∈ Fire.fset U {c | c ∈ l} (r + 1) := fun o ho => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp ho
    by_cases c : opened U {c | c ∈ l} r o
    · exact Finset.mem_union_left _ (mem_opn.mpr c)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a, Fire.mem_fset.mpr ⟨Nat.mod_lt _ (by decide), Fire.full_of h1 h2 b c⟩⟩)
  have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  have h6 := low_card (Fire.fset U {c | c ∈ l} (r + 1))
  have h7 := opn_card U l r
  omega

theorem sev_card (U : Nat) (l : List Choice) (r : Nat) : 7 * (sev U l r).card ≤ (knw U l r).card := by
  have h : ∀ g ∈ sev U l r, 7 ≤ ((knw U l r).filter fun o => o / 8 = g).card := fun g hg => by
    obtain ⟨h1, a, ha, h2⟩ := Finset.mem_filter.mp hg
    have h1 := Finset.mem_range.mp h1
    have e : ((Finset.range 8).erase a).card = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]
    rw [← e]
    refine Finset.card_le_card_of_injOn (fun x => 8 * g + x) (fun x hx => ?_) fun x _ y _ h => by simpa using h
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp hx
    have h4 := Finset.mem_range.mp h4
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change 8 * g + x < 512; omega), h2 x h4 h3⟩, by change (8 * g + x) / 8 = g; omega⟩
  have h2 := Finset.card_nsmul_le_sum _ _ 7 h
  rw [smul_eq_mul, mul_comm] at h2
  refine h2.trans ?_
  rw [← Finset.card_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun o h3 h4 => hab ((Finset.mem_filter.mp h3).2.symm.trans (Finset.mem_filter.mp h4).2)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun g _ => Finset.filter_subset _ _)

noncomputable def usT (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := opn U l r ∪ (Finset.range 512).filter fun o => o % 64 ∈ sev U l (r + 1)

theorem usT_card (hF : ¬ Fire.F4 U {c | c ∈ l}) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 13) : (usT U l r).card ≤ l.length + 8 * ((l.length + 24) / 7) := by
  have a := Finset.card_union_le (opn U l r) ((Finset.range 512).filter fun o => o % 64 ∈ sev U l (r + 1))
  have b := opn_card U l r
  have c := low_card (sev U l (r + 1))
  have d := sev_card U l (r + 1)
  have e := knw_card hF (r := r + 1) (by omega) (by omega)
  unfold usT
  omega

theorem covered_usT {t : Choice} (c : covered U {c | c ∈ l} t) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 14) : owner U t r ∈ usT U l r := by
  by_cases ho : opened U {c | c ∈ l} r (owner U t r)
  · exact Finset.mem_union_left _ (mem_opn.mpr ho)
  have hlt : owner U t r < 512 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    exact owner_lt U t (by omega)
  have hL : roundL r = 3 := Fire.roundL_mid h1 h2
  have hl := (choice_lt t).2.2.2.1 r h1 h2
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), t.leaf r, hl, fun x hx hxa => ?_⟩⟩)
  obtain ⟨d, hd, e1, e2⟩ := levels (t.leaf r) hl x hx hxa
  have ca := c.1 r h2
  unfold coveredAt at ca
  rw [hL] at ca
  rcases ca d hd with ⟨h, hh, e, -⟩ | a
  · exact absurd ⟨h, hh, e⟩ ho
  · have := a x hx e1 e2
    rwa [show child r (owner U t r) x = 8 * (owner U t r % 64) + x by unfold child; rw [hL]; omega] at this

theorem covered_last {t : Choice} (c : covered U {c | c ∈ l} t) : owner U t 14 ∈ opn U l 14 := by
  obtain ⟨h, hh, e, -⟩ := c.2 0 (by decide)
  exact mem_opn.mpr ⟨h, hh, e⟩

def cT (q : Nat) : ℚ := (q * (q + 8 * ((q + 24) / 7)) ^ 4 : Nat) / 2 ^ 45

/-- **True coverage without four full groups.** -/
theorem covTrue_le {m : Nat} (hU : 2 * m = U) (hF : ¬ Fire.F4 U {c | c ∈ l}) : covTrue U {c | c ∈ l} ≤ cT l.length := by
  refine five_le hU (fun r => if r = 14 then opn U l 14 else usT U l r) _ (fun r hr => ?_) (opn_card U l 14) fun t c r hr => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [if_neg (by omega)]; exact usT_card hF (by omega) (by omega)
  · split_ifs with h
    · rw [h]; exact covered_last c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact covered_usT c (by omega) (by omega)

/-- **True coverage in every case.** -/
theorem covTrue_last {m : Nat} (hU : 2 * m = U) (l : List Choice) : covTrue U {c | c ∈ l} ≤ (l.length : ℚ) / 512 := by
  refine (five_le (A := 512) hU (fun r => if r = 14 then opn U l 14 else Finset.range 512) _ (fun r hr => ?_) (opn_card U l 14) fun t c r hr => ?_).trans (le_of_eq ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [if_neg (by omega), Finset.card_range]
  · split_ifs with h
    · rw [h]; exact covered_last c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      exact Finset.mem_range.mpr (owner_lt U t (by omega))
  · push_cast; ring

end ShrincsGolfCandidate.CodeW.Cross

end
