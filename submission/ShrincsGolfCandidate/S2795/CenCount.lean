import ShrincsGolfCandidate.S2795.CenPath
import Mathlib.Tactic.IntervalCases

/-!
# Pointwise bound on direct coverage (`CenCount.lean`)

The owners of rounds 2, 5, 8, 11 and 14 are independent and uniform among 512. With `j` signatures at most `j` owners of round 14 are usable,
and at most `j + 8 (j / 8)` owners of each of the other rounds: an owner is opened, or its 8 children are.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open scoped BigOperators

set_option maxRecDepth 100000

attribute [local instance 10] Classical.propDecidable

/-! ### Five independent owners -/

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
  have h : Fintype.card Wds = 173 * 167 * 47 ^ 12 * 143 := by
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

/-! ### Usable owners -/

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

end ShrincsGolfCandidate.S2795.Cen
