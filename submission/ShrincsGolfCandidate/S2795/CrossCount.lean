import ShrincsGolfCandidate.S2795.CenCount
import ShrincsGolfCandidate.S2795.FireF4

/-!
# Pointwise bound on true coverage (`CrossCount.lean`)

As `CenCount`, for true coverage. Without four full groups in one round at most 24 owners of a round are known but not opened. An unopened owner of a
covered target has 7 known siblings below it, so with `j` signatures at most `j + 8 ((j + 24) / 7)` owners of a round are usable.
In every case the owner of round 14 is opened: at most `j / 512`.
-/

namespace ShrincsGolfCandidate.S2795.Cross

open ShrincsGolfCandidate.S2795.Cen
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

/-! ### Usable owners -/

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

/-! ### The two bounds -/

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

end ShrincsGolfCandidate.S2795.Cross
