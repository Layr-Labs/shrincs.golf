import ShrincsGolfCandidate.Match.CodeWFireSt
import ShrincsGolfCandidate.Match.CodeWFireCount
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Pi

/-! # Firewall: four full groups in one round (`CodeWFireF4.lean`, copy of `S2795/FireF4.lean`)

A group is 8 consecutive owners; it is full if all 8 are known. Four full groups in one round need at least 32 signatures with
given owners: take the last such round. At most three groups are full after it, each with at least 5 opened owners of its own. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {U : Nat}

def full (U : Nat) (S : Set Choice) (r g : Nat) : Prop := ∀ x < 8, known U S r (8 * g + x)
/-- Full groups of round `r`. -/
noncomputable def fset (U : Nat) (S : Set Choice) (r : Nat) : Finset Nat := (range 64).filter fun g => full U S r g
/-- Some round has four full groups. -/
def F4 (U : Nat) (S : Set Choice) : Prop := ∃ r, 3 ≤ r ∧ r ≤ 14 ∧ 4 ≤ (fset U S r).card

theorem mem_fset {S : Set Choice} {r g : Nat} : g ∈ fset U S r ↔ g < 64 ∧ full U S r g := by unfold fset; rw [mem_filter, mem_range]

/-- An unopened known owner has a full group of children. -/
theorem full_of {S : Set Choice} {r o : Nat} (h : 2 ≤ r) (h' : r < 14) (hk : known U S r o) (ho : ¬ opened U S r o) : full U S (r + 1) (o % 64) := by
  have := ((known_iff _ h' _).mp hk).resolve_left ho
  rw [roundL_mid h h'] at this
  intro x hx
  have h1 := this x hx
  rwa [show child r o x = 8 * (o % 64) + x by unfold child; rw [roundL_mid h h']; omega] at h1

theorem full_lt {S : Set Choice} {r g g' : Nat} (hF : (fset U S r).card ≤ 3) (T : Finset Nat) (f : Nat → Nat) (hf : Set.InjOn f T)
    (h : ∀ y ∈ T, f y < 64 ∧ full U S r (f y)) : T.card ≤ 3 := by
  refine (card_le_card_of_injOn f (fun y hy => ?_) hf).trans hF
  exact mem_coe.mpr (mem_fset.mpr (h y hy))

/-- A full group has at least 5 opened owners if at most three groups of the next round are full. -/
theorem five_open {S : Set Choice} {r g : Nat} (h : 2 ≤ r) (h' : r ≤ 14) (hg : full U S r g) (hF : r < 14 → (fset U S (r + 1)).card ≤ 3) :
    5 ≤ ((range 8).filter fun x => opened U S r (8 * g + x)).card := by
  have hs := card_filter_add_card_filter_not (s := range 8) (fun x => opened U S r (8 * g + x))
  rw [card_range] at hs
  have : ((range 8).filter fun x => ¬ opened U S r (8 * g + x)).card ≤ 3 := by
    rcases Nat.eq_or_lt_of_le h' with rfl | h3
    · rw [card_eq_zero.mpr]; · omega
      rw [filter_eq_empty_iff]
      intro x hx hn; exact hn (hg x (mem_range.mp hx))
    · refine full_lt (g := 0) (g' := 0) (hF h3) _ (fun x => (8 * g + x) % 64) ?_ ?_
      · intro x hx y hy hxy
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy hxy
        omega
      · intro x hx
        simp only [mem_filter, mem_range] at hx
        exact ⟨Nat.mod_lt _ (by decide), full_of h h3 (hg x hx.1) hx.2⟩
  omega

theorem xor_cancel {a b o : Nat} (h : a ^^^ o = b ^^^ o) : a = b := by
  have := congrArg (· ^^^ o) h; simpa [Nat.xor_assoc] using this

/-- A shift of the owner of round `R` can be read off if that owner was fixed. -/
theorem read_off {j R o e e' : Nat} {c c' : Choice} (hR : 3 ≤ R) (hR' : R ≤ 14) (he : e < 512) (he' : e' < 512)
    (h : owner (2 ^ j) c R = o) (h' : owner (2 ^ j) c' R = o) (heq : act (mk R e) c = act (mk R e') c') : e = e' := by
  have h1 : ∀ e < 512, owner (2 ^ j) (mk R e) R = e := fun e he => by
    rcases Nat.eq_or_lt_of_le hR with rfl | h3
    · exact (mk_three he).2.2.2
    · exact (mk_hi he h3 hR').2.2.2
  have := congrArg (fun c => owner (2 ^ j) c R) heq
  simp only [owner_act _ _ R (by omega), h1 e he, h1 e' he', h, h'] at this
  exact xor_cancel this

/-- Given owners in given rounds, for different signatures. -/
theorem owners_le {q j : Nat} (T : Finset (Nat × Nat)) (hT : ∀ s ∈ T, 3 ≤ s.1 ∧ s.1 ≤ 14) (P : (Fin q → Choice) → Prop)
    (hP : ∀ H, P H → ∀ s ∈ T, ∃ i, owner (2 ^ j) (H i) s.1 = s.2)
    (hdis : ∀ s ∈ T, ∀ s' ∈ T, ∀ c, owner (2 ^ j) c s.1 = s.2 → owner (2 ^ j) c s'.1 = s'.2 → s = s') :
    pb P ≤ q.descFactorial T.card / 512 ^ T.card := by
  let e := T.equivFin
  have h := slots_le (q := q) (k := T.card) (fun _ => 512) (fun y => mk (e.symm y).1.1) (fun y c => owner (2 ^ j) c (e.symm y).1.1 = (e.symm y).1.2)
    P (fun _ => True) (fun H hH y => hP H hH _ (e.symm y).2) (fun y y' c h h' => e.symm.injective (Subtype.ext (hdis _ (e.symm y).2 _ (e.symm y').2 c h h')))
    (fun y c c' a b h h' ha hb heq => read_off (hT _ (e.symm y).2).1 (hT _ (e.symm y).2).2 ha hb h h' heq) (fun _ _ _ _ => trivial)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  have h1 := pb_le_one (q := q) (fun _ => True)
  have : pb P ≤ (q.descFactorial T.card / 512 ^ T.card : ℚ) * pb (fun _ : Fin q → Choice => True) := pb_of_cnt (by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact_mod_cast h)
  exact this.trans (mul_le_of_le_one_right (by positivity) h1)

/-- Groups of the next round below the groups in `A`. -/
def cand (A : Finset Nat) : Finset Nat := (A.image (· % 8) ×ˢ range 8).image fun p => 8 * p.1 + p.2
theorem cand_card (A : Finset Nat) (h : A.card = 4) : (cand A).card ≤ 32 :=
  card_image_le.trans (by rw [card_product, card_range]; have := card_image_le (s := A) (f := (· % 8)); omega)
theorem mem_cand {A : Finset Nat} {o : Nat} (h : o / 8 ∈ A) : o % 64 ∈ cand A :=
  mem_image.mpr ⟨(o / 8 % 8, o % 8), mem_product.mpr ⟨mem_image_of_mem _ h, mem_range.mpr (by omega)⟩, by simp only; omega⟩

/-- Owners needed in round `r`, and in the next round for the full groups `G`. -/
def need1 (r : Nat) (A G : Finset Nat) : Finset (Nat × Nat) := ((A ×ˢ range 8).filter fun p => (8 * p.1 + p.2) % 64 ∉ G).image fun p => (r, 8 * p.1 + p.2)
def need2 (r : Nat) (G : Finset Nat) (f : Nat → Finset Nat) : Finset (Nat × Nat) := (G.sigma f).image fun p => (r + 1, 8 * p.1 + p.2)

theorem need_card (r : Nat) (A G : Finset Nat) (f : Nat → Finset Nat) (hA : A.card = 4) (hf : ∀ g ∈ G, (f g).card = 5 ∧ f g ⊆ range 8) :
    32 + G.card ≤ (need1 r A G ∪ need2 r G f).card := by
  have h1 : 32 ≤ (need1 r A G).card + 4 * G.card := by
    unfold need1
    rw [card_image_of_injOn (fun p hp p' hp' h => by
      simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, Prod.mk.injEq] at hp hp' h
      exact Prod.ext (by omega) (by omega))]
    have := card_filter_add_card_filter_not (s := A ×ˢ range 8) (fun p => (8 * p.1 + p.2) % 64 ∉ G)
    rw [card_product, hA, card_range] at this
    have h2 : ((A ×ˢ range 8).filter fun p => ¬ (8 * p.1 + p.2) % 64 ∉ G).card ≤ (A ×ˢ G).card :=
      card_le_card_of_injOn (fun p => (p.1, (8 * p.1 + p.2) % 64)) (fun p hp => by
        simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, not_not] at hp
        exact mem_coe.mpr (mem_product.mpr ⟨hp.1.1, hp.2⟩)) fun p hp p' hp' h => by
          simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq, Prod.mk.injEq] at hp hp' h
          obtain ⟨h3, h4⟩ := h
          exact Prod.ext h3 (by rw [h3] at h4; omega)
    rw [card_product, hA] at h2
    omega
  have h2 : (need2 r G f).card = 5 * G.card := by
    unfold need2
    rw [card_image_of_injOn (fun p hp p' hp' h => by
      obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, Prod.mk.injEq] at hp hp' h
      have := mem_range.mp ((hf _ hp.1).2 hp.2); have := mem_range.mp ((hf _ hp'.1).2 hp'.2)
      obtain rfl : a = a' := by omega
      obtain rfl : b = b' := by omega
      rfl), card_sigma, sum_congr rfl fun g hg => (hf g hg).1, sum_const, smul_eq_mul, mul_comm]
  have h3 : Disjoint (need1 r A G) (need2 r G f) := disjoint_left.mpr fun s h h' => by
    unfold need1 at h; unfold need2 at h'
    obtain ⟨_, _, rfl⟩ := mem_image.mp h; obtain ⟨_, _, h4⟩ := mem_image.mp h'
    have := congrArg Prod.fst h4; simp only at this; omega
  rw [card_union_of_disjoint h3]; omega

def f4b (q : Nat) : ℚ := 12 * 635376 * (q.descFactorial 32 / 512 ^ 32 + 32 * 56 * q.descFactorial 33 / 512 ^ 33 +
  496 * 56 ^ 2 * q.descFactorial 34 / 512 ^ 34 + 4960 * 56 ^ 3 * q.descFactorial 35 / 512 ^ 35)

theorem f4_witness {S : Set Choice} (h : F4 U S) : ∃ r ∈ Icc 3 14, ∃ A ∈ powersetCard 4 (range 64), ∃ n ∈ range 4, ∃ G ∈ powersetCard n (cand A),
    ∃ f ∈ G.pi fun _ => powersetCard 5 (range 8), (r = 14 → G = ∅) ∧
      ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), opened U S s.1 s.2 := by
  obtain ⟨r0, hr0⟩ := h
  let D := (Icc 3 14).filter fun r => 4 ≤ (fset U S r).card
  have hD : D.Nonempty := ⟨r0, by simp only [D, mem_filter, mem_Icc]; omega⟩
  let r := D.max' hD
  have hr : r ∈ D := D.max'_mem hD
  have hmax : ∀ r', r < r' → r' ≤ 14 → (fset U S r').card ≤ 3 := fun r' h1 h2 => by
    by_contra h3
    have h4 : r' ∈ D := by
      have := (mem_Icc.mp (mem_filter.mp hr).1).1
      simp only [D, mem_filter, mem_Icc]; omega
    exact absurd (D.le_max' r' h4) (by omega)
  obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
  obtain ⟨hr3, hr4⟩ := mem_Icc.mp hr1
  obtain ⟨A, hA, hA4⟩ := exists_subset_card_eq hr2
  have hAf : ∀ g ∈ A, g < 64 ∧ full U S r g := fun g hg => mem_fset.mp (hA hg)
  let G : Finset Nat := if r = 14 then ∅ else (fset U S (r + 1)).filter fun g => g ∈ cand A
  have hG : ∀ g ∈ G, r < 14 ∧ g ∈ fset U S (r + 1) ∧ g ∈ cand A := fun g hg => by
    by_cases h14 : r = 14
    · simp [G, h14] at hg
    · simp only [G, if_neg h14, mem_filter] at hg; exact ⟨by omega, hg⟩
  have hG3 : G.card < 4 := by
    by_cases h14 : r = 14
    · simp [G, h14]
    · have := hmax (r + 1) (by omega) (by omega)
      have : G.card ≤ (fset U S (r + 1)).card := card_le_card fun g hg => (hG g hg).2.1
      omega
  have h5 : ∀ g ∈ G, ∃ t ∈ powersetCard 5 (range 8), ∀ x ∈ t, opened U S (r + 1) (8 * g + x) := fun g hg => by
    obtain ⟨h1, h2, _⟩ := hG g hg
    obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (five_open (by omega) (by omega) (mem_fset.mp h2).2 fun h => hmax _ (by omega) (by omega))
    exact ⟨t, mem_powersetCard.mpr ⟨fun x hx => (mem_filter.mp (ht hx)).1, hc⟩, fun x hx => (mem_filter.mp (ht hx)).2⟩
  choose f hf hfo using h5
  refine ⟨r, hr1, A, mem_powersetCard.mpr ⟨fun g hg => mem_range.mpr (hAf g hg).1, hA4⟩, G.card, mem_range.mpr hG3, G,
    mem_powersetCard.mpr ⟨fun g hg => (hG g hg).2.2, rfl⟩, f, mem_pi.mpr hf, fun h => by simp [G, h], fun s hs => ?_⟩
  rcases mem_union.mp hs with hs | hs
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hp3, hp4⟩ := mem_product.mp hp1
    have hk := (hAf _ hp3).2 p.2 (mem_range.mp hp4)
    by_cases h14 : r = 14
    · show opened U S r _
      rw [h14] at hk ⊢; exact hk
    · by_contra ho
      refine hp2 ?_
      simp only [G, if_neg h14, mem_filter]
      exact ⟨mem_fset.mpr ⟨Nat.mod_lt _ (by decide), full_of (by omega) (by omega) hk ho⟩,
        mem_cand (by rwa [show (8 * p.1 + p.2) / 8 = p.1 by have := mem_range.mp hp4; omega])⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
    rw [dif_pos hp1] at hp2
    exact hfo _ hp1 _ hp2

theorem f4_le (j q : Nat) : pb (fun H : Fin q → Choice => F4 (2 ^ j) (Set.range H)) ≤ f4b q := by
  let w (n : Nat) : ℚ := q.descFactorial (32 + n) / 512 ^ (32 + n)
  have one : ∀ r ∈ Icc 3 14, ∀ A ∈ powersetCard 4 (range 64), ∀ n, ∀ G ∈ powersetCard n (cand A), ∀ f ∈ G.pi fun _ => powersetCard 5 (range 8),
      pb (fun H : Fin q → Choice => (r = 14 → G = ∅) ∧ ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), opened (2 ^ j) (Set.range H) s.1 s.2) ≤ w n := by
    intro r hr A hA n G hG f hf
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    obtain ⟨hG1, rfl⟩ := mem_powersetCard.mp hG
    by_cases hx : r = 14 → G = ∅
    swap
    · have : pb (fun H : Fin q → Choice => (r = 14 → G = ∅) ∧ ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), opened (2 ^ j) (Set.range H) s.1 s.2) = 0 := by
        unfold pb; rw [cnt_zero fun H h => hx h.1, zero_div]
      rw [this]; positivity
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (need_card r A G (fun g => if hg : g ∈ G then f g hg else ∅) (mem_powersetCard.mp hA).2 fun g hg => by
      have := mem_powersetCard.mp (mem_pi.mp hf g hg); simp only [dif_pos hg]; exact ⟨this.2, this.1⟩)
    have hm : ∀ s ∈ T, (s.1 = r ∧ s.2 % 64 ∉ G) ∨ (s.1 = r + 1 ∧ r < 14 ∧ s.2 / 8 ∈ G) := fun s hs => by
      rcases mem_union.mp (hT hs) with h | h
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        exact .inl ⟨rfl, (mem_filter.mp hp).2⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
        rw [dif_pos hp1] at hp2
        have := mem_range.mp ((mem_powersetCard.mp (mem_pi.mp hf _ hp1)).1 hp2)
        refine .inr ⟨rfl, ?_, by simp only; rwa [show (8 * p.1 + p.2) / 8 = p.1 by omega]⟩
        by_contra h14
        rw [hx (by omega)] at hp1; exact absurd hp1 (notMem_empty _)
    have := owners_le (q := q) (j := j) T (fun s hs => by rcases hm s hs with h | h <;> omega)
      (fun H => (r = 14 → G = ∅) ∧ ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), opened (2 ^ j) (Set.range H) s.1 s.2)
      (fun H hH s hs => op_iff.mp (hH.2 s (hT hs))) ?_
    · rwa [hTc] at this
    · intro s hs s' hs' c h1 h2
      have key : ∀ s ∈ T, ∀ s' ∈ T, owner (2 ^ j) c s.1 = s.2 → owner (2 ^ j) c s'.1 = s'.2 → s.1 = r → s'.1 = r + 1 → False := fun s hs s' hs' h1 h2 h3 h4 => by
        have a := (hm s hs).resolve_right (by omega)
        have b := (hm s' hs').resolve_left (by omega)
        have := (dig3 (2 ^ j) c (r := r) (by omega) b.2.1).1
        rw [← h4, h2, ← h3, h1] at this
        exact a.2 (this ▸ b.2.2)
      rcases hm s hs with a | a <;> rcases hm s' hs' with b | b
      · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
      · exact (key s hs s' hs' h1 h2 a.1 b.1).elim
      · exact (key s' hs' s hs h2 h1 b.1 a.1).elim
      · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
  have sum5 : ∀ r ∈ Icc 3 14, ∀ A ∈ powersetCard 4 (range 64),
      pb (fun H : Fin q → Choice => ∃ n ∈ range 4, ∃ G ∈ powersetCard n (cand A), ∃ f ∈ G.pi fun _ => powersetCard 5 (range 8), (r = 14 → G = ∅) ∧
        ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), opened (2 ^ j) (Set.range H) s.1 s.2) ≤
      ∑ n ∈ range 4, ((Nat.choose 32 n : ℚ) * (56 ^ n * w n)) := fun r hr A hA => by
    refine (pb_union (range 4) _ fun H h => h).trans (sum_le_sum fun n _ => ?_)
    refine (pb_union (powersetCard n (cand A)) _ fun H h => h).trans ?_
    have h1 : ∀ G ∈ powersetCard n (cand A), pb (fun H : Fin q → Choice => ∃ f ∈ G.pi fun _ => powersetCard 5 (range 8), (r = 14 → G = ∅) ∧
        ∀ s ∈ need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅), opened (2 ^ j) (Set.range H) s.1 s.2) ≤ 56 ^ n * w n := fun G hG => by
      refine (pb_union (G.pi fun _ => powersetCard 5 (range 8)) _ fun H h => h).trans ((sum_le_sum fun f hf => one r hr A hA n G hG f hf).trans ?_)
      rw [sum_const, card_pi, prod_const, card_powersetCard, card_range, (mem_powersetCard.mp hG).2, nsmul_eq_mul]
      exact le_of_eq (by norm_num [Nat.choose])
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.choose_le_choose n (cand_card A (mem_powersetCard.mp hA).2)
  refine (pb_union (Icc 3 14) _ fun H h => f4_witness h).trans ?_
  refine (sum_le_sum fun r hr => (pb_union (powersetCard 4 (range 64)) _ fun H h => h).trans (sum_le_sum fun A hA => sum5 r hr A hA)).trans ?_
  rw [sum_const, sum_const, card_powersetCard, card_range, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
  refine le_of_eq ?_
  rw [show Nat.choose 64 4 = 635376 by decide +kernel]
  simp only [sum_range_succ, sum_range_zero, w, f4b, show Nat.choose 32 0 = 1 by rfl, show Nat.choose 32 1 = 32 by decide +kernel,
    show Nat.choose 32 2 = 496 by decide +kernel, show Nat.choose 32 3 = 4960 by decide +kernel]
  push_cast
  ring

end ShrincsGolfCandidate.CodeW.Fire
