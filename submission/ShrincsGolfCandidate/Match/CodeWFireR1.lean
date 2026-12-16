-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWFireF4

/-! # Firewall: rounds 2 to 12 (`CodeWFireY.lean`, copy of `S2795/FireY.lean`)

Sibling `B` of round `m` is known but not opened. Signatures below its children have leaf `B` in round `m`, so they have no part in the
rest of the coverage, and their last two owner symbols can be shifted. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

variable {ι : Type*} {j : Nat} {t : Aim}

theorem mk_gen {U R e : Nat} (he : e < 512) (h : 3 ≤ R) (h' : R ≤ 14) : (∀ r, r + 3 ≤ R → owner U (mk R e) r = 0) ∧
    owner U (mk R e) (R - 2) = (if R = 3 then e / 128 else e / 64) ∧ owner U (mk R e) (R - 1) = e / 8 ∧ owner U (mk R e) R = e := by
  rcases Nat.eq_or_lt_of_le h with rfl | h3
  · have := mk_three (U := U) he
    exact ⟨fun r hr => by obtain rfl : r = 0 := by omega
                          exact this.1, by simpa using this.2.1, this.2.2.1, this.2.2.2⟩
  · rw [if_neg (by omega)]; exact mk_hi he h3 h'

theorem mk_leaf0 (R e r : Nat) (hr : r < 15) (h : R ≤ r ∨ r + 3 < R) : (mk R e).leaf r = 0 := by
  rw [mk_leaf _ _ _ hr, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_mod]

theorem owner_same {s c : Choice} {r : Nat} (hr : r ≤ 15) (h : owner (2 ^ j) s r = 0) : owner (2 ^ j) (act s c) r = owner (2 ^ j) c r := by
  rw [owner_act s c r hr, h, Nat.zero_xor]
theorem leaf_same {s c : Choice} {r : Nat} (h : s.leaf r = 0) : (act s c).leaf r = c.leaf r := by rw [leaf_act, h, Nat.zero_xor]

/-- Relevant owners for sibling `B` of round `m`. -/
def RelY (m B r o : Nat) : Prop :=
  (r = m → 0 < o ∧ o < 8) ∧ (r = m + 1 → o < 8 ∧ o ≠ B) ∧ (r = m + 2 → o < 64 ∧ o / 8 ≠ B) ∧ (r = m + 3 → o / 64 ≠ B)

theorem meets_top (c : Choice) (h : t.val.leaf 1 = 0) (d : Nat) (h1 : 8 ≤ c.leaf 1) : Fixed.test t.sz t.book 1 d t c ↔ d = 0 := by
  have := leaf_lt c 1
  rw [roundL_lo (by omega)] at this
  unfold Fixed.test agr
  rw [h, roundL_lo (by omega)]
  rcases d with _ | d
  · have : 1 ≤ c.leaf 1 / 2 ^ 3 := by omega
    simp only [Nat.sub_zero, Nat.zero_div, Nat.zero_add, Nat.reduceSub, iff_true]
    exact ⟨by omega, .inl (by omega)⟩
  · simp only [Nat.zero_div, Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false, not_and]
    intro h2
    exfalso
    have : 2 ^ (4 - (d + 1)) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    rcases Nat.div_eq_zero_iff.mp h2.symm with h3 | h3
    · exact absurd h3 (by positivity)
    · exact absurd (lt_of_lt_of_le h3 this) (by omega)

theorem kpY {m B e : Nat} (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) (hB : 0 < B ∧ B < 8) (he : e < 64) {c : Choice}
    (h1 : owner (2 ^ j) c (m + 1) % 8 = B) (h2 : owner (2 ^ j) c (m + 1) ≠ B) (h3 : 8 ≤ e → owner (2 ^ j) c (m + 1) % 64 = B) :
    Kp (2 ^ j) t no2 (RelY m B) c (act (mk (m + 1) e) c) := by
  obtain ⟨a0, a1, a2, a3⟩ := mk_gen (U := 2 ^ j) (R := m + 1) (e := e) (by omega) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := mk_late (U := 2 ^ j) (R := m + 1) (e := e) (by omega) a3
  have s0 := dig3 (2 ^ j) c (r := m) (by omega) (by omega)
  have s1 : owner (2 ^ j) c (m + 2) / 8 = owner (2 ^ j) c (m + 1) % 64 ∧ _ := dig3 (2 ^ j) c (r := m + 1) (by omega) (by omega)
  have lt := fun r (h : 0 < r) => owner_lt (2 ^ j) c h
  have z1 : owner (2 ^ j) (mk (m + 1) e) (m - 1) = 0 := by
    have : owner (2 ^ j) (mk (m + 1) e) (m - 1) = _ := a1
    rw [this]; split_ifs <;> omega
  have ow : ∀ r ≤ 14, r < m ∨ m + 4 ≤ r → owner (2 ^ j) (act (mk (m + 1) e) c) r = owner (2 ^ j) c r := fun r hr h => by
    refine owner_same (by omega) ?_
    rcases h with h | h
    · rcases Nat.lt_or_ge r (m - 1) with h' | h'
      · exact a0 r (by omega)
      · obtain rfl : r = m - 1 := by omega
        exact z1
    · have := b3 (r - (m + 4)) (by omega)
      rwa [show m + 1 + 3 + (r - (m + 4)) = r by omega] at this
  have z2 : e < 8 → owner (2 ^ j) (act (mk (m + 1) e) c) m = owner (2 ^ j) c m := fun h => by
    refine owner_same (by omega) ?_
    have : owner (2 ^ j) (mk (m + 1) e) m = _ := a2
    omega
  have lf : ∀ r ≤ 14, r < m - 1 ∨ m + 1 ≤ r → (act (mk (m + 1) e) c).leaf r = c.leaf r := fun r hr h => by
    refine leaf_same ?_
    rcases h with h | h
    · rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
      split_ifs with h5
      · have h6 := roundL_mid (r := r + 2) (by omega) (by omega)
        have : 3 ≤ roundL (r + 1) := by unfold roundL; split_ifs <;> omega
        have : 2 ^ 6 ≤ 2 ^ (roundL (r + 1) + roundL (r + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
      · exact Nat.zero_mod _
    · exact mk_leaf0 _ _ _ (by omega) (by omega)
  have s2 : m + 2 < 14 → owner (2 ^ j) c (m + 3) / 8 = owner (2 ^ j) c (m + 2) % 64 ∧ _ := fun h => dig3 (2 ^ j) c (r := m + 2) (by omega) h
  have l1 := lt (m + 1) (by omega)
  have l0 := lt m (by omega)
  -- round `m - 1`
  have key : owner (2 ^ j) c (m - 1) = 0 → 8 ≤ e → m = 2 ∧ c.leaf 1 = 8 := fun h h' => by
    have h3 := h3 h'
    rcases Nat.eq_or_lt_of_le hm with rfl | h4
    · have := dig4 (2 ^ j) c (r := 1) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this h h2 s0 h3
      refine ⟨rfl, ?_⟩
      omega
    · exfalso
      have := dig3 (2 ^ j) c (r := m - 1) (by omega) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      omega
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => ?_, lf 14 le_rfl (by omega), rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : r < m ∨ m + 4 ≤ r
    · rw [ow r hr' hx, ho]
    · have : r = m ∨ r = m + 1 ∨ r = m + 2 ∨ r = m + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · by_cases h8 : e < 8
        · rw [z2 h8, ho]
        · have := r1 rfl; have := h3 (by omega); omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; have := s2 (by omega); omega
  · by_cases hx : r < m ∨ m + 4 ≤ r
    · rw [ow r (by omega) hx]
      refine ⟨h0, ?_⟩
      by_cases hl : r < m - 1 ∨ m + 1 ≤ r
      · exact (fixed_congr (lf r (by omega) hl) rfl d).mpr hme
      · obtain rfl : r = m - 1 := by omega
        by_cases h8 : e < 8
        · refine (fixed_congr (leaf_same ?_) rfl d).mpr hme
          rw [mk_leaf _ _ _ (by omega), if_neg (by omega), if_pos (by omega), roundL_mid (r := m - 1 + 1) (by omega) (by omega),
            Nat.div_eq_of_lt (by omega), Nat.zero_mod]
        · obtain ⟨rfl, hl8⟩ := key h0 (by omega)
          have h9 : (act (mk (2 + 1) e) c).leaf 1 = e / 8 ^^^ 8 := by
            rw [leaf_act, hl8]; congr 1
            have : (mk 3 e).leaf 1 = e / 8 % 16 := mk_leaf 3 e 1 (by omega)
            rw [show 2 + 1 = 3 from rfl, this]; omega
          have h10 : 8 ≤ e / 8 ^^^ 8 := by
            have : ∀ y < 8, 8 ≤ y ^^^ 8 := by decide
            exact this _ (by omega)
          exact (meets_top _ (ht.leaf 1) d (by omega)).mpr ((meets_top _ (ht.leaf 1) d (by omega)).mp hme)
    · exfalso
      have : r = m ∨ r = m + 1 ∨ r = m + 2 ∨ r = m + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · have := s2 (by omega); omega
  · by_cases hx : 14 < m ∨ m + 4 ≤ 14
    · rw [ow 14 le_rfl hx, h0]
    · exfalso
      have : 14 = m + 2 ∨ 14 = m + 3 := by omega
      rcases this with h | h
      · rw [h] at h0; omega
      · have := s2 (by omega); rw [h] at h0; omega

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: one sibling of rounds 2 to 12 (`CodeWFireYs.lean`, copy of `S2795/FireYs.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {U : Nat} {t : Aim}

theorem blk_lt {L d x : Nat} (h : blk L d x) : x < 2 ^ (L - d) := by
  have h1 : 0 / 2 ^ (L - d) = x / 2 ^ (L - d) := h.1
  rw [Nat.zero_div] at h1
  exact (Nat.div_eq_zero_iff.mp h1.symm).resolve_left (by positivity)
theorem blk_ge {L d x : Nat} (h : blk L d x) : 2 ^ (L - (d + 1)) ≤ x := by
  by_contra h1
  exact h.2 (show 0 / _ = x / _ by rw [Nat.zero_div, Nat.div_eq_of_lt (by omega)])

theorem L16 (r : Nat) : 2 ^ roundL r ≤ 16 := Nat.pow_le_pow_right (by decide) (roundL_le r).2

/-- A sibling that is opened as soon as it is known can be counted as processed. -/
theorem St.next {c e0 e1 m B : Nat} {H : ι → Choice} (h : St U t c e0 e1 H) (hc : c = 16 * m + B) (hB : B < 16) (hm : m < 14)
    (ho : known U (Set.range H) (m + 1) B → opened U (Set.range H) (m + 1) B) : St U t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos ⟨by have := hp.1; omega, hp.2⟩]; exact h3
    · rw [if_neg hp] at h3
      split_ifs with hp'
      · have : 16 * r + x = c := by
          by_contra h5; exact hp ⟨by have := hp'.1; omega, hp'.2⟩
        obtain rfl : r = m := by omega
        obtain rfl : x = B := by omega
        exact ho h3
      · exact h3

theorem St.prev {c c' e0 e1 e0' e1' : Nat} {H : ι → Choice} (hc : c ≤ c') (h0 : e0 ≤ e0') (h1 : e1 ≤ e1') (h : St U t c' e0' e1' H) : St U t c e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h2 | h2 | ⟨h2, h3⟩
  · exact .inl h2
  · exact .inr (.inl h2)
  · refine .inr (.inr ⟨fun ha => h2 (by unfold ao at *; omega), fun x hx hb => .inr ?_⟩)
    have h4 := (h3 x hx hb).resolve_left id
    by_cases a : pr c' r x
    · rw [if_pos a] at h4
      split_ifs
      · exact h4
      · exact opened_known (by omega) h4
    · rw [if_neg a] at h4
      rw [if_neg fun b => a ⟨by have := b.1; omega, b.2⟩]
      exact h4

/-- Owner `x` in round `R`: every 512th signature. -/
theorem card_owner (j R x : Nat) (hR : 3 ≤ R) (hR' : R ≤ 14) (hx : x < 512) :
    Fintype.card Choice ≤ 512 * gc fun f => owner (2 ^ j) f R = x := by
  have lt : ∀ f : Choice, owner (2 ^ j) f R ^^^ x < 512 := fun f => Nat.xor_lt_two_pow (n := 9) (owner_lt _ f (by omega)) hx
  refine card_fresh (D := Fin 512) 512 (Fintype.card_fin _) (fun f => owner (2 ^ j) f R = x) (fun f => act (mk R (owner (2 ^ j) f R ^^^ x)) f)
    (fun f => ⟨owner (2 ^ j) f R, owner_lt _ f (by omega)⟩) (fun f => ?_) (fun f f' h h' => ?_)
  · rw [owner_act _ _ R (by omega), (mk_gen (lt f) hR hR').2.2.2, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Fin.mk.injEq] at h; rw [h] at h'; exact act_inj _ h'

/-- Five signatures with different leaves, from five opened owners of a group. -/
theorem five_sig {q j r g : Nat} {H : Fin q → Choice} (hr : 2 ≤ r) (hr' : r < 14)
    (h : 5 ≤ ((range 8).filter fun x => opened (2 ^ j) (Set.range H) (r + 1) (8 * g + x)).card) :
    5 ≤ (univ.filter fun i => owner (2 ^ j) (H i) r % 64 = g).card := by
  refine h.trans ?_
  have : ∀ x ∈ (range 8).filter fun x => opened (2 ^ j) (Set.range H) (r + 1) (8 * g + x), ∃ i, owner (2 ^ j) (H i) (r + 1) = 8 * g + x :=
    fun x hx => op_iff.mp (mem_filter.mp hx).2
  have : Nonempty (Fin q) := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((range 8).filter fun x => opened (2 ^ j) (Set.range H) (r + 1) (8 * g + x)).card)
    exact ⟨(this x hx).choose⟩
  choose! f hf using ‹∀ x ∈ _, ∃ i, _›
  refine card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy hxy => ?_
  · have h1 := hf x hx
    have h2 := (dig3 (2 ^ j) (H (f x)) hr hr').1
    have := mem_range.mp (mem_filter.mp hx).1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    omega
  · have h1 := hf x hx; have h2 := hf y hy
    rw [hxy] at h1; omega

theorem xor_mod64 {a b o o' B : Nat} (ha : a < 64) (hb : b < 64) (h : o % 64 = B) (h' : o' % 64 = B) (he : a ^^^ o = b ^^^ o') : a = b := by
  have := congrArg (· % 2 ^ 6) he
  simp only [Nat.xor_mod_two_pow] at this
  rw [show 2 ^ 6 = 64 from rfl, h, h', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact xor_cancel this
theorem xor_mod8 {a b o o' B : Nat} (ha : a < 8) (hb : b < 8) (h : o % 8 = B) (h' : o' % 8 = B) (he : a ^^^ o = b ^^^ o') : a = b := by
  have := congrArg (· % 2 ^ 3) he
  simp only [Nat.xor_mod_two_pow] at this
  rw [show 2 ^ 3 = 8 from rfl, h, h', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact xor_cancel this

theorem not_f4 {S : Set Choice} (h : ¬ F4 U S) {r : Nat} (h1 : 3 ≤ r) (h2 : r ≤ 14) : (fset U S r).card ≤ 3 := by
  by_contra h3; exact h ⟨r, h1, h2, by omega⟩

theorem stepY {q j m B : Nat} (ht : Zt t) (hm : 2 ≤ m) (hm' : m ≤ 12) (hB : 0 < B ∧ B < 8) {b : ℚ}
    (hb : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true true 64 8 (n y) ≤ b) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B) 2 1 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H) +
      f4b q + b * 512 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H) := by
  let P (H : Fin q → Choice) : Prop := St (2 ^ j) t (16 * m + B) 2 1 H ∧ ¬ F4 (2 ^ j) (Set.range H) ∧
    ¬ opened (2 ^ j) (Set.range H) (m + 1) B ∧ known (2 ^ j) (Set.range H) (m + 1) B
  let HS (r x : Nat) : Prop := r = m ∧ x = B
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr (16 * m + B)) (ao 2 1) no2 HS H
  have h0 : 0 ≤ b := (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb (fun _ => 0) (by simp))
  have h1 : pb P ≤ b * pb P' := by
    refine pb_of_cnt (classes_le (m + 1) 64 8 (by decide) (by decide) (fun y : Fin 8 => y.val) Fin.val_injective (fun c => c.leaf (m + 1))
      (fun _ => true) (fun _ => true) (fun _ c => owner (2 ^ j) c (m + 1) % 64 = B ∧ owner (2 ^ j) c (m + 1) ≠ B)
      (fun _ c => owner (2 ^ j) c (m + 1) % 8 = B ∧ owner (2 ^ j) c (m + 1) ≠ B) P P' b ?_ ?_ ?_ ?_ ?_ hb)
    · rintro H ⟨-, hF, ho, hk⟩ y
      have hne : ∀ i, owner (2 ^ j) (H i) (m + 1) ≠ B := fun i hi => ho (op_iff.mpr ⟨i, hi⟩)
      have hf := full_of (by omega) (by omega) hk ho
      rw [Nat.mod_eq_of_lt (by omega)] at hf
      by_cases hy : opened (2 ^ j) (Set.range H) (m + 1 + 1) (8 * B + y.val)
      · obtain ⟨i, hi⟩ := op_iff.mp hy
        have := dig3 (2 ^ j) (H i) (r := m + 1) (by omega) (by omega)
        exact .inl ⟨rfl, i, by have := y.2; omega, by have := y.2; omega, hne i⟩
      · refine .inr ⟨rfl, ?_⟩
        have h14 : m + 2 < 14 := by
          by_contra h14
          have : m + 1 + 1 = 14 := by omega
          have h2 := hf y.val y.2
          rw [this] at h2 hy; exact hy h2
        have h3 := full_of (by omega) h14 (hf y.val y.2) hy
        rw [Nat.mod_eq_of_lt (by have := y.2; omega)] at h3
        have h4 := five_sig (by omega) h14 (five_open (by omega) (by omega) h3 fun h => not_f4 hF (by omega) (by omega))
        refine h4.trans (card_le_card fun i hi => ?_)
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        have h5 : owner (2 ^ j) (H i) (m + 2) / 8 = owner (2 ^ j) (H i) (m + 1) % 64 ∧ owner (2 ^ j) (H i) (m + 2) % 8 = _ ∧ _ :=
          dig3 (2 ^ j) (H i) (r := m + 1) (by omega) (by omega)
        have := y.2
        exact ⟨by omega, by omega, hne i⟩
    · intro y c e _
      exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c (m + 1)) heq
      simp only [owner_act _ _ (m + 1) (by omega)] at this
      rw [(mk_gen (by omega) (by omega) (by omega)).2.2.2, (mk_gen (by omega) (by omega) (by omega)).2.2.2] at this
      exact xor_mod64 he he' h.1 h'.1 this
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c (m + 1)) heq
      simp only [owner_act _ _ (m + 1) (by omega)] at this
      rw [(mk_gen (by omega) (by omega) (by omega)).2.2.2, (mk_gen (by omega) (by omega) (by omega)).2.2.2] at this
      exact xor_mod8 he he' h.1 h'.1 this
    · rintro H ⟨hS, -, -, -⟩ e he
      refine Cv.keep (Rel := RelY m B) (m + 1) hS (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact kpY ht hm hm' hB h' (by omega) h.2 fun _ => h.1
        · exact kpY ht hm hm' hB (by omega) h.1 h.2 fun h3 => by omega
      · intro r hr hr' o hR _ _ x hx
        rw [roundL_mid (by omega) hr'] at hx
        have hc : child r o x = (o * 8 + x) % 512 := by unfold child; rw [roundL_mid (by omega) hr']; rfl
        obtain ⟨-, r2, r3, r4⟩ := hR
        rw [hc]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · omega
        · omega
        · have := r2 (by omega); omega
        · have := r3 (by omega); omega
      · intro r hr d hd _ ha x hx hbk
        have hx0 := not_blk_zero hbk
        have hx8 : r = 1 → x < 8 := fun h => by
          subst h
          have h2 := blk_lt hbk
          rw [roundL_lo (by omega)] at h2
          have : 1 ≤ d := by by_contra h3; exact ha (.inr ⟨rfl, by omega⟩)
          exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ (4 - d) ≤ 2 ^ 3)
        have hx16 := L16 r
        have hx3 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
        by_cases hBx : r = m ∧ x = B
        · exact .inl hBx
        refine .inr ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
        · by_cases h1 : r = 1
          · have := hx8 h1; omega
          · have := hx3 (by omega); omega
        · have := hx3 (by omega); omega
        · have := hx3 (by omega); omega
        · have := hx3 (by omega); omega
        · by_cases h : m ≤ r
          · exact .inr (by omega)
          · exact .inl ⟨by omega, fun h1 => by have := hx8 h1.1; omega⟩
  have h2 : pb P' ≤ (512 : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H) := by
    refine fresh_le (K := 512) _ (card_owner j (m + 1) B (by omega) (by omega) (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ _ _ _ x hx h => ?_) (fun r d h => .inl h) (fun _ _ _ _ h => h.elim) (fun r _ x _ h => by rw [h.1, h.2]; exact hf)
    by_cases hp : pr (16 * m + B) r x
    · exact .inl hp
    · refine .inr ?_
      have : 16 * r + x = 16 * m + B := by
        by_contra h5; exact hp ⟨by have := h.1; omega, h.2⟩
      have := L16 r
      exact ⟨by omega, by omega⟩
  calc _ ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H ∨ F4 (2 ^ j) (Set.range H)) + pb P := pb_or fun H hH => by
        by_cases hF : F4 (2 ^ j) (Set.range H)
        · exact .inl (.inr hF)
        by_cases ho : known (2 ^ j) (Set.range H) (m + 1) B ∧ ¬ opened (2 ^ j) (Set.range H) (m + 1) B
        · exact .inr ⟨hH, hF, ho.2, ho.1⟩
        · exact .inl (.inl (St.next hH rfl (by omega) (by omega) fun hk => by by_contra h; exact ho ⟨hk, h⟩))
    _ ≤ _ := by
        have a := pb_or (q := q) (P := fun H : Fin q → Choice => St (2 ^ j) t (16 * m + B + 1) 2 1 H ∨ F4 (2 ^ j) (Set.range H)) (fun H h => h)
        have c := f4_le j q
        have d := mul_le_mul_of_nonneg_left h2 h0
        push_cast at d
        linarith

end ShrincsGolfCandidate.CodeW.Fire

/-! # Firewall: siblings of round 1 (`CodeWFireR1.lean`, copy of `S2795/FireR1.lean`)

Sibling `B` of round 1 (not 0 or 8) is known but not opened. If no group below `B % 8` is full, eight signatures open its children, and
they can be shifted as in later rounds. Otherwise give up round 1 and add a signature that agrees with the target there. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW

theorem agr_fin : ∀ (l : Fin 16) (a : Fin 4) (d : Fin 5), l.val % 4 = 0 → l.val ≠ 0 →
    (0 / 2 ^ (4 - d.val) = (a.val ^^^ l.val) / 2 ^ (4 - d.val) ↔ 0 / 2 ^ (4 - d.val) = l.val / 2 ^ (4 - d.val)) := by decide +kernel
theorem agr_shift (l : Nat) (hl : l < 16) (h4 : l % 4 = 0) (h0 : l ≠ 0) (a : Nat) (ha : a < 4) (d : Nat) (hd : d < 5) :
    agr 4 d 0 (a ^^^ l) ↔ agr 4 d 0 l := agr_fin ⟨l, hl⟩ ⟨a, ha⟩ ⟨d, hd⟩ h4 h0

open Finset
open scoped Classical

variable {j : Nat} {t : Aim}

def RelA (B r o : Nat) : Prop :=
  (r = 1 → 0 < o ∧ o < 4) ∧ (r = 2 → o < 16 ∧ o ≠ B) ∧ (r = 3 → o < 128 ∧ o / 8 ≠ B) ∧ (r = 4 → o / 64 ≠ B % 8)
/-- Below the target's owner of round 2 only. -/
def RelB (r o : Nat) : Prop := (r = 1 → 0 < o ∧ o < 4) ∧ r ≠ 2 ∧ (r = 3 → o < 8) ∧ (r = 4 → o < 64)

theorem RelB.toA {B r o : Nat} (hB : B % 8 ≠ 0) (h : RelB r o) : RelA B r o :=
  ⟨h.1, fun h2 => absurd h2 h.2.1, fun h3 => by have := h.2.2.1 h3; omega, fun h3 => by have := h.2.2.2 h3; omega⟩

theorem Kp.mono {U : Nat} {HL HL' Rel Rel' : Nat → Nat → Prop} {c c' : Choice} (h : Kp U t HL Rel c c') (h1 : ∀ r d, HL r d → HL' r d)
    (h2 : ∀ r o, Rel' r o → Rel r o) : Kp U t HL' Rel' c c' :=
  ⟨fun r o a b hr => h.rel r o a b (h2 r o hr), fun r hr d hd hl => h.a r hr d hd fun x => hl (h1 r d x), h.a14, h.l14, h.wd⟩

theorem mk2_late {U e : Nat} (he : e < 512) (hU : 2 ≤ U) : owner U (mk 2 e) 3 = e % 64 * 8 ∧ owner U (mk 2 e) 4 = e % 8 * 64 ∧
    ∀ r, 5 ≤ r → r ≤ 14 → owner U (mk 2 e) r = 0 := by
  obtain ⟨b1, b2, b3⟩ := mk_late (U := U) (R := 2) (e := e) le_rfl (mk_two he hU).2.2
  refine ⟨b1 (by omega), b2 (by omega), fun r h h' => ?_⟩
  have := b3 (r - 5) (by omega)
  rwa [show 2 + 3 + (r - 5) = r by omega] at this

theorem kpA {B e : Nat} (hj : 1 ≤ j) (ht : Zt t) (hB : B % 8 ≠ 0 ∧ B < 16) (he : e < 64) {c : Choice}
    (h1 : owner (2 ^ j) c 2 % 64 = B) (h2 : owner (2 ^ j) c 2 ≠ B) : Kp (2 ^ j) t no2 (RelA B) c (act (mk 2 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  obtain ⟨a0, a1, a2⟩ := mk_two (U := 2 ^ j) (e := e) (by omega) hU
  obtain ⟨b1, b2, b3⟩ := mk2_late (U := 2 ^ j) (e := e) (by omega) hU
  have s0 := dig4 (2 ^ j) c (r := 0) (by omega)
  have s1 := dig4 (2 ^ j) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  have s3 := dig3 (2 ^ j) c (r := 3) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have l1 := owner_lt (2 ^ j) c (r := 1) (by omega)
  have l2 := owner_lt (2 ^ j) c (r := 2) (by omega)
  have o0 : owner (2 ^ j) (act (mk 2 e) c) 0 = owner (2 ^ j) c 0 := owner_same (by omega) (by omega)
  have o5 : ∀ r, 5 ≤ r → r ≤ 14 → owner (2 ^ j) (act (mk 2 e) c) r = owner (2 ^ j) c r := fun r h h' => owner_same (by omega) (b3 r h h')
  have lf : ∀ r, 2 ≤ r → r ≤ 14 → (act (mk 2 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd _ h0 hme => ?_, fun h0 => by rw [o5 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hR
    by_cases hx : 5 ≤ r
    · rw [o5 r hx hr', ho]
    · exfalso
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · have := r3 rfl; omega
      · have := r4 rfl; omega
  · by_cases hx : 5 ≤ r
    · rw [o5 r hx (by omega)]; exact ⟨h0, (fixed_congr (lf r (by omega) (by omega)) rfl d).mpr hme⟩
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by rw [o0, h0], ?_⟩
        rw [roundL_lo (by omega)] at hd
        have e1 : (act (mk 2 e) c).leaf 0 = e / 16 ^^^ c.leaf 0 := by
          rw [leaf_act, show (mk 2 e).leaf 0 = e / 16 % 16 from mk_leaf 2 e 0 (by omega)]; congr 1; omega
        have k := agr_shift (c.leaf 0) (by omega) (by omega) (by omega) (e / 16) (by omega)
        unfold Fixed.test at hme ⊢
        rw [roundL_lo (by omega), ht.leaf, fixed_act] at *
        rw [e1, k d (by omega), k (d + 1) (by omega)]
        exact hme
      · omega
      · omega
      · omega
      · omega

theorem kpI {b e : Nat} (hj : 1 ≤ j) (hb : b ≠ 0) (he : e < 8) {c : Choice} (h1 : owner (2 ^ j) c 2 % 8 = b) :
    Kp (2 ^ j) t (fun r _ => r = 1) RelB c (act (mk 2 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  obtain ⟨a0, a1, a2⟩ := mk_two (U := 2 ^ j) (e := e) (by omega) hU
  obtain ⟨b1, b2, b3⟩ := mk2_late (U := 2 ^ j) (e := e) (by omega) hU
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  have s3 := dig3 (2 ^ j) c (r := 3) (by omega) (by omega)
  simp only [Nat.reduceAdd] at s2 s3
  have o0 : owner (2 ^ j) (act (mk 2 e) c) 0 = owner (2 ^ j) c 0 := owner_same (by omega) (by omega)
  have o1 : owner (2 ^ j) (act (mk 2 e) c) 1 = owner (2 ^ j) c 1 := owner_same (by omega) (by omega)
  have o5 : ∀ r, 5 ≤ r → r ≤ 14 → owner (2 ^ j) (act (mk 2 e) c) r = owner (2 ^ j) c r := fun r h h' => owner_same (by omega) (b3 r h h')
  have lf : ∀ r ≠ 1, r ≤ 14 → (act (mk 2 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (by
    by_cases h0 : r = 0
    · subst h0; rw [show (mk 2 e).leaf 0 = e / 16 % 16 from mk_leaf 2 e 0 (by omega)]; omega
    · exact mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d hd hl h0 hme => ?_, fun h0 => by rw [o5 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨-, r2, r3, r4⟩ := hR
    by_cases hx : 5 ≤ r
    · rw [o5 r hx hr', ho]
    · have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [o1, ho]
      · exact absurd rfl r2
      · have := r3 rfl; omega
      · have := r4 rfl; omega
  · refine ⟨?_, (fixed_congr (lf r hl (by omega)) rfl d).mpr hme⟩
    by_cases hx : 5 ≤ r
    · rw [o5 r hx (by omega), h0]
    · have : r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [o0, h0]
      · omega
      · omega
      · omega

/-- Owner `x` in round 2. -/
theorem card_owner2 (hj : 1 ≤ j) (x : Nat) (hx : x < 512) : Fintype.card Choice ≤ 512 * gc fun f => owner (2 ^ j) f 2 = x := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have lt : ∀ f : Choice, owner (2 ^ j) f 2 ^^^ x < 512 := fun f => Nat.xor_lt_two_pow (n := 9) (owner_lt _ f (by omega)) hx
  refine card_fresh (D := Fin 512) 512 (Fintype.card_fin _) (fun f => owner (2 ^ j) f 2 = x) (fun f => act (mk 2 (owner (2 ^ j) f 2 ^^^ x)) f)
    (fun f => ⟨owner (2 ^ j) f 2, owner_lt _ f (by omega)⟩) (fun f => ?_) (fun f f' h h' => ?_)
  · rw [owner_act _ _ 2 (by omega), (mk_two (lt f) hU).2.2, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Fin.mk.injEq] at h; rw [h] at h'; exact act_inj _ h'

/-- Agreement with the target in round 1: owner, leaf, word. -/
def same1 (j : Nat) (t f : Choice) : Prop := owner (2 ^ j) f 1 = 0 ∧ f.leaf 1 = 0 ∧ f.wd 1 = t.wd 1

theorem o1_lt (j : Nat) (f : Choice) : owner (2 ^ j) f 1 / 16 < 2 ^ j := by
  have := (dig4 (2 ^ j) f (r := 0) (by omega)).1
  simp only [Nat.zero_add] at this
  have h : owner (2 ^ j) f 0 < 2 ^ j := Nat.mod_lt _ (by positivity)
  omega

theorem zero1 (j : Nat) (f : Choice) : owner (2 ^ j) (act (mk 1 (owner (2 ^ j) f 1)) f) 1 = 0 := by
  have h := owner_lt (2 ^ j) f (r := 1) (by omega)
  rw [owner_act _ _ 1 (by omega), (mk_one (by omega) (o1_lt j f)).2.1, Nat.mod_eq_of_lt h, Nat.xor_self]

theorem card_same1 (j : Nat) (t : Choice) : Fintype.card Choice ≤ 512 * 16 * 512 * gc (same1 j t) := by
  let g (f : Choice) : Choice := let c := act (mk 1 (owner (2 ^ j) f 1)) f
    ⟨c.u, Function.update c.lf 1 0, Function.update c.wd 1 (t.wd 1)⟩
  refine card_fresh (D := Fin 512 × Fin 16 × Fin 512) (512 * 16 * 512) (by simp [Fintype.card_prod, Fintype.card_fin]) (same1 j t) g
    (fun f => (⟨owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩, f.lf 1, f.wd 1)) (fun f => ⟨?_, ?_, ?_⟩) (fun f f' h h' => ?_)
  · exact zero1 j f
  · show ((Function.update (act (mk 1 (owner (2 ^ j) f 1)) f).lf 1 0) 1).val = 0
    simp
  · show Function.update (act (mk 1 (owner (2 ^ j) f 1)) f).wd 1 (t.wd 1) 1 = t.wd 1
    simp
  · have h1 : owner (2 ^ j) f 1 = owner (2 ^ j) f' 1 := congrArg (fun x => x.1.val) h
    have h2 : f.lf 1 = f'.lf 1 := congrArg (fun x => x.2.1) h
    have h3 : f.wd 1 = f'.wd 1 := congrArg (fun x => x.2.2) h
    simp only [g, h1, Choice.mk.injEq] at h'
    refine act_inj (mk 1 (owner (2 ^ j) f' 1)) ?_
    have e1 : (act (mk 1 (owner (2 ^ j) f' 1)) f).lf = (act (mk 1 (owner (2 ^ j) f' 1)) f').lf := funext fun r => by
      by_cases hr : r = 1
      · subst hr; show fx _ (f.lf 1) = fx _ (f'.lf 1); rw [h2]
      · have := congrFun h'.2.1 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    have e2 : f.wd = f'.wd := funext fun r => by
      by_cases hr : r = 1
      · subst hr; exact h3
      · have := congrFun h'.2.2 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    exact (Choice.mk.injEq ..).mpr ⟨h'.1, e1, e2⟩

theorem meets_same {t : Choice} {r d : Nat} {f : Choice} (ht : Zt t) (hr : r < 15) (hl : f.leaf r = 0) (hw : f.wd ⟨r, hr⟩ = t.wd ⟨r, hr⟩) : meets r d t f := by
  refine ⟨by rw [ht.leaf, hl]; rfl, .inr (le_of_eq ?_)⟩
  unfold Choice.digit Choice.digits; rw [dif_pos hr, dif_pos hr, hw]

end ShrincsGolfCandidate.CodeW.Fire
