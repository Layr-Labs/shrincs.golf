import ShrincsGolfCandidate.Match.CodeWFireY
import ShrincsGolfCandidate.Match.CodeWFireF4

/-! # Firewall: one sibling of rounds 2 to 12 (`CodeWFireYs.lean`, copy of `S2795/FireYs.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {U : Nat} {t : Choice}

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
