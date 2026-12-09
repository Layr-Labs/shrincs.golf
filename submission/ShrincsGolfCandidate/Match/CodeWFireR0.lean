import ShrincsGolfCandidate.Match.CodeWFireR1s
import Mathlib.Data.Finset.Sort

/-! # Firewall: round 0 (`CodeWFireR0.lean`, copy of `S2795/FireR0.lean`)

A sibling of round 0 has 16 children. At most three of them can rely on a full group, so 12 signatures with harmless owners remain.
With 64 round-0 owners the twin owner can open children of the target's owner; the two large levels are handled first. -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

/-! ### The two large levels, from the twin owner -/

def RelT (b r o : Nat) : Prop := (r = 1 → o < 16 ∧ ¬ (b ≤ o ∧ o < 2 * b)) ∧ (r = 2 → o < 16) ∧ (r = 3 → o < 128)

theorem mk1_late {U e : Nat} (he : e < 1024) (hU : e / 16 < U) (r : Nat) (h : 4 ≤ r) (h' : r ≤ 14) : owner U (mk 1 e) r = 0 := by
  have := (mk_one he hU).2.2.2.2 (r - 4) (by omega)
  rwa [show 4 + (r - 4) = r by omega] at this

theorem kpT {b d y e : Nat} (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) (hy : y < b) (he : e < 1024) (h0 : y % 4 = 0 → e % 16 = 0) {c : Choice}
    (h1 : owner (2 ^ 6) c 1 = b + y) (h2 : owner (2 ^ 6) c 0 = 32) :
    Kp (2 ^ 6) t (fun r d' => r = 0 ∧ d' = d) (RelT b) c (act (mk 1 e) c) := by
  obtain ⟨a0, a1, a2, a3, -⟩ := mk_one (U := 2 ^ 6) (e := e) he (by omega)
  have s1 := dig4 (2 ^ 6) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ 6) c (r := 2) (by omega) (by omega)
  simp only [Nat.reduceAdd] at s1 s2
  have o4 : ∀ r, 4 ≤ r → r ≤ 14 → owner (2 ^ 6) (act (mk 1 e) c) r = owner (2 ^ 6) c r := fun r h h' => owner_same (by omega) (mk1_late he (by omega) r h h')
  have o3 : y % 4 = 0 → owner (2 ^ 6) (act (mk 1 e) c) 3 = owner (2 ^ 6) c 3 := fun h => owner_same (by omega) (by have := h0 h; omega)
  have lf : ∀ r, 1 ≤ r → r ≤ 14 → (act (mk 1 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d' hd _ h3 hme => ?_, fun h0 => by rw [o4 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3⟩ := hR
    by_cases hx : 4 ≤ r
    · rw [o4 r hx hr', ho]
    · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · by_cases hy0 : y % 4 = 0
        · rw [o3 hy0, ho]
        · have := r3 rfl; omega
  · have : r = 0 ∨ 1 ≤ r := by omega
    rcases this with rfl | hr1
    · omega
    refine ⟨?_, (meets_congr (lf r (by omega) (by omega)) rfl d').mpr hme⟩
    by_cases hx : 4 ≤ r
    · rw [o4 r hx (by omega), h3]
    · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · omega
      · omega
      · by_cases hy0 : y % 4 = 0
        · rw [o3 hy0, h3]
        · omega

theorem meets_blk {r d : Nat} {f : Choice} (ht : Zt t) (h : blk (roundL r) d (f.leaf r)) : meets r d t f := by
  unfold meets; rw [ht.leaf]; exact ⟨h.1, .inl h.2⟩

theorem blk_of {b d x : Nat} (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) (h : b ≤ x) (h' : x < 2 * b) : blk 4 d x := by
  unfold blk agr
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] <;> omega
theorem of_blk {b d x : Nat} (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) (h : blk 4 d x) : b ≤ x ∧ x < 2 * b := by
  have h1 := blk_lt h; have h2 := blk_ge h
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at h1 h2 <;> omega

/-- The target's owner of round 0 with a leaf in the given block. -/
def half0 (b : Nat) (f : Choice) : Prop := owner (2 ^ 6) f 0 = 0 ∧ b ≤ f.leaf 0 ∧ f.leaf 0 < 2 * b

theorem card_half0 {b : Nat} (hb : b = 8 ∨ b = 4) : Fintype.card Choice ≤ 64 * (16 / b) * gc (half0 b) := by
  have hl : ∀ f : Choice, f.leaf 0 < 16 := fun f => (dig4 1 f (r := 0) (by omega)).2.2
  have hl' : ∀ f : Choice, f.leaf 0 = (f.lf 0).val := fun f => rfl
  let g (f : Choice) : Choice := ⟨0, Function.update f.lf 0 ⟨f.leaf 0 % b + b, show _ < 16 by rcases hb with rfl | rfl <;> omega⟩, f.wd⟩
  have hg : ∀ f, (g f).leaf 0 = f.leaf 0 % b + b := fun f => by
    rw [hl']; simp only [g, Function.update_self]
  refine card_fresh (D := Fin 64 × Fin (16 / b)) (64 * (16 / b)) (by simp) (half0 b) g
    (fun f => (f.u, ⟨f.leaf 0 / b, by have := hl f; rcases hb with rfl | rfl <;> omega⟩)) (fun f => ⟨rfl, ?_⟩) (fun f f' h h' => ?_)
  · rw [hg]; rcases hb with rfl | rfl <;> omega
  · have h1 : f.u = f'.u := congrArg (fun x => x.1) h
    have h2 : f.leaf 0 / b = f'.leaf 0 / b := congrArg (fun x => x.2.val) h
    have h3 : f.leaf 0 % b + b = f'.leaf 0 % b + b := by rw [← hg, ← hg, h']
    have h4 : f.lf 0 = f'.lf 0 := Fin.ext (by rw [← hl', ← hl']; rcases hb with rfl | rfl <;> omega)
    have h5 := congrArg Choice.lf h'
    have h6 : (g f).wd = (g f').wd := congrArg Choice.wd h'
    change f.wd = f'.wd at h6
    have h7 : f.lf = f'.lf := funext fun r => by
      by_cases hr : r = 0
      · subst hr; exact h4
      · have := congrFun h5 r
        simp only [g, Function.update_of_ne hr] at this; exact this
    cases f; cases f'; simp only at h1 h6 h7; subst h1 h6 h7; rfl

/-- Price of one large level of round 0: only with 64 owners. -/
def priceT (j q b : Nat) : ℚ := if j = 6 then q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)) * (64 * (16 / b : Nat)) else 0

theorem stepT {q b d : Nat} (hj : j ≤ 6) (ht : Zt t) (hb : b = 8 ∧ d = 0 ∨ b = 4 ∧ d = 1) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t 16 d 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 16 (d + 1) 0 H) +
      priceT j q b * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 16 (d + 1) 0 H) := by
  have opn : ∀ H : Fin q → Choice, St (2 ^ j) t 16 d 0 H → ¬ Amet (2 ^ j) t H 0 d → ∀ y < b, ∃ i, owner (2 ^ j) (H i) 1 = b + y ∧ owner (2 ^ j) (H i) 0 ≠ 0 := by
    intro H hH hn y hy
    have hL := roundL_lo (r := 0) (by omega)
    rcases hH.1 0 (by omega) d (by rw [hL]; omega) with h | h | ⟨-, h⟩
    · exact h.elim
    · exact absurd h hn
    · have h3 := (h (b + y) (by rw [hL]; omega) (by rw [hL]; exact blk_of hb (by omega) (by omega))).resolve_left id
      rw [if_pos ⟨by omega, by omega⟩] at h3
      obtain ⟨i, hi⟩ := op_iff.mp h3
      refine ⟨i, hi, fun h0 => hn ⟨i, h0, meets_blk ht ?_⟩⟩
      have := dig4 (2 ^ j) (H i) (r := 0) (by omega)
      simp only [Nat.zero_add] at this hi
      rw [hL]; exact blk_of hb (by omega) (by omega)
  have mark : ∀ H : Fin q → Choice, St (2 ^ j) t 16 d 0 H → Amet (2 ^ j) t H 0 d → St (2 ^ j) t 16 (d + 1) 0 H := fun H hH h =>
    St.mark hH fun r _ d' _ ha => by
      rcases ha with ⟨rfl, ha⟩ | ha
      · by_cases h3 : d' = d
        · subst h3; exact .inr h
        · exact .inl (.inl ⟨rfl, by omega⟩)
      · omega
  have low : ∀ (H : Fin q → Choice) i y, y < b → owner (2 ^ j) (H i) 1 = b + y → owner (2 ^ j) (H i) 0 ≠ 0 → j = 6 ∧ owner (2 ^ j) (H i) 0 = 32 := by
    intro H i y hy h h'
    have := dig4 (2 ^ j) (H i) (r := 0) (by omega)
    simp only [Nat.zero_add] at this
    have hlt : owner (2 ^ j) (H i) 0 < 2 ^ j := Nat.mod_lt _ (by positivity)
    by_cases h6 : j = 6
    · subst h6; exact ⟨rfl, by omega⟩
    · have : 2 ^ j ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  by_cases h6 : j = 6
  swap
  · rw [priceT, if_neg h6, zero_mul, add_zero]
    refine pb_mono fun H hH => ?_
    by_contra h
    obtain ⟨i, h1, h2⟩ := opn H hH (fun ha => h (mark H hH ha)) 0 (by omega)
    exact h6 (low H i 0 (by omega) h1 h2).1
  subst h6
  rw [priceT, if_pos rfl]
  let P (H : Fin q → Choice) : Prop := St (2 ^ 6) t 16 d 0 H ∧ ¬ Amet (2 ^ 6) t H 0 d
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ 6) t (pr 16) (ao d 0) (fun r d' => r = 0 ∧ d' = d) no2 H
  have h1 : pb P ≤ (q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)) : ℚ) * pb P' := by
    have := slots_le (q := q) (k := b) (fun y => if y.val % 4 = 0 then 64 else 1024) (fun y e => mk 1 (if y.val % 4 = 0 then 16 * e else e))
      (fun y c => owner (2 ^ 6) c 1 = b + y.val ∧ owner (2 ^ 6) c 0 = 32) P P' ?_ ?_ ?_ ?_
    · refine pb_of_cnt ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) this
      congr 1
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Fin.prod_univ_succ] <;> norm_num
    · rintro H ⟨hH, hn⟩ y
      obtain ⟨i, h1, h2⟩ := opn H hH hn y.val y.2
      exact ⟨i, h1, (low H i y.val y.2 h1 h2).2⟩
    · intro y y' c h h'; exact Fin.ext (by have := h.1; have := h'.1; omega)
    · intro y c c' e e' h h' he he' heq
      have h0 := congrArg (fun c => owner (2 ^ 6) c 0) heq
      have h1 := congrArg (fun c => owner (2 ^ 6) c 1) heq
      simp only [owner_act _ _ 0 (by omega), owner_act _ _ 1 (by omega), h.1, h.2, h'.1, h'.2] at h0 h1
      have a := xor_cancel h0; have b := xor_cancel h1
      split_ifs at he he' a b
      · rw [(mk_one (by omega) (by omega)).1, (mk_one (by omega) (by omega)).1] at a; omega
      · rw [(mk_one (by omega) (by omega)).1, (mk_one (by omega) (by omega)).1] at a
        rw [(mk_one (by omega) (by omega)).2.1, (mk_one (by omega) (by omega)).2.1] at b; omega
    · rintro H ⟨hH, -⟩ G hG
      refine Cv.keep (Rel := RelT b) 2 hH (fun i => ?_) ?_ ?_
      · rcases hG i with h | ⟨y, e, h, he, h'⟩
        · rw [h]; exact Kp.refl _ _ _
        · rw [h']
          by_cases hy : y.val % 4 = 0
          · rw [if_pos hy] at he ⊢
            exact kpT hb y.2 (by omega) (fun _ => by omega) h.1 h.2
          · rw [if_neg hy] at he ⊢
            exact kpT hb y.2 he (fun h => absurd h hy) h.1 h.2
      · intro r hr hr' o hR _ _ x hx
        obtain ⟨hc, hx8⟩ := child3' (o := o) (by omega) hr' hx
        obtain ⟨-, r2, -⟩ := hR
        rw [hc]
        exact ⟨fun h => by omega, fun h => by omega, fun h => by have := r2 (by omega); omega⟩
      · intro r hr d' hd hl ha x hx hbk
        have h16 := L16 r
        refine .inr ⟨⟨fun h => ⟨by omega, fun hx2 => ?_⟩, fun h => by omega, fun h => by omega⟩, ?_⟩
        · obtain rfl : r = 0 := by omega
          rw [roundL_lo (by omega)] at hbk hd
          have e1 := blk_lt hbk; have e2 := blk_ge hbk
          refine hl ⟨rfl, ?_⟩
          interval_cases d' <;> simp only [Nat.sub_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at e1 e2 <;> omega
        · by_cases h : r < 1
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr (by omega)
  have h2 : pb P' ≤ (64 * (16 / b) : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ 6) t 16 (d + 1) 0 H) := by
    refine fresh_le _ (card_half0 (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun _ _ _ _ _ _ _ h => .inl h) (fun r d' h => ?_) (fun r _ d' _ h => ?_) (fun _ _ _ _ h => h.elim)
    · rcases h with ⟨h, h3⟩ | h
      · by_cases h4 : d' = d
        · exact .inr ⟨h, h4⟩
        · exact .inl (.inl ⟨h, by omega⟩)
      · omega
    · rw [h.1, h.2]; exact ⟨hf.1, meets_blk ht (by rw [roundL_lo (by omega)]; exact blk_of hb hf.2.1 hf.2.2)⟩
  have h3 : pb (fun H : Fin q → Choice => St (2 ^ 6) t 16 d 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ 6) t 16 (d + 1) 0 H) + pb P := pb_or fun H hH => by
    by_cases h : Amet (2 ^ 6) t H 0 d
    · exact .inl (mark H hH h)
    · exact .inr ⟨hH, h⟩
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h4
  rw [mul_assoc]
  exact h3.trans (add_le_add le_rfl (h1.trans h4))

/-! ### Siblings of round 0 -/

def Rel0 (B : Nat) (Y : Finset Nat) (r o : Nat) : Prop :=
  (r = 1 → o < 16 ∧ o ≠ B) ∧ (r = 2 → o < 256 ∧ o / 16 ≠ B) ∧ (r = 3 → ∀ y ∈ Y, o / 8 ≠ 16 * (B % 4) + y)

theorem kp0 {B y e : Nat} {Y : Finset Nat} (hj : 1 ≤ j) (hB : 0 < B ∧ B < 16) (hy : y ∈ Y) (hy' : 0 < y ∧ y < 16) (he : e < 32) {c : Choice}
    (h1 : owner (2 ^ j) c 2 = 16 * B + y) (h2 : owner (2 ^ j) c 1 ≠ B) : Kp (2 ^ j) t no2 (Rel0 B Y) c (act (mk 1 e) c) := by
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have s0 := dig4 (2 ^ j) c (r := 0) (by omega)
  have s1 := dig4 (2 ^ j) c (r := 1) (by omega)
  have s2 := dig3 (2 ^ j) c (r := 2) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2
  have o4 : ∀ r, 4 ≤ r → r ≤ 14 → owner (2 ^ j) (act (mk 1 e) c) r = owner (2 ^ j) c r := fun r h h' =>
    owner_same (by omega) (mk1_late (by omega) (by omega) r h h')
  have lf : ∀ r, 1 ≤ r → r ≤ 14 → (act (mk 1 e) c).leaf r = c.leaf r := fun r h h' => leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
  refine ⟨fun r o hr hr' hR ho => ?_, fun r hr d' hd _ h3 hme => ?_, fun h0 => by rw [o4 14 (by omega) le_rfl, h0], lf 14 (by omega) le_rfl, rfl⟩
  · obtain ⟨r1, r2, r3⟩ := hR
    by_cases hx : 4 ≤ r
    · rw [o4 r hx hr', ho]
    · exfalso
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl
      · have := r1 rfl; omega
      · have := r2 rfl; omega
      · have := r3 rfl y hy; omega
  · by_cases hx : 4 ≤ r
    · rw [o4 r hx (by omega)]; exact ⟨h3, (meets_congr (lf r (by omega) (by omega)) rfl d').mpr hme⟩
    · exfalso
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega

/-- Owner `x < 16` in round 1. -/
theorem card_owner1 (j x : Nat) (hx : x < 16) : Fintype.card Choice ≤ 512 * gc fun f => owner (2 ^ j) f 1 = x := by
  have lt : ∀ f : Choice, owner (2 ^ j) f 1 ^^^ x < 512 := fun f => Nat.xor_lt_two_pow (n := 9) (owner_lt _ f (by omega)) (by omega)
  have lt' : ∀ f : Choice, (owner (2 ^ j) f 1 ^^^ x) / 16 < 2 ^ j := fun f => by
    have : (owner (2 ^ j) f 1 ^^^ x) / 2 ^ 4 = owner (2 ^ j) f 1 / 2 ^ 4 ^^^ x / 2 ^ 4 := Nat.xor_div_two_pow
    rw [Nat.div_eq_of_lt (show x < 2 ^ 4 from hx), Nat.xor_zero] at this
    rw [show 16 = 2 ^ 4 from rfl, this]; exact o1_lt j f
  refine card_fresh (D := Fin 512) 512 (Fintype.card_fin _) (fun f => owner (2 ^ j) f 1 = x) (fun f => act (mk 1 (owner (2 ^ j) f 1 ^^^ x)) f)
    (fun f => ⟨owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩) (fun f => ?_) (fun f f' h h' => ?_)
  · rw [owner_act _ _ 1 (by omega), (mk_one (by have := lt f; omega) (lt' f)).2.1, Nat.mod_eq_of_lt (lt f), Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Fin.mk.injEq] at h; rw [h] at h'; exact act_inj _ h'

theorem step0 {q B : Nat} (hj : 1 ≤ j) (hB : 0 < B ∧ B < 16) {b : ℚ}
    (hb : ∀ n : Fin 12 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 32 8 (n y) ≤ b) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t B 0 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (B + 1) 0 0 H) +
      f4b q + 455 * b * 512 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (B + 1) 0 0 H) := by
  let Bad (H : Fin q → Choice) : Prop := St (2 ^ j) t B 0 0 H ∧ ¬ F4 (2 ^ j) (Set.range H) ∧
    ¬ opened (2 ^ j) (Set.range H) 1 B ∧ known (2 ^ j) (Set.range H) 1 B
  let P (Y : Finset Nat) (H : Fin q → Choice) : Prop := Bad H ∧ ∀ y ∈ Y, ¬ full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)
  let HS (r x : Nat) : Prop := r = 0 ∧ x = B
  let P' (H : Fin q → Choice) : Prop := Cv (2 ^ j) t (pr B) (ao 0 0) no2 HS H
  have hU : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have h0 : 0 ≤ b := (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (hb (fun _ => 0) (by simp))
  have pick : ∀ H, Bad H → ∃ Y ∈ powersetCard 12 (Icc 1 15), P Y H := fun H hH => by
    let J := (Icc 1 15).filter fun y => full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)
    have hJ : J.card ≤ 3 := full_lt (g := 0) (g' := 0) (not_f4 hH.2.1 (r := 3) (by omega) (by omega)) J (fun y => 16 * (B % 4) + y)
      (fun x _ y _ h => by simp only at h; omega) fun y hy => by
        have := mem_Icc.mp (mem_filter.mp hy).1
        exact ⟨by omega, (mem_filter.mp hy).2⟩
    have h1 := card_filter_add_card_filter_not (s := Icc 1 15) (fun y => full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y))
    rw [Nat.card_Icc] at h1
    obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq (show 12 ≤ ((Icc 1 15).filter fun y => ¬ full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)).card by
      have : ((Icc 1 15).filter fun y => full (2 ^ j) (Set.range H) 3 (16 * (B % 4) + y)).card ≤ 3 := hJ
      omega)
    exact ⟨Y, mem_powersetCard.mpr ⟨fun y hy => (mem_filter.mp (hY hy)).1, hc⟩, hH, fun y hy => (mem_filter.mp (hY hy)).2⟩
  have h1 : ∀ Y ∈ powersetCard 12 (Icc 1 15), pb (P Y) ≤ b * pb P' := fun Y hY => by
    obtain ⟨hY1, hY2⟩ := mem_powersetCard.mp hY
    let lab := Y.orderEmbOfFin hY2
    have hlab : ∀ y, lab y ∈ Y ∧ 0 < lab y ∧ lab y < 16 := fun y => by
      have h : lab y ∈ Y := Y.orderEmbOfFin_mem hY2 y
      have := mem_Icc.mp (hY1 h)
      exact ⟨h, by omega, by omega⟩
    refine pb_of_cnt (classes_le 1 32 8 (by decide) (by decide) lab lab.injective (fun c => c.leaf 1)
      (fun _ => true) (fun _ => false) (fun y c => owner (2 ^ j) c 2 = 16 * B + lab y ∧ owner (2 ^ j) c 1 ≠ B)
      (fun _ _ => False) (P Y) P' b ?_ ?_ ?_ (fun _ _ _ _ _ h => h.elim) ?_ hb)
    · rintro H ⟨hH, hn⟩ y
      obtain ⟨hy, hy1, hy2⟩ := hlab y
      have h := ((known_iff _ (by omega) _).mp hH.2.2.2).resolve_left hH.2.2.1 (lab y) (by rw [roundL_lo (by omega)]; exact hy2)
      rw [show child 1 B (lab y) = 16 * B + lab y by unfold child; rw [roundL_lo (by omega)]; omega] at h
      have ho : opened (2 ^ j) (Set.range H) 2 (16 * B + lab y) := by
        by_contra ho
        have := full_of (by omega) (by omega) h ho
        rw [show (16 * B + lab y) % 64 = 16 * (B % 4) + lab y by omega] at this
        exact hn _ hy this
      obtain ⟨i, hi⟩ := op_iff.mp ho
      have := dig4 (2 ^ j) (H i) (r := 1) (by omega)
      simp only [Nat.reduceAdd] at this
      exact .inl ⟨rfl, i, by omega, hi, fun h => hH.2.2.1 (op_iff.mpr ⟨i, h⟩)⟩
    · intro y c e _; exact leaf_same (mk_leaf0 _ _ _ (by omega) (by omega))
    · intro y c c' e e' h h' he he' heq
      have := congrArg (fun c => owner (2 ^ j) c 2) heq
      simp only [owner_act _ _ 2 (by omega), h.1, h'.1] at this
      have := xor_cancel this
      rw [(mk_one (by omega) (by omega)).2.2.1, (mk_one (by omega) (by omega)).2.2.1] at this
      omega
    · rintro H ⟨hH, hn⟩ e he
      refine Cv.keep (Rel := Rel0 B Y) 1 hH.1 (fun i => ?_) ?_ ?_
      · rcases he i with h | ⟨y, -, ⟨h, h'⟩ | ⟨h, -⟩⟩
        · rw [h, mk_zero]; exact Kp.refl _ _ _
        · exact kp0 hj hB (hlab y).1 (hlab y).2 h' h.1 h.2
        · exact h.elim
      · intro r hr hr' o hR ho hk x hx
        obtain ⟨r1, r2, -⟩ := hR
        rcases Nat.eq_or_lt_of_le hr with rfl | hr2
        · rw [roundL_lo (by omega)] at hx
          have := r1 rfl
          rw [show child 1 o x = 16 * o + x by unfold child; rw [roundL_lo (by omega)]; omega]
          exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
        · obtain ⟨hc, hx8⟩ := child3' (o := o) hr2 hr' hx
          rw [hc]
          refine ⟨fun h => by omega, fun h => by omega, fun h y hy h4 => hn y hy ?_⟩
          obtain rfl : r = 2 := by omega
          have := full_of (by omega) (by omega) hk ho
          rwa [← h4, show (8 * (o % 64) + x) / 8 = o % 64 by omega]
      · intro r hr d hd _ ha x hx hbk
        have h16 := L16 r
        by_cases hBx : r = 0 ∧ x = B
        · exact .inl hBx
        refine .inr ⟨⟨fun h => by omega, fun h => by omega, fun h y hy => ?_⟩, .inr (by omega)⟩
        have := mem_Icc.mp (hY1 hy)
        have h8 : x < 8 := by rwa [roundL_mid (by omega) hr] at hx
        omega
  have h2 : pb P' ≤ (512 : Nat) * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t (B + 1) 0 0 H) := by
    refine fresh_le (K := 512) _ (card_owner1 j B (by omega)) _ _ fun H f hH hf => ?_
    refine Cv.fill hH (fun r _ _ _ _ x hx h => ?_) (fun r d h => .inl h) (fun _ _ _ _ h => h.elim) (fun r _ x _ h => by rw [h.1, h.2]; exact hf)
    by_cases hp : pr B r x
    · exact .inl hp
    · refine .inr ?_
      have : 16 * r + x = B := by
        by_contra h5; exact hp ⟨by have := h.1; omega, h.2⟩
      exact ⟨by omega, by omega⟩
  have tot : pb Bad ≤ 455 * (b * pb P') := by
    refine (pb_union _ P pick).trans ((sum_le_sum h1).trans (le_of_eq ?_))
    rw [sum_const, card_powersetCard, Nat.card_Icc, nsmul_eq_mul, show Nat.choose (15 + 1 - 1) 12 = 455 by decide +kernel]; norm_num
  calc _ ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (B + 1) 0 0 H ∨ F4 (2 ^ j) (Set.range H)) + pb Bad := pb_or fun H hH => by
        by_cases hF : F4 (2 ^ j) (Set.range H)
        · exact .inl (.inr hF)
        by_cases ho : known (2 ^ j) (Set.range H) 1 B ∧ ¬ opened (2 ^ j) (Set.range H) 1 B
        · exact .inr ⟨hH, hF, ho.2, ho.1⟩
        · exact .inl (.inl (St.next (m := 0) (B := B) hH (by omega) (by omega) (by omega) fun hk => by by_contra h; exact ho ⟨hk, h⟩))
    _ ≤ _ := by
        have a := pb_or (q := q) (P := fun H : Fin q → Choice => St (2 ^ j) t (B + 1) 0 0 H ∨ F4 (2 ^ j) (Set.range H)) (fun H h => h)
        have c := f4_le j q
        have d := mul_le_mul_of_nonneg_left h2 h0
        push_cast at d
        linarith

end ShrincsGolfCandidate.CodeW.Fire
