import ShrincsGolfCandidate.Match.CodeWFireYs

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

variable {j : Nat} {t : Choice}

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
    · rw [o5 r hx (by omega)]; exact ⟨h0, (meets_congr (lf r (by omega) (by omega)) rfl d).mpr hme⟩
    · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · refine ⟨by rw [o0, h0], ?_⟩
        rw [roundL_lo (by omega)] at hd
        have e1 : (act (mk 2 e) c).leaf 0 = e / 16 ^^^ c.leaf 0 := by
          rw [leaf_act, show (mk 2 e).leaf 0 = e / 16 % 16 from mk_leaf 2 e 0 (by omega)]; congr 1; omega
        have k := agr_shift (c.leaf 0) (by omega) (by omega) (by omega) (e / 16) (by omega)
        unfold meets at hme ⊢
        rw [roundL_lo (by omega), ht.leaf, digit_act] at *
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
  · refine ⟨?_, (meets_congr (lf r hl (by omega)) rfl d).mpr hme⟩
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

/-- Agreement with the target in round 1: owner, leaf, word (same digits, not same rank). -/
def same1 (j : Nat) (t f : Choice) : Prop := owner (2 ^ j) f 1 = 0 ∧ f.leaf 1 = 0 ∧ f.digits 1 = t.digits 1

theorem o1_lt (j : Nat) (f : Choice) : owner (2 ^ j) f 1 / 16 < 2 ^ j := by
  have := (dig4 (2 ^ j) f (r := 0) (by omega)).1
  simp only [Nat.zero_add] at this
  have h : owner (2 ^ j) f 0 < 2 ^ j := Nat.mod_lt _ (by positivity)
  omega

theorem zero1 (j : Nat) (f : Choice) : owner (2 ^ j) (act (mk 1 (owner (2 ^ j) f 1)) f) 1 = 0 := by
  have h := owner_lt (2 ^ j) f (r := 1) (by omega)
  rw [owner_act _ _ 1 (by omega), (mk_one (by omega) (o1_lt j f)).2.1, Nat.mod_eq_of_lt h, Nat.xor_self]

/-- First rank of round 1 with the word of rank `k`. -/
def fst1 (k : Nat) : Nat := (words 1).idxOf ((words 1).getD k [])
/-- Every round-1 word has at least 2 ranks, from `fst1` on. -/
theorem two1 : ∀ k < 512, ∀ i < 2, fst1 k + i < 512 ∧ (words 1).getD (fst1 k + i) [] = (words 1).getD k [] := by decide +kernel

theorem card_same1 (j : Nat) (t : Choice) : Fintype.card Choice ≤ 512 * 16 * 256 * gc (same1 j t) := by
  let w1 (f : Choice) : Fin (roundN (1 : Fin 15).val) :=
    ⟨fst1 (t.wd 1).val + (f.wd 1).val % 2, (two1 _ (t.wd 1).2 _ (Nat.mod_lt _ (by decide))).1⟩
  let g (f : Choice) : Choice := let c := act (mk 1 (owner (2 ^ j) f 1)) f
    ⟨c.u, Function.update c.lf 1 0, Function.update c.wd 1 (w1 f)⟩
  refine card_fresh (D := Fin 512 × Fin 16 × Fin 256) (512 * 16 * 256) (by simp [Fintype.card_prod, Fintype.card_fin]) (same1 j t) g
    (fun f => (⟨owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩, f.lf 1, ⟨(f.wd 1).val / 2, by have := (f.wd 1).2; change (f.wd 1).val < 512 at this; omega⟩))
    (fun f => ⟨?_, ?_, ?_⟩) (fun f f' h h' => ?_)
  · exact zero1 j f
  · show ((Function.update (act (mk 1 (owner (2 ^ j) f 1)) f).lf 1 0) 1).val = 0
    simp
  · unfold Choice.digits digitsOf
    rw [dif_pos (by decide : (1 : Nat) < 15), dif_pos (by decide : (1 : Nat) < 15)]
    change (words 1).getD (Function.update (act (mk 1 (owner (2 ^ j) f 1)) f).wd 1 (w1 f) 1).val [] = (words 1).getD (t.wd 1).val []
    simp only [Function.update_self, w1]
    exact (two1 _ (t.wd 1).2 _ (Nat.mod_lt _ (by decide))).2
  · have h1 : owner (2 ^ j) f 1 = owner (2 ^ j) f' 1 := congrArg (fun x => x.1.val) h
    have h2 : f.lf 1 = f'.lf 1 := congrArg (fun x => x.2.1) h
    have h3 : (f.wd 1).val / 2 = (f'.wd 1).val / 2 := congrArg (fun x => x.2.2.val) h
    simp only [g, h1, Choice.mk.injEq] at h'
    refine act_inj (mk 1 (owner (2 ^ j) f' 1)) ?_
    have e1 : (act (mk 1 (owner (2 ^ j) f' 1)) f).lf = (act (mk 1 (owner (2 ^ j) f' 1)) f').lf := funext fun r => by
      by_cases hr : r = 1
      · subst hr; show fx _ (f.lf 1) = fx _ (f'.lf 1); rw [h2]
      · have := congrFun h'.2.1 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    have e2 : f.wd = f'.wd := funext fun r => by
      by_cases hr : r = 1
      · subst hr
        have hm := congrArg (fun x : (r : Fin 15) → Fin (roundN r.val) => (x 1).val) h'.2.2
        simp only [Function.update_self, w1] at hm
        exact Fin.ext (by omega)
      · have := congrFun h'.2.2 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    exact (Choice.mk.injEq ..).mpr ⟨h'.1, e1, e2⟩

theorem meets_same {r d : Nat} {f : Choice} (ht : Zt t) (hl : f.leaf r = 0) (hw : f.digits r = t.digits r) : meets r d t f := by
  refine ⟨by rw [ht.leaf, hl]; rfl, .inr (le_of_eq ?_)⟩
  unfold Choice.digit; rw [hw]

end ShrincsGolfCandidate.CodeW.Fire
