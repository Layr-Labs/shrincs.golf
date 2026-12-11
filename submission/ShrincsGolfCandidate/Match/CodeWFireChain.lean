import ShrincsGolfCandidate.Match.CodeWFireD

/-! # Firewall: the whole chain (`CodeWFireChain.lean`, copy of `S2795/FireChain.lean`)

XOR with the target moves it to path 0. Then the steps of `FireR0`, `FireR1s`, `FireYs` and `FireD` add up to two inequalities between
means over targets: `x0_le` (rounds 0 and 1) and `x2_le` (later rounds). -/

namespace ShrincsGolfCandidate.CodeW.Fire

open ShrincsGolfCandidate.CodeW
open Finset
open scoped Classical

variable {ι : Type*} {j : Nat} {t : Choice}

/-! ### Translation -/

theorem xor_self_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem agr_xor (L d s a b : Nat) : agr L d (s ^^^ a) (s ^^^ b) ↔ agr L d a b := by
  unfold agr
  rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow]
  exact ⟨fun h => by have := congrArg (fun x => s / 2 ^ (L - d) ^^^ x) h; simpa only [xor_self_cancel] using this, fun h => by rw [h]⟩

theorem meets_act (s t h : Choice) (r d : Nat) : meets r d (act s t) (act s h) ↔ meets r d t h := by
  unfold meets; rw [leaf_act, leaf_act, agr_xor, agr_xor, digit_act, digit_act]

theorem sent_act (s t h : Choice) : leafSent (act s t) (act s h) ↔ leafSent t h := by
  unfold leafSent; rw [leaf_act, leaf_act, agr_xor, digit_act, digit_act]

theorem opened_act (s : Choice) {S : Set Choice} {r o : Nat} (hr : r ≤ 15) (h : opened (2 ^ j) S r o) :
    opened (2 ^ j) (act s '' S) r (owner (2 ^ j) s r ^^^ o) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨act s c, ⟨c, hc, rfl⟩, owner_act s c r hr⟩

theorem child_act (s : Choice) {r : Nat} (hr : r + 1 ≤ 15) (o x : Nat) (hx : x < 2 ^ roundL r) :
    child r (owner (2 ^ j) s r ^^^ o) x = owner (2 ^ j) s (r + 1) ^^^ child r o (s.leaf r ^^^ x) := by
  rw [owner_succ _ _ hr, ← child_xor _ _ _ _ _ (leaf_lt s r) (Nat.xor_lt_two_pow (leaf_lt s r) hx), xor_self_cancel]

theorem knownRev_act (s : Choice) {S : Set Choice} : ∀ k ≤ 14, ∀ o, knownRev (2 ^ j) S k o → knownRev (2 ^ j) (act s '' S) k (owner (2 ^ j) s (14 - k) ^^^ o)
  | 0, _, _, h => opened_act s (by omega) h
  | k + 1, hk, o, h => by
      rw [show 14 - (k + 1) = 13 - k by omega]
      rcases h with h | h
      · exact .inl (opened_act s (by omega) h)
      · refine .inr fun x hx => ?_
        rw [child_act s (by omega) o x hx, show 13 - k + 1 = 14 - k by omega]
        exact knownRev_act s k (by omega) _ (h _ (Nat.xor_lt_two_pow (leaf_lt s _) hx))

theorem known_act (s : Choice) {S : Set Choice} {r o : Nat} (hr : r ≤ 14) (h : known (2 ^ j) S r o) : known (2 ^ j) (act s '' S) r (owner (2 ^ j) s r ^^^ o) := by
  have := knownRev_act s (14 - r) (by omega) o h
  rwa [show 14 - (14 - r) = r by omega] at this

theorem at_act (s : Choice) {S : Set Choice} {K K' : Nat → Nat → Prop} {r : Nat} (hr : r < 14) (hK : ∀ o, K (r + 1) o → K' (r + 1) (owner (2 ^ j) s (r + 1) ^^^ o))
    (h : coveredAt (2 ^ j) S K t r) : coveredAt (2 ^ j) (act s '' S) K' (act s t) r := by
  intro d hd
  rcases h d hd with ⟨c, hc, h1, h2⟩ | h
  · exact .inl ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], (meets_act s t c r d).mpr h2⟩
  · refine .inr fun x hx a b => ?_
    rw [owner_act _ _ _ (by omega), child_act s (by omega) _ x hx]
    rw [leaf_act, ← xor_self_cancel (s.leaf r) x, agr_xor] at a b
    exact hK _ (h _ (Nat.xor_lt_two_pow (leaf_lt s r) hx) a b)

theorem last_act (s : Choice) {S : Set Choice} (h : coveredLast (2 ^ j) S t) : coveredLast (2 ^ j) (act s '' S) (act s t) := fun d hd => by
  obtain ⟨c, hc, h1, h2⟩ := h d hd
  exact ⟨act s c, ⟨c, hc, rfl⟩, by rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega), h1], by rw [meets_act, sent_act]; exact h2⟩

theorem covered_act (s : Choice) {S : Set Choice} (h : covered (2 ^ j) S t) : covered (2 ^ j) (act s '' S) (act s t) :=
  ⟨fun r hr => at_act s hr (fun _ => known_act s (by omega)) (h.1 r hr), last_act s h.2⟩

theorem coveredD_act (s : Choice) {S : Set Choice} (h : coveredD (2 ^ j) S t) : coveredD (2 ^ j) (act s '' S) (act s t) :=
  ⟨fun r hr => ⟨at_act s hr (fun _ => opened_act s (by omega)) (h.1 r hr).1, by
    rw [owner_act _ _ _ (by omega), owner_act _ _ _ (by omega)]; exact (h.1 r hr).2.imp (opened_act s (by omega)) (opened_act s (by omega))⟩, last_act s h.2⟩

theorem zt_self (t : Choice) : Zt (act t t) := ⟨Fin.ext (Nat.xor_self _), fun r => Fin.ext (Nat.xor_self _)⟩

theorem pb_shift {q : Nat} (s : Choice) (P : (Fin q → Choice) → Prop) : pb (fun H => P fun i => act s (H i)) ≤ pb P := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold cnt
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun H i => act s (H i)) (fun H hH => ?_) fun H _ H' _ h => ?_)
  · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hH)).2⟩)
  · exact funext fun i => act_inj s (congrFun h i)

theorem range_act {q : Nat} (s : Choice) (H : Fin q → Choice) : (Set.range fun i => act s (H i)) = act s '' Set.range H := by
  rw [← Set.range_comp]; rfl

theorem pb_cov {q : Nat} (j : Nat) (t : Choice) : pb (fun H : Fin q → Choice => covered (2 ^ j) (Set.range H) t) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) (act t t) 0 0 0 H) :=
  (pb_mono fun H hH => St.of_covered (zt_self t) (by rw [range_act]; exact covered_act t hH)).trans (pb_shift t fun H => St (2 ^ j) (act t t) 0 0 0 H)

theorem pb_dir {q : Nat} (j : Nat) (t : Choice) : pb (fun H : Fin q → Choice => SD (2 ^ j) (act t t) 13 H) ≤ pb (fun H : Fin q → Choice => coveredD (2 ^ j) (Set.range H) t) :=
  (pb_mono fun H hH => by
    have := coveredD_act (j := j) t (hH.direct (zt_self t))
    rw [act_act] at this
    rw [range_act]; exact this).trans (pb_shift t fun H => coveredD (2 ^ j) (Set.range H) t)

/-! ### Adding up the steps -/

/-- A sibling number that no level asks for. -/
theorem St.skip {U c e0 e1 : Nat} {H : ι → Choice} (hc : c % 16 = 0 ∨ (32 ≤ c ∧ 8 ≤ c % 16)) (h : St U t c e0 e1 H) : St U t (c + 1) e0 e1 H := by
  refine ⟨fun r hr d hd => ?_, h.2⟩
  rcases h.1 r hr d hd with h1 | h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨h1, fun x hx hb => .inr ?_⟩)
    have h3 := (h2 x hx hb).resolve_left id
    have := L16 r
    have h0 := not_blk_zero hb
    have h8 : 2 ≤ r → x < 8 := fun h => by rwa [roundL_mid h hr] at hx
    have e : pr c r x ↔ pr (c + 1) r x := by unfold pr; omega
    by_cases hp : pr c r x
    · rw [if_pos hp] at h3; rw [if_pos (e.mp hp)]; exact h3
    · rw [if_neg hp] at h3; rw [if_neg fun x => hp (e.mpr x)]; exact h3

theorem add_up {A : Nat → ℚ} {c : ℚ} : ∀ n, (∀ i < n, A i ≤ A (i + 1) + c) → A 0 ≤ A n + n * c
  | 0, _ => by simp
  | n + 1, h => by
      have h1 := add_up n fun i hi => h i (by omega)
      have h2 := h n (by omega)
      push_cast; linarith

/-- Bounds on the products of prices at load `q`. -/
structure Pr (q : Nat) (b0 b1 b2 b : ℚ) : Prop where
  h0 : ∀ n : Fin 12 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 32 8 (n y) ≤ b0
  h1 : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true false 64 8 (n y) ≤ b1
  h2 : ∀ y0, ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price (decide (y ≠ y0)) true 64 8 (n y) ≤ b2
  h : ∀ n : Fin 8 → Nat, ∑ y, n y ≤ q → ∏ y, price true true 64 8 (n y) ≤ b

def c0 (j q : Nat) (b0 b1 : ℚ) : ℚ := 15 * (455 * b0 * 512) + priceT j q 8 + priceT j q 4 + 14 * (b1 * 512) + q.descFactorial 7 / 512 ^ 7 * 1024
def cB (b2 : ℚ) : ℚ := 14 * (8 * b2 * (512 * 16 * 167))
def c2 (q : Nat) (b : ℚ) : ℚ := 77 * (b * 512) + 11 * (q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (64 * 64))))

theorem priceT_nonneg (j q b : Nat) : 0 ≤ priceT j q b := by unfold priceT; split_ifs <;> positivity

theorem Pr.pos {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b :=
  ⟨(prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h1 (fun _ => 0) (by simp)),
    (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h2 0 (fun _ => 0) (by simp)), (prod_nonneg fun _ _ => price_nonneg _ _ _ _ _).trans (P.h (fun _ => 0) (by simp))⟩

theorem c0_nonneg {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) (j : Nat) : 0 ≤ c0 j q b0 b1 := by
  have := P.pos.1; have := P.pos.2.1; have := priceT_nonneg j q 8; have := priceT_nonneg j q 4
  unfold c0; positivity
theorem cB_nonneg {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ cB b2 := by
  have := P.pos.2.2.1; unfold cB; positivity
theorem c2_nonneg {q : Nat} {b0 b1 b2 b : ℚ} (P : Pr q b0 b1 b2 b) : 0 ≤ c2 q b := by
  have := P.pos.2.2.2; unfold c2; positivity

/-- **Rounds 0 and 1.** -/
theorem early_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (hj' : j ≤ 6) (ht : Zt t) (P : Pr q b0 b1 b2 b) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t 0 0 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 1 H) +
      c0 j q b0 b1 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 0 0 0 H) + cB b2 * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) + 29 * f4b q := by
  obtain ⟨p0, p1, p2, -⟩ := P.pos
  set A := pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 0 0 0 H) with hA
  set B := pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) with hB
  have le : ∀ c e0 e1, pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t c e0 e1 H) ≤ A := fun c e0 e1 => pb_mono fun H h => St.prev (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h
  have s0 : pb (fun H : Fin q → Choice => St (2 ^ j) t 0 0 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 1 0 0 H) := pb_mono fun H h => h.skip (by omega)
  have s1 := add_up (A := fun i => pb (fun H : Fin q → Choice => St (2 ^ j) t (1 + i) 0 0 H)) (c := f4b q + 455 * b0 * 512 * A) 15 fun i hi => by
    have := step0 (t := t) (q := q) (B := 1 + i) hj (by omega) P.h0
    have h := mul_le_mul_of_nonneg_left (le (1 + i + 1) 0 0) (by positivity : 0 ≤ 455 * b0 * 512)
    simp only [← Nat.add_assoc]; linarith
  have s2 := stepT (q := q) (b := 8) (d := 0) hj' ht (.inl ⟨rfl, rfl⟩)
  have s3 := stepT (q := q) (b := 4) (d := 1) hj' ht (.inr ⟨rfl, rfl⟩)
  have s2' := mul_le_mul_of_nonneg_left (le 16 1 0) (priceT_nonneg j q 8)
  have s3' := mul_le_mul_of_nonneg_left (le 16 2 0) (priceT_nonneg j q 4)
  have s4 : pb (fun H : Fin q → Choice => St (2 ^ j) t 16 2 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 17 2 0 H) := pb_mono fun H h => h.skip (by omega)
  have st : ∀ k, (k = 1 ∨ k = 9) → ∀ i < 7, pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + k + i) 2 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + k + (i + 1)) 2 0 H) +
      (f4b q + b1 * 512 * A + 8 * b2 * (512 * 16 * 167) * B) := fun k hk i hi => by
    have := step1 (q := q) (B := k + i) hj ht (by omega) P.h1 (b2 := fun _ => b2) P.h2
    have h := mul_le_mul_of_nonneg_left (le (16 + (k + i) + 1) 2 0) (by positivity : 0 ≤ b1 * 512)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
    simp only [← Nat.add_assoc] at this h ⊢; linarith
  have s5 := add_up (A := fun i => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + 1 + i) 2 0 H)) 7 (st 1 (.inl rfl))
  have s6 : pb (fun H : Fin q → Choice => St (2 ^ j) t 24 2 0 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t 25 2 0 H) := pb_mono fun H h => skip8 rfl h
  have s7 := add_up (A := fun i => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 + 9 + i) 2 0 H)) 7 (st 9 (.inr rfl))
  have s8 := stepE1 (q := q) hj ht
  have s8' := mul_le_mul_of_nonneg_left (le 32 2 1) (by positivity : (0 : ℚ) ≤ q.descFactorial 7 / 512 ^ 7 * 1024)
  simp only [Nat.reduceAdd, Nat.add_zero, Nat.cast_ofNat] at s1 s2 s3 s5 s7
  unfold c0 cB
  linarith

/-- **Rounds 2 to 13.** -/
theorem late_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (ht : Zt t) (P : Pr q b0 b1 b2 b) :
    pb (fun H : Fin q → Choice => St (2 ^ j) t 32 2 1 H) ≤ pb (fun H : Fin q → Choice => SD (2 ^ j) t 13 H) +
      c2 q b * pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) + 77 * f4b q := by
  have p := P.pos.2.2.2
  set B := pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t 32 2 1 H) with hB
  have le : ∀ c, 32 ≤ c → pb (fun H : Fin (q + 1) → Choice => St (2 ^ j) t c 2 1 H) ≤ B := fun c hc => pb_mono fun H h => St.prev hc le_rfl le_rfl h
  have s1 := add_up (A := fun i => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i)) 2 1 H)) (c := 7 * (f4b q + b * 512 * B)) 11 fun i hi => by
    have a : pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i)) 2 1 H) ≤ pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i) + 1) 2 1 H) :=
      pb_mono fun H h => h.skip (by omega)
    have m := add_up (A := fun k => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i) + 1 + k) 2 1 H)) (c := f4b q + b * 512 * B) 7 fun k hk => by
      have := stepY (j := j) (q := q) (m := 2 + i) (B := 1 + k) ht (by omega) (by omega) (by omega) P.h
      have h := mul_le_mul_of_nonneg_left (le (16 * (2 + i) + (1 + k) + 1) (by omega)) (by positivity : 0 ≤ b * 512)
      simp only [← Nat.add_assoc] at this h ⊢; linarith
    have z := add_up (A := fun k => pb (fun H : Fin q → Choice => St (2 ^ j) t (16 * (2 + i) + 8 + k) 2 1 H)) (c := 0) 8 fun k hk => by
      rw [add_zero]; exact pb_mono fun H h => St.skip (c := 16 * (2 + i) + 8 + k) (by omega) h
    simp only [Nat.add_zero, Nat.cast_ofNat] at m z
    rw [show 16 * (2 + i) + 1 + 7 = 16 * (2 + i) + 8 by omega] at m
    rw [show 16 * (2 + i) + 8 + 8 = 16 * (2 + (i + 1)) by omega] at z
    linarith
  have s2 : pb (fun H : Fin q → Choice => St (2 ^ j) t 208 2 1 H) ≤ pb (fun H : Fin q → Choice => SD (2 ^ j) t 2 H) := pb_mono fun H h => ⟨h, fun r a b => by omega⟩
  have s3 := add_up (A := fun i => pb (fun H : Fin q → Choice => SD (2 ^ j) t (2 + i) H)) (c := q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (64 * 64))) * B) 11 fun i hi => by
    have := stepD (q := q) (m := 2 + i) hj ht (by omega) (by omega)
    have h : pb (fun H : Fin (q + 1) → Choice => SD (2 ^ j) t (2 + i + 1) H) ≤ B := (pb_mono fun H h => h.1).trans (le 208 (by omega))
    have h := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ q.descFactorial 14 / 512 ^ 14 * (512 * (8 * 8 * (64 * 64))))
    simp only [← Nat.add_assoc]; linarith
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, Nat.cast_ofNat] at s1 s3
  unfold c2
  linarith

/-! ### Means over targets -/

noncomputable def X0 (j q : Nat) : ℚ := umean Choice fun t => pb (fun H : Fin q → Choice => St (2 ^ j) (act t t) 0 0 0 H)
noncomputable def X2 (j q : Nat) : ℚ := umean Choice fun t => pb (fun H : Fin q → Choice => St (2 ^ j) (act t t) 32 2 1 H)
/-- Share of targets covered, but not directly. -/
noncomputable def gap (U : Nat) (S : Set Choice) : ℚ := umean Choice fun t => if covered U S t ∧ ¬ coveredD U S t then 1 else 0

theorem pb_eq {q : Nat} (P : (Fin q → Choice) → Prop) : pb P = umean (Fin q → Choice) fun H => if P H then 1 else 0 := by
  unfold pb cnt umean
  rw [sum_boole, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) : (umean A fun a => umean B (f a)) = umean B fun b => umean A fun a => f a b := by
  unfold umean
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

theorem x0_le_one (j q : Nat) : X0 j q ≤ 1 := (umean_mono fun _ => pb_le_one _).trans (umean_const _ 1).le
theorem x2_le_one (j q : Nat) : X2 j q ≤ 1 := (umean_mono fun _ => pb_le_one _).trans (umean_const _ 1).le

theorem dir_eq (j q : Nat) : avgSig q (covDir (2 ^ j)) = umean Choice fun t => pb (fun H : Fin q → Choice => coveredD (2 ^ j) (Set.range H) t) := by
  unfold avgSig covDir
  rw [umean_comm]; exact umean_congr fun t => (pb_eq _).symm

theorem gap_le (j q : Nat) : avgSig q (gap (2 ^ j)) + avgSig q (covDir (2 ^ j)) ≤ X0 j q := by
  unfold avgSig gap covDir X0
  rw [umean_comm, umean_comm (f := fun H t => if coveredD (2 ^ j) (Set.range H) t then (1 : ℚ) else 0), ← umean_add]
  refine umean_mono fun t => le_trans (le_of_eq ?_) (pb_cov j t)
  rw [pb_eq, ← umean_add]
  refine umean_congr fun H => ?_
  by_cases h : coveredD (2 ^ j) (Set.range H) t
  · simp [h, covered_of_direct h]
  · simp [h]

theorem x0_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (hj' : j ≤ 6) (P : Pr q b0 b1 b2 b) :
    X0 j q ≤ X2 j q + c0 j q b0 b1 * X0 j (q + 1) + cB b2 * X2 j (q + 1) + 29 * f4b q := by
  unfold X0 X2
  rw [← umean_mul_left, ← umean_mul_left, ← umean_const Choice (29 * f4b q), ← umean_add, ← umean_add, ← umean_add]
  exact umean_mono fun t => early_le hj hj' (zt_self t) P

theorem x2_le {q : Nat} {b0 b1 b2 b : ℚ} (hj : 1 ≤ j) (P : Pr q b0 b1 b2 b) :
    X2 j q ≤ avgSig q (covDir (2 ^ j)) + c2 q b * X2 j (q + 1) + 77 * f4b q := by
  rw [dir_eq]
  unfold X2
  rw [← umean_mul_left, ← umean_const Choice (77 * f4b q), ← umean_add, ← umean_add]
  refine umean_mono fun t => ?_
  have := late_le hj (zt_self t) P
  have := pb_dir (q := q) j t
  linarith

end ShrincsGolfCandidate.CodeW.Fire
