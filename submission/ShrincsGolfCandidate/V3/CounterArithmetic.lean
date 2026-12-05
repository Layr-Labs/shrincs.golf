import ShrincsGolfCandidate.V3.CounterWire

namespace ShrincsGolfCandidate.V3.CounterWire

open ShrincsGolf

theorem htLow_lt (c : Groups) (i : Fin 4) : htLowDigit c i < 32768 := by
  fin_cases i
  · exact c.lo0.isLt
  · exact c.lo1.isLt
  · exact c.lo2.isLt
  · exact c.lo3.isLt

/-! ### Exact properties of `choose1..choose4` and `findLargest` for `n ≤ 85` -/

private theorem choose1_eq (n : Nat) : choose1 n = n.choose 1 := by simp [choose1]

private theorem choose2_eq (n : Nat) (hn : n ≤ 85) : choose2 n = n.choose 2 := by
  revert n; decide

private theorem choose3_eq (n : Nat) (hn : n ≤ 85) : choose3 n = n.choose 3 := by
  revert n; decide

private theorem choose4_eq (n : Nat) (hn : n ≤ 85) : choose4 n = n.choose 4 := by
  revert n; decide

private theorem choose2_succ (n : Nat) (hn : n ≤ 84) : choose2 (n + 1) = choose2 n + choose1 n := by
  revert n; decide

private theorem choose3_succ (n : Nat) (hn : n ≤ 84) : choose3 (n + 1) = choose3 n + choose2 n := by
  revert n; decide

private theorem choose4_succ (n : Nat) (hn : n ≤ 84) : choose4 (n + 1) = choose4 n + choose3 n := by
  revert n; decide

private theorem mono_of_step (f : Nat → Nat) (hstep : ∀ n ≤ 84, f n ≤ f (n + 1)) :
    ∀ a b, a ≤ b → b ≤ 85 → f a ≤ f b := by
  intro a b hab hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    exact (ih (by omega) (by omega)).trans (hstep (a + k) (by omega))

private theorem choose2_mono (a b : Nat) (hab : a ≤ b) (hb : b ≤ 85) : choose2 a ≤ choose2 b :=
  mono_of_step choose2 (fun n hn => by have := choose2_succ n hn; omega) a b hab hb
private theorem choose3_mono (a b : Nat) (hab : a ≤ b) (hb : b ≤ 85) : choose3 a ≤ choose3 b :=
  mono_of_step choose3 (fun n hn => by have := choose3_succ n hn; omega) a b hab hb
private theorem choose4_mono (a b : Nat) (hab : a ≤ b) (hb : b ≤ 85) : choose4 a ≤ choose4 b :=
  mono_of_step choose4 (fun n hn => by have := choose4_succ n hn; omega) a b hab hb

private theorem findLargest_le (f : Nat → Nat) (rem : Nat) : ∀ hi, findLargest f rem hi ≤ hi
  | 0 => le_refl 0
  | n + 1 => by
    unfold findLargest
    split_ifs
    · exact le_refl _
    · exact (findLargest_le f rem n).trans (Nat.le_succ n)

private theorem findLargest_spec (f : Nat → Nat) (hf0 : f 0 = 0)
    (hmono : ∀ a b, a ≤ b → b ≤ 85 → f a ≤ f b) (rem : Nat) :
    ∀ hi, hi ≤ 85 →
      let x := findLargest f rem hi
      x ≤ hi ∧ f x ≤ rem ∧ (∀ y, x < y → y ≤ hi → rem < f y)
  | 0, _ => ⟨le_refl 0, by simp [findLargest, hf0], fun y hy hle => by omega⟩
  | n + 1, hhi => by
    unfold findLargest
    by_cases h : f (n + 1) ≤ rem
    · rw [if_pos h]
      exact ⟨le_refl _, h, fun y hy hle => by omega⟩
    · rw [if_neg h]
      have ih := findLargest_spec f hf0 hmono rem n (by omega)
      refine ⟨ih.1.trans (Nat.le_succ n), ih.2.1, fun y hy hle => ?_⟩
      by_cases heq : y = n + 1
      · subst heq; omega
      · exact ih.2.2 y hy (by omega)

private theorem findLargest_eq (f : Nat → Nat) (hf0 : f 0 = 0)
    (hmono : ∀ a b, a ≤ b → b ≤ 85 → f a ≤ f b) (rem hi x : Nat)
    (hhi : hi ≤ 85) (hx : x ≤ hi) (hle : f x ≤ rem) (hlt : rem < f (x + 1)) :
    findLargest f rem hi = x := by
  have hs := findLargest_spec f hf0 hmono rem hi hhi
  set y := findLargest f rem hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · have := hs.2.2 x hlt' hx
    omega
  · have h1 : x + 1 ≤ y := by omega
    have h2 : f (x + 1) ≤ f y := hmono (x + 1) y h1 (hs.1.trans hhi)
    have h3 : f y ≤ rem := hs.2.1
    omega

theorem simplexRank_lt (h0 h1 h2 h3 : Nat) (hsum : h0 + h1 + h2 + h3 ≤ 81) :
    simplexRank h0 h1 h2 h3 < simplexCard := by
  unfold simplexRank
  set x0 := h0
  set x1 := x0 + h1 + 1
  set x2 := x1 + h2 + 1
  set x3 := x2 + h3 + 1
  have hx3 : x3 ≤ 84 := by omega
  have h1 : choose1 x0 < choose1 x1 := by unfold choose1; omega
  have h2 : choose1 x0 + choose2 x1 < choose2 x2 := by
    have ha := choose2_succ x1 (by omega)
    have hb := choose2_mono (x1 + 1) x2 (by omega) (by omega)
    omega
  have h3 : choose1 x0 + choose2 x1 + choose3 x2 < choose3 x3 := by
    have ha := choose3_succ x2 (by omega)
    have hb := choose3_mono (x2 + 1) x3 (by omega) (by omega)
    omega
  have h4 : choose1 x0 + choose2 x1 + choose3 x2 + choose4 x3 < choose4 85 := by
    have ha := choose4_succ x3 (by omega)
    have hb := choose4_mono (x3 + 1) 85 (by omega) (le_refl 85)
    omega
  have hc85 : choose4 85 = simplexCard := by decide
  change choose1 x0 + choose2 x1 + choose3 x2 + choose4 x3 < simplexCard
  omega

theorem simplexUnrank_simplexRank (h0 h1 h2 h3 : Nat) (hsum : h0 + h1 + h2 + h3 ≤ 81) :
    simplexUnrankTuple (simplexRank h0 h1 h2 h3) = (h0, h1, h2, h3) := by
  unfold simplexRank simplexUnrankTuple
  dsimp only
  set x0 := h0
  set x1 := x0 + h1 + 1
  set x2 := x1 + h2 + 1
  set x3 := x2 + h3 + 1
  have b1 : choose1 x0 < choose1 x1 := by unfold choose1; omega
  have b2 : choose1 x0 + choose2 x1 < choose2 x2 := by
    have := choose2_succ x1 (by omega); have := choose2_mono (x1 + 1) x2 (by omega) (by omega); omega
  have b3 : choose1 x0 + choose2 x1 + choose3 x2 < choose3 x3 := by
    have := choose3_succ x2 (by omega); have := choose3_mono (x2 + 1) x3 (by omega) (by omega); omega
  have b4 : choose1 x0 + choose2 x1 + choose3 x2 + choose4 x3 < choose4 (x3 + 1) := by
    have := choose4_succ x3 (by omega); omega
  have fx3 : findLargest choose4 (choose1 x0 + choose2 x1 + choose3 x2 + choose4 x3) 84 = x3 :=
    findLargest_eq choose4 rfl choose4_mono _ 84 x3 (by omega) (by omega) (by omega) b4
  rw [fx3, Nat.add_sub_cancel]
  have fx2 : findLargest choose3 (choose1 x0 + choose2 x1 + choose3 x2) (x3 - 1) = x2 :=
    findLargest_eq choose3 rfl choose3_mono _ (x3 - 1) x2 (by omega) (by omega) (by omega)
      (by have := choose3_succ x2 (by omega); omega)
  rw [fx2, Nat.add_sub_cancel]
  have fx1 : findLargest choose2 (choose1 x0 + choose2 x1) (x2 - 1) = x1 :=
    findLargest_eq choose2 rfl choose2_mono _ (x2 - 1) x1 (by omega) (by omega) (by omega)
      (by have := choose2_succ x1 (by omega); omega)
  rw [fx1, Nat.add_sub_cancel]
  have hx0 : choose1 x0 = h0 := rfl
  simp only [hx0]
  exact Prod.ext rfl (Prod.ext (by dsimp only [x0, x1]; omega)
    (Prod.ext (by dsimp only [x1, x2]; omega) (by dsimp only [x2, x3]; omega)))

theorem simplexUnrank_spec (r : Nat) (hr : r < simplexCard) :
    let (h0, h1, h2, h3) := simplexUnrankTuple r
    h0 + h1 + h2 + h3 ≤ 81 ∧ simplexRank h0 h1 h2 h3 = r := by
  unfold simplexUnrankTuple
  set x3 := findLargest choose4 r 84
  have s3 := findLargest_spec choose4 rfl choose4_mono r 84 (by omega)
  change x3 ≤ 84 ∧ choose4 x3 ≤ r ∧ (∀ y, x3 < y → y ≤ 84 → r < choose4 y) at s3
  have hr3 : r - choose4 x3 < choose3 x3 := by
    by_cases h84 : x3 = 84
    · have h1 : choose4 x3 = 1929501 := by rw [h84]; decide
      have h2 : choose3 x3 = 95284 := by rw [h84]; decide
      change r < 2024785 at hr
      omega
    · have hlt := s3.2.2 (x3 + 1) (by omega) (by omega)
      have hs := choose4_succ x3 (by omega)
      omega
  have hx3_ge : 3 ≤ x3 := by
    by_contra hlt
    have : choose3 x3 = 0 := by
      have : x3 ≤ 2 := by omega
      interval_cases x3 <;> decide
    omega
  set r3 := r - choose4 x3
  set x2 := findLargest choose3 r3 (x3 - 1)
  have s2 := findLargest_spec choose3 rfl choose3_mono r3 (x3 - 1) (by omega)
  change x2 ≤ x3 - 1 ∧ choose3 x2 ≤ r3 ∧ (∀ y, x2 < y → y ≤ x3 - 1 → r3 < choose3 y) at s2
  have hr2 : r3 - choose3 x2 < choose2 x2 := by
    by_cases htop : x2 = x3 - 1
    · have hs := choose3_succ x2 (by omega)
      have hx : x2 + 1 = x3 := by omega
      rw [hx] at hs
      omega
    · have hlt := s2.2.2 (x2 + 1) (by omega) (by omega)
      have hs := choose3_succ x2 (by omega)
      omega
  have hx2_ge : 2 ≤ x2 := by
    by_contra hlt
    have : choose2 x2 = 0 := by
      have : x2 ≤ 1 := by omega
      interval_cases x2 <;> decide
    omega
  set r2 := r3 - choose3 x2
  set x1 := findLargest choose2 r2 (x2 - 1)
  have s1 := findLargest_spec choose2 rfl choose2_mono r2 (x2 - 1) (by omega)
  change x1 ≤ x2 - 1 ∧ choose2 x1 ≤ r2 ∧ (∀ y, x1 < y → y ≤ x2 - 1 → r2 < choose2 y) at s1
  have hr1 : r2 - choose2 x1 < x1 := by
    by_cases htop : x1 = x2 - 1
    · have hs := choose2_succ x1 (by omega)
      have hx : x1 + 1 = x2 := by omega
      rw [hx] at hs
      unfold choose1 at hs
      omega
    · have hlt := s1.2.2 (x1 + 1) (by omega) (by omega)
      have hs := choose2_succ x1 (by omega)
      unfold choose1 at hs
      omega
  have hx1_ge : 1 ≤ x1 := by omega
  set x0 := r2 - choose2 x1
  have hx0_lt : x0 < x1 := hr1
  have hx1_lt : x1 < x2 := by have := s1.1; omega
  have hx2_lt : x2 < x3 := by have := s2.1; omega
  have hx3_le : x3 ≤ 84 := s3.1
  dsimp only
  refine ⟨?_, ?_⟩
  · change x0 + (x1 - x0 - 1) + (x2 - x1 - 1) + (x3 - x2 - 1) ≤ 81; omega
  unfold simplexRank
  dsimp only
  have e1 : x0 + (x1 - x0 - 1) + 1 = x1 := by omega
  have e2 : x1 + (x2 - x1 - 1) + 1 = x2 := by omega
  have e3 : x2 + (x3 - x2 - 1) + 1 = x3 := by omega
  rw [e1, e2, e3]
  change x0 + choose2 x1 + choose3 x2 + choose4 x3 = r
  omega

theorem htHighDigit_sum_le (r : Nat) (hr : r < simplexCard) :
    htHighDigit r 0 + htHighDigit r 1 + htHighDigit r 2 + htHighDigit r 3 ≤ 81 := by
  have hs := simplexUnrank_spec r hr
  unfold htHighDigit
  rcases h : simplexUnrankTuple r with ⟨h0, h1, h2, h3⟩
  rw [h] at hs
  exact hs.1

theorem htHighDigit_le_81 (r : Nat) (hr : r < simplexCard) (i : Fin 4) :
    htHighDigit r i ≤ 81 := by
  have hs := htHighDigit_sum_le r hr
  fin_cases i
  · exact le_trans (by omega : htHighDigit r 0 ≤ htHighDigit r 0 + htHighDigit r 1 + htHighDigit r 2 + htHighDigit r 3) hs
  · exact le_trans (by omega : htHighDigit r 1 ≤ htHighDigit r 0 + htHighDigit r 1 + htHighDigit r 2 + htHighDigit r 3) hs
  · exact le_trans (by omega : htHighDigit r 2 ≤ htHighDigit r 0 + htHighDigit r 1 + htHighDigit r 2 + htHighDigit r 3) hs
  · exact le_trans (by omega : htHighDigit r 3 ≤ htHighDigit r 0 + htHighDigit r 1 + htHighDigit r 2 + htHighDigit r 3) hs

theorem raw_expand (c : Groups) (hc : validGroups c) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i = groupSize i * index c i + j i % groupSize i := by
  have hgf : c.gF.toNat < 2097152 := c.gF.isLt
  have h0 : index c 1 < 82 * 32768 := by
    have := c.lo0.isLt; have := htHighDigit_le_81 c.rank.toNat hc 0
    change c.lo0.toNat + 32768 * htHighDigit c.rank.toNat 0 < 82 * 32768; omega
  have h1 : index c 2 < 82 * 32768 := by
    have := c.lo1.isLt; have := htHighDigit_le_81 c.rank.toNat hc 1
    change c.lo1.toNat + 32768 * htHighDigit c.rank.toNat 1 < 82 * 32768; omega
  have h2 : index c 3 < 82 * 32768 := by
    have := c.lo2.isLt; have := htHighDigit_le_81 c.rank.toNat hc 2
    change c.lo2.toNat + 32768 * htHighDigit c.rank.toNat 2 < 82 * 32768; omega
  have h3 : index c 4 < 82 * 32768 := by
    have := c.lo3.isLt; have := htHighDigit_le_81 c.rank.toNat hc 3
    change c.lo3.toNat + 32768 * htHighDigit c.rank.toNat 3 < 82 * 32768; omega
  fin_cases i
  · change (10 * c.gF.toNat + j 0 % 10) % 2 ^ 26 = 10 * c.gF.toNat + j 0 % 10
    have : j 0 % 10 < 10 := Nat.mod_lt _ (by decide)
    apply Nat.mod_eq_of_lt; omega
  · change (6 * index c 1 + j 1 % 6) % 2 ^ 25 = 6 * index c 1 + j 1 % 6
    have : j 1 % 6 < 6 := Nat.mod_lt _ (by decide)
    apply Nat.mod_eq_of_lt; omega
  · change (9 * index c 2 + j 2 % 9) % 2 ^ 25 = 9 * index c 2 + j 2 % 9
    have : j 2 % 9 < 9 := Nat.mod_lt _ (by decide)
    apply Nat.mod_eq_of_lt; omega
  · change (7 * index c 3 + j 3 % 7) % 2 ^ 25 = 7 * index c 3 + j 3 % 7
    have : j 3 % 7 < 7 := Nat.mod_lt _ (by decide)
    apply Nat.mod_eq_of_lt; omega
  · change (9 * index c 4 + j 4 % 9) % 2 ^ 25 = 9 * index c 4 + j 4 % 9
    have : j 4 % 9 < 9 := Nat.mod_lt _ (by decide)
    apply Nat.mod_eq_of_lt; omega

theorem quotient_expand (c : Groups) (hc : validGroups c) (j : Fin 5 → Nat) (i : Fin 5) :
    raw (expand c j) i / groupSize i = index c i := by
  have hpos : 0 < groupSize i := by fin_cases i <;> decide
  rw [raw_expand c hc, Nat.mul_add_div hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), Nat.add_zero]

theorem compress_expand (c : Groups) (hc : validGroups c) (j : Fin 5 → Nat) :
    compress (expand c j) = c := by
  have q0 : raw (expand c j) 0 / 10 = c.gF.toNat := quotient_expand c hc j 0
  have q1 : raw (expand c j) 1 / 6 = c.lo0.toNat + 32768 * htHighDigit c.rank.toNat 0 := quotient_expand c hc j 1
  have q2 : raw (expand c j) 2 / 9 = c.lo1.toNat + 32768 * htHighDigit c.rank.toNat 1 := quotient_expand c hc j 2
  have q3 : raw (expand c j) 3 / 7 = c.lo2.toNat + 32768 * htHighDigit c.rank.toNat 2 := quotient_expand c hc j 3
  have q4 : raw (expand c j) 4 / 9 = c.lo3.toNat + 32768 * htHighDigit c.rank.toNat 3 := quotient_expand c hc j 4
  have hlo0 : c.lo0.toNat < 32768 := c.lo0.isLt
  have hlo1 : c.lo1.toNat < 32768 := c.lo1.isLt
  have hlo2 : c.lo2.toNat < 32768 := c.lo2.isLt
  have hlo3 : c.lo3.toNat < 32768 := c.lo3.isLt
  apply Groups.ext <;> apply BitVec.eq_of_toNat_eq
  · change (raw (expand c j) 0 / 10) % 2097152 = c.gF.toNat
    rw [q0, Nat.mod_eq_of_lt c.gF.isLt]
  · change (raw (expand c j) 1 / 6) % 32768 = c.lo0.toNat
    rw [q1]; omega
  · change (raw (expand c j) 2 / 9) % 32768 = c.lo1.toNat
    rw [q2]; omega
  · change (raw (expand c j) 3 / 7) % 32768 = c.lo2.toNat
    rw [q3]; omega
  · change (raw (expand c j) 4 / 9) % 32768 = c.lo3.toNat
    rw [q4]; omega
  · change (simplexRank (raw (expand c j) 1 / 6 / 32768) (raw (expand c j) 2 / 9 / 32768)
        (raw (expand c j) 3 / 7 / 32768) (raw (expand c j) 4 / 9 / 32768)) % 2097152 = c.rank.toNat
    have d1 : raw (expand c j) 1 / 6 / 32768 = htHighDigit c.rank.toNat 0 := by rw [q1]; omega
    have d2 : raw (expand c j) 2 / 9 / 32768 = htHighDigit c.rank.toNat 1 := by rw [q2]; omega
    have d3 : raw (expand c j) 3 / 7 / 32768 = htHighDigit c.rank.toNat 2 := by rw [q3]; omega
    have d4 : raw (expand c j) 4 / 9 / 32768 = htHighDigit c.rank.toNat 3 := by rw [q4]; omega
    rw [d1, d2, d3, d4]
    have hs := simplexUnrank_spec c.rank.toNat hc
    unfold htHighDigit
    rcases ht : simplexUnrankTuple c.rank.toNat with ⟨h0, h1, h2, h3⟩
    rw [ht] at hs
    change simplexRank h0 h1 h2 h3 % 2097152 = c.rank.toNat
    rw [hs.2, Nat.mod_eq_of_lt c.rank.isLt]

theorem compress_valid (c : Raw) (hc : inSimplex c) : validGroups (compress c) := by
  have hsum : c.ht0.toNat / 6 / 32768 + c.ht1.toNat / 9 / 32768 +
      c.ht2.toNat / 7 / 32768 + c.ht3.toNat / 9 / 32768 ≤ 81 := by
    have := hc.2; omega
  have hlt := simplexRank_lt _ _ _ _ hsum
  have hlt21 : simplexCard < 2097152 := by decide
  unfold validGroups compress
  dsimp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt.trans hlt21)]
  exact hlt

theorem index_compress (c : Raw) (hc : inSimplex c) (i : Fin 5) :
    index (compress c) i = raw c i / groupSize i := by
  have hsum : c.ht0.toNat / 6 / 32768 + c.ht1.toNat / 9 / 32768 +
      c.ht2.toNat / 7 / 32768 + c.ht3.toNat / 9 / 32768 ≤ 81 := by
    have := hc.2; omega
  have hlt := simplexRank_lt _ _ _ _ hsum
  have hlt21 : simplexCard < 2097152 := by decide
  have cr : (compress c).rank.toNat =
      simplexRank (c.ht0.toNat / 6 / 32768) (c.ht1.toNat / 9 / 32768)
        (c.ht2.toNat / 7 / 32768) (c.ht3.toNat / 9 / 32768) :=
    Nat.mod_eq_of_lt (hlt.trans hlt21)
  have hu := simplexUnrank_simplexRank _ _ _ _ hsum
  have hi0 : htHighDigit (compress c).rank.toNat 0 = c.ht0.toNat / 6 / 32768 := by
    rw [cr]; unfold htHighDigit; rw [hu]; rfl
  have hi1 : htHighDigit (compress c).rank.toNat 1 = c.ht1.toNat / 9 / 32768 := by
    rw [cr]; unfold htHighDigit; rw [hu]; rfl
  have hi2 : htHighDigit (compress c).rank.toNat 2 = c.ht2.toNat / 7 / 32768 := by
    rw [cr]; unfold htHighDigit; rw [hu]; rfl
  have hi3 : htHighDigit (compress c).rank.toNat 3 = c.ht3.toNat / 9 / 32768 := by
    rw [cr]; unfold htHighDigit; rw [hu]; rfl
  fin_cases i
  · change (c.fts.toNat / 10) % 2097152 = c.fts.toNat / 10
    have := hc.1; apply Nat.mod_eq_of_lt; omega
  · change (c.ht0.toNat / 6) % 32768 + 32768 * htHighDigit (compress c).rank.toNat 0 = c.ht0.toNat / 6
    rw [hi0]; omega
  · change (c.ht1.toNat / 9) % 32768 + 32768 * htHighDigit (compress c).rank.toNat 1 = c.ht1.toNat / 9
    rw [hi1]; omega
  · change (c.ht2.toNat / 7) % 32768 + 32768 * htHighDigit (compress c).rank.toNat 2 = c.ht2.toNat / 7
    rw [hi2]; omega
  · change (c.ht3.toNat / 9) % 32768 + 32768 * htHighDigit (compress c).rank.toNat 3 = c.ht3.toNat / 9
    rw [hi3]; omega

theorem expand_compress (c : Raw) (hc : inSimplex c) :
    expand (compress c) (fun i => raw c i % groupSize i) = c := by
  have eq (i : Fin 5) : raw (expand (compress c) (fun i => raw c i % groupSize i)) i = raw c i := by
    rw [raw_expand (compress c) (compress_valid c hc), index_compress c hc, Nat.mod_mod]
    exact Nat.div_add_mod _ _
  apply Raw.ext <;> apply BitVec.eq_of_toNat_eq
  · exact eq 0
  · exact eq 1
  · exact eq 2
  · exact eq 3
  · exact eq 4

theorem pack_unpack (w : Bytes 2935) (hw : validGroups (readShort w).2) (j : Fin 5 → Nat) :
    pack (unpack w j) = w := by
  simp only [pack, unpack, read_writeLong, compress_expand _ hw, write_readShort]

theorem unpack_pack (w : Bytes 2938) (hw : inSimplex (readLong w).2) :
    unpack (pack w) (fun i => raw (readLong w).2 i % groupSize i) = w := by
  simp only [unpack, pack, read_writeShort, expand_compress _ hw, write_readLong]

end ShrincsGolfCandidate.V3.CounterWire
