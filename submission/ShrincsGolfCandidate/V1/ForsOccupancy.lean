import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# V1 FORS occupancy bound (`h = 40`, `k = 9`, `a = 16`, `q_s ≤ 2^40`)

Elementary algebraic proof that for `n ≤ 2^40` independent uniform tree selections out of `2^40`,
the expected FORS coverage probability satisfies:
  `∑_{r=0}^n Bin(n, 2^-40, r) * (1 - (1 - 2^-16)^r)^9 ≤ Bell_9 / 2^144 = 21147 / 2^144 < 1 / 2^129`
-/

namespace ShrincsGolfCandidate.V1.ForsOccupancy

open BigOperators

/-- Binomial weight `C(n, r) * p^r * (1 - p)^(n - r)` over `ℚ`. -/
def binomWeight (p : ℚ) (n r : Nat) : ℚ :=
  (Nat.choose n r : ℚ) * p ^ r * (1 - p) ^ (n - r)

/-- Coverage probability of `k = 9` FORS trees of height `a = 16` after `r` hits. -/
def forsCover (r : Nat) : ℚ :=
  (1 - (1 - (1 : ℚ) / 2 ^ 16) ^ r) ^ 9

theorem one_sub_pow_le_mul (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : Nat) :
    1 - (1 - x) ^ r ≤ (r : ℚ) * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - x) ^ r ≤ 1 := pow_le_one₀ h1 (by linarith)
    have h3 : (1 - x) ^ (r + 1) = (1 - x) ^ r * (1 - x) := pow_succ (1 - x) r
    push_cast
    nlinarith

theorem forsCover_le (r : Nat) : forsCover r ≤ (r : ℚ) ^ 9 / 2 ^ 144 := by
  have h1 : 0 ≤ 1 - (1 - (1 : ℚ) / 2 ^ 16) ^ r := by
    have : (1 - (1 : ℚ) / 2 ^ 16) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h2 : 1 - (1 - (1 : ℚ) / 2 ^ 16) ^ r ≤ (r : ℚ) * ((1 : ℚ) / 2 ^ 16) :=
    one_sub_pow_le_mul ((1 : ℚ) / 2 ^ 16) (by norm_num) (by norm_num) r
  calc forsCover r
      = (1 - (1 - (1 : ℚ) / 2 ^ 16) ^ r) ^ 9 := rfl
    _ ≤ ((r : ℚ) * ((1 : ℚ) / 2 ^ 16)) ^ 9 := pow_le_pow_left₀ h1 h2 9
    _ = (r : ℚ) ^ 9 / 2 ^ 144 := by ring

/-- Falling factorial `r * (r-1) * ... * (r-j+1)`. -/
def fall (r : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => fall r j * (r - j)

theorem choose_mul_fall (n r j : Nat) :
    Nat.choose n r * fall r j =
      if j ≤ r then Nat.choose (n - j) (r - j) * fall n j else 0 := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    by_cases hjr : j + 1 ≤ r
    · have hjr' : j ≤ r := by omega
      rw [if_pos hjr]
      simp only [fall, ← Nat.mul_assoc, ih, if_pos hjr']
      by_cases hjn : j + 1 ≤ n
      · have hstep : Nat.choose (n - j) (r - j) * (r - j) =
            (n - j) * Nat.choose (n - (j + 1)) (r - (j + 1)) := by
          have hr1 : r - j = (r - (j + 1)) + 1 := by omega
          have hn1 : n - j = (n - (j + 1)) + 1 := by omega
          rw [hr1, hn1]
          exact (Nat.add_one_mul_choose_eq (n - (j + 1)) (r - (j + 1))).symm
        calc Nat.choose (n - j) (r - j) * fall n j * (r - j)
            = (Nat.choose (n - j) (r - j) * (r - j)) * fall n j := by ring
          _ = ((n - j) * Nat.choose (n - (j + 1)) (r - (j + 1))) * fall n j := by rw [hstep]
          _ = Nat.choose (n - (j + 1)) (r - (j + 1)) * fall n j * (n - j) := by ring
      · have hlt0 : n - j < r - j := by omega
        have hc0 : Nat.choose (n - j) (r - j) = 0 := Nat.choose_eq_zero_of_lt hlt0
        have hnj : n - j = 0 := by omega
        rw [hc0, hnj]
        simp
    · rw [if_neg hjr]
      by_cases hjr' : j ≤ r
      · have : r - j = 0 := by omega
        simp [fall, this]
      · simp [fall, ← Nat.mul_assoc, ih, if_neg hjr']

theorem sum_binom_one (p : ℚ) (n : Nat) :
    ∑ r ∈ Finset.range (n + 1), binomWeight p n r = 1 := by
  have h := add_pow p (1 - p) n
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold binomWeight
  ring

theorem sum_binom_fall (p : ℚ) (n j : Nat) :
    ∑ r ∈ Finset.range (n + 1), binomWeight p n r * (fall r j : ℚ) =
      (fall n j : ℚ) * p ^ j := by
  by_cases hjn : j ≤ n
  · have hrew : ∀ r ∈ Finset.range (n + 1),
        binomWeight p n r * (fall r j : ℚ) =
        if j ≤ r then (fall n j : ℚ) * p ^ j * binomWeight p (n - j) (r - j) else 0 := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hc := congrArg (Nat.cast (R := ℚ)) (choose_mul_fall n r j)
      simp only [Nat.cast_mul] at hc
      by_cases hjr : j ≤ r
      · rw [if_pos hjr] at hc ⊢
        push_cast at hc
        unfold binomWeight
        have hpow : p ^ r = p ^ j * p ^ (r - j) := by rw [← pow_add, Nat.add_sub_of_le hjr]
        have hsub : n - r = n - j - (r - j) := by omega
        calc (Nat.choose n r : ℚ) * p ^ r * (1 - p) ^ (n - r) * (fall r j : ℚ)
            = ((Nat.choose n r : ℚ) * (fall r j : ℚ)) * p ^ r * (1 - p) ^ (n - r) := by ring
          _ = ((Nat.choose (n - j) (r - j) : ℚ) * (fall n j : ℚ)) * (p ^ j * p ^ (r - j)) *
                (1 - p) ^ (n - j - (r - j)) := by rw [hc, hpow, hsub]
          _ = (fall n j : ℚ) * p ^ j *
                ((Nat.choose (n - j) (r - j) : ℚ) * p ^ (r - j) * (1 - p) ^ (n - j - (r - j))) := by
              ring
      · rw [if_neg hjr] at hc ⊢
        simp only [Nat.cast_zero] at hc
        unfold binomWeight
        calc (Nat.choose n r : ℚ) * p ^ r * (1 - p) ^ (n - r) * (fall r j : ℚ)
            = ((Nat.choose n r : ℚ) * (fall r j : ℚ)) * p ^ r * (1 - p) ^ (n - r) := by ring
          _ = 0 := by rw [hc]; ring
    rw [Finset.sum_congr rfl hrew]
    rw [← Finset.sum_filter]
    have hbij :
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r => j ≤ r),
          (fall n j : ℚ) * p ^ j * binomWeight p (n - j) (r - j) =
        ∑ k ∈ Finset.range (n - j + 1), (fall n j : ℚ) * p ^ j * binomWeight p (n - j) k := by
      refine Finset.sum_bij (fun r _ => r - j) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
      · intro k hk
        refine ⟨k + j, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro r _; rfl
    rw [hbij, ← Finset.mul_sum, sum_binom_one, mul_one]
  · have hfall0 : ∀ a b, a < b → fall a b = 0 := by
      intro a b
      induction b with
      | zero => intro h; omega
      | succ b ih =>
        intro h
        simp only [fall]
        by_cases he : a = b
        · subst he; simp
        · rw [ih (by omega)]; simp
    rw [hfall0 n j (by omega), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [hfall0 r j (by omega), Nat.cast_zero, mul_zero]

theorem fall_le_pow (n j : Nat) : fall n j ≤ n ^ j := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    simp only [fall, pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le n j)

/-- Exact Stirling expansion of `r^9` in falling factorials:
`r^9 = ∑_{j=1}^9 S(9, j) * fall(r, j)` where `∑ S(9, j) = Bell_9 = 21147`. -/
theorem pow9_eq_stirling_fall (r : Nat) :
    (r : ℚ) ^ 9 =
      (fall r 1 : ℚ) + 255 * (fall r 2 : ℚ) + 3025 * (fall r 3 : ℚ) +
      7770 * (fall r 4 : ℚ) + 6951 * (fall r 5 : ℚ) + 2646 * (fall r 6 : ℚ) +
      462 * (fall r 7 : ℚ) + 36 * (fall r 8 : ℚ) + (fall r 9 : ℚ) := by
  -- For r < 9 check directly; for r >= 9 cast natural subtractions to Q and ring!
  by_cases hr : r < 9
  · interval_cases r <;> norm_num [fall]
  · have h1 : (r - 1 : Nat) = ((r : ℚ) - 1) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : (r - 2 : Nat) = ((r : ℚ) - 2) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h3 : (r - 3 : Nat) = ((r : ℚ) - 3) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h4 : (r - 4 : Nat) = ((r : ℚ) - 4) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h5 : (r - 5 : Nat) = ((r : ℚ) - 5) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h6 : (r - 6 : Nat) = ((r : ℚ) - 6) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h7 : (r - 7 : Nat) = ((r : ℚ) - 7) := by rw [Nat.cast_sub (by omega)]; norm_num
    have h8 : (r - 8 : Nat) = ((r : ℚ) - 8) := by rw [Nat.cast_sub (by omega)]; norm_num
    simp only [fall, Nat.sub_zero, Nat.one_mul, Nat.cast_mul, h1, h2, h3, h4, h5, h6, h7, h8]
    ring

theorem fors_occupancy_bound (n : Nat) (hn : n ≤ 2 ^ 40) :
    ∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * forsCover r ≤
      (1 : ℚ) / 2 ^ 129 := by
  have hp0 : (0 : ℚ) ≤ (1 : ℚ) / 2 ^ 40 := by norm_num
  have hp1 : (1 : ℚ) / 2 ^ 40 ≤ 1 := by norm_num
  have hbw : ∀ r, 0 ≤ binomWeight ((1 : ℚ) / 2 ^ 40) n r := fun r => by
    unfold binomWeight
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
  have hstep1 :
      ∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * forsCover r ≤
      (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (r : ℚ) ^ 9) / 2 ^ 144 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (forsCover_le r) (hbw r)
  have hnp : ∀ j : Nat, (fall n j : ℚ) * ((1 : ℚ) / 2 ^ 40) ^ j ≤ 1 := by
    intro j
    have h1 : (fall n j : ℚ) ≤ (n : ℚ) ^ j := by exact_mod_cast fall_le_pow n j
    have h2 : (n : ℚ) ≤ (2 ^ 40 : ℚ) := by exact_mod_cast hn
    have h3 : (n : ℚ) ^ j ≤ (2 ^ 40 : ℚ) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 j
    calc (fall n j : ℚ) * ((1 : ℚ) / 2 ^ 40) ^ j
        ≤ (2 ^ 40 : ℚ) ^ j * ((1 : ℚ) / 2 ^ 40) ^ j :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (pow_nonneg hp0 j)
      _ = ((2 ^ 40 : ℚ) * ((1 : ℚ) / 2 ^ 40)) ^ j := by rw [← mul_pow]
      _ = 1 := by norm_num
  have hmoment :
      ∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (r : ℚ) ^ 9 ≤ 21147 := by
    have hexp :
        ∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (r : ℚ) ^ 9 =
        (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 1 : ℚ)) +
        255 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 2 : ℚ)) +
        3025 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 3 : ℚ)) +
        7770 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 4 : ℚ)) +
        6951 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 5 : ℚ)) +
        2646 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 6 : ℚ)) +
        462 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 7 : ℚ)) +
        36 * (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 8 : ℚ)) +
        (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (fall r 9 : ℚ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow9_eq_stirling_fall r]; ring
    rw [hexp]
    simp only [sum_binom_fall]
    have f1 := hnp 1; have f2 := hnp 2; have f3 := hnp 3
    have f4 := hnp 4; have f5 := hnp 5; have f6 := hnp 6
    have f7 := hnp 7; have f8 := hnp 8; have f9 := hnp 9
    linarith
  calc ∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * forsCover r
      ≤ (∑ r ∈ Finset.range (n + 1), binomWeight ((1 : ℚ) / 2 ^ 40) n r * (r : ℚ) ^ 9) / 2 ^ 144 := hstep1
    _ ≤ (21147 : ℚ) / 2 ^ 144 := by linarith
    _ ≤ (1 : ℚ) / 2 ^ 129 := by norm_num

end ShrincsGolfCandidate.V1.ForsOccupancy
