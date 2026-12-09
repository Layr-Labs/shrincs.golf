import ShrincsGolfCandidate.S2795.Sheet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Numbers of the failed-leaf tail (`TailNum.lean`)

`C(n, k) p^k` for each layer, with `n` leaves, limit `k` and leaf failure probability `p = 2^-B + (q / 10^7)^14`.
The general lemmas are those of `M167_2832/PRTail.lean` and `M167_2832/KeyTail.lean`.
-/

namespace ShrincsGolfCandidate.S2795.Tail

open scoped BigOperators

set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

private theorem pow_le_three_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_three_pow_mul_factorial k
    have hstep : ((k + 1 : Nat) : ℝ) ^ (k + 1) ≤ (3 : ℝ) * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := by
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < (m + 1 : Nat) := by positivity
        have h1 : ((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ) = 1 + 1 / ((m + 1 : Nat) : ℝ) := by
          push_cast; field_simp
        have hexp : (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : Nat) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m + 1 : Nat) : ℝ))]) _
            _ = Real.exp (((m + 1 : Nat) : ℝ) * (1 / ((m + 1 : Nat) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hrat : (((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ 3 := by
          rw [h1]; exact hexp.trans he3
        rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hrat
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ ((m + 1 + 1 : Nat) : ℝ) by positivity)
        linarith
    calc ((k + 1 : Nat) : ℝ) ^ (k + 1)
        ≤ 3 * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := hstep
      _ ≤ 3 * ((k + 1 : Nat) : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

/-- Factorial-free Stirling ratio bound:
    if `3 * n * d ≤ a * k * 2^b`, `a^m * 2 ≤ d^m`, and `E ≤ k / m`, then
    `C(n, k) · (2^-b)^k ≤ 2^-E`. -/
theorem tail_stirling_ratio {n k b a d m E : Nat} (hk0 : 0 < k) (hd0 : 0 < d) (hm0 : 0 < m)
    (h1 : 3 * n * d ≤ a * k * 2 ^ b) (h2 : a ^ m * 2 ≤ d ^ m) (h3 : E ≤ k / m) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hst := pow_le_three_pow_mul_factorial k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hkr : (k : ℝ) ^ k / k.factorial ≤ (3 : ℝ) ^ k := (div_le_iff₀ hf).mpr hst
  have hch : (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
    calc (n.choose k : ℝ) * (k : ℝ) ^ k
        ≤ ((n : ℝ) ^ k / k.factorial) * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by ring
      _ ≤ (n : ℝ) ^ k * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_left hkr (by positivity)
      _ = (3 : ℝ) ^ k * (n : ℝ) ^ k := mul_comm _ _
  have hratio : 3 * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ (a : ℝ) / (d : ℝ) := by
    have hR : (3 * n * d : ℝ) ≤ (a * k * 2 ^ b : ℝ) := by exact_mod_cast h1
    have hden : (0 : ℝ) < (k : ℝ) * (2 : ℝ) ^ b := mul_pos hkpos (by positivity)
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ hden hdpos]
    linarith
  have had_pow : ((a : ℝ) / (d : ℝ)) ^ m ≤ (2 : ℝ)⁻¹ := by
    rw [div_pow, div_le_iff₀ (pow_pos hdpos m)]
    have hR : ((a ^ m * 2 : Nat) : ℝ) ≤ ((d ^ m : Nat) : ℝ) := by exact_mod_cast h2
    push_cast at hR
    linarith
  have had_le1 : (a : ℝ) / (d : ℝ) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow1 : (1 : ℝ) < ((a : ℝ) / (d : ℝ)) ^ m := one_lt_pow₀ hgt hm0.ne'
    linarith
  have hmE : m * E ≤ k := by
    have := Nat.mul_div_le k m
    exact (Nat.mul_le_mul_left m h3).trans this
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k
      ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k * (((2 : ℝ) ^ b)⁻¹) ^ k := mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (3 * (n : ℝ) / (k : ℝ) * ((2 : ℝ) ^ b)⁻¹) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((a : ℝ) / (d : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ ≤ ((a : ℝ) / (d : ℝ)) ^ (m * E) := pow_le_pow_of_le_one (by positivity) had_le1 hmE
    _ = (((a : ℝ) / (d : ℝ)) ^ m) ^ E := pow_mul _ m E
    _ ≤ ((2 : ℝ)⁻¹) ^ E := pow_le_pow_left₀ (by positivity) had_pow E
    _ = ((2 : ℝ) ^ E)⁻¹ := by rw [inv_pow]

theorem tail_num {n k b E : Nat} (h : n ^ k * 2 ^ E ≤ k.factorial * 2 ^ (b * k)) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹ := by
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hh : ((n ^ k * 2 ^ E : Nat) : ℝ) ≤ ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) := by exact_mod_cast h
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hD : (0 : ℝ) < ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) := by positivity
  calc (n.choose k : ℝ) * (((2 : ℝ) ^ b)⁻¹) ^ k ≤ (n : ℝ) ^ k / k.factorial * (((2 : ℝ) ^ b)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((n ^ k * 2 ^ E : Nat) : ℝ) / ((k.factorial * 2 ^ (b * k) : Nat) : ℝ) * ((2 : ℝ) ^ E)⁻¹ := by
        push_cast; rw [pow_mul]; field_simp
        rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ 1 * ((2 : ℝ) ^ E)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one hD).mpr hh) (by positivity)
    _ = ((2 : ℝ) ^ E)⁻¹ := one_mul _

theorem one_add_pow_le_two {x : ℝ} (hx : 0 ≤ x) {k : Nat} (hk : (k : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ k ≤ 2 := by
  have h1 : (1 + x) ^ k ≤ Real.exp x ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
  have h2 : Real.exp x ^ k = Real.exp (k * x) := by rw [← Real.exp_nat_mul]
  have h3 : Real.exp (k * x) ≤ Real.exp (Real.log 2) :=
    Real.exp_le_exp.mpr (hk.trans (by have := Real.log_two_gt_d9; linarith))
  rw [Real.exp_log (by norm_num)] at h3
  calc (1 + x) ^ k ≤ Real.exp x ^ k := h1
    _ = Real.exp (k * x) := h2
    _ ≤ 2 := h3

/-- A skip-cap term `x` far below `2^-B` costs at most a factor `2`. -/
theorem tail_with_cap {n k B E : Nat} {x : ℝ} (hx : 0 ≤ x)
    (htail : (n.choose k : ℝ) * (((2 : ℝ) ^ B)⁻¹) ^ k ≤ ((2 : ℝ) ^ E)⁻¹)
    (hsmall : (k : ℝ) * ((2 : ℝ) ^ B * x) ≤ 1 / 2) :
    (n.choose k : ℝ) * (((2 : ℝ) ^ B)⁻¹ + x) ^ k ≤ 2 * ((2 : ℝ) ^ E)⁻¹ := by
  have hs : ((2 : ℝ) ^ B)⁻¹ + x = ((2 : ℝ) ^ B)⁻¹ * (1 + (2 : ℝ) ^ B * x) := by
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hs, mul_pow, ← mul_assoc, mul_comm 2]
  exact mul_le_mul htail (one_add_pow_le_two (by positivity) hsmall) (by positivity) (by positivity)

/-! ### The numbers of the sheet -/

/-- Leaves of a layer in the whole hypertree. -/
def nLeaf : Nat → Nat | 0 => 423*512*960*512 | 1 => 423*512*960 | 2 => 423*512 | _ => 423

noncomputable def pR (l : Nat) : ℝ := ((2 : ℝ) ^ Sheet.B l)⁻¹ + ((Sheet.q l : ℝ) / 10 ^ 7) ^ 14

theorem pR_nonneg (l : Nat) : 0 ≤ pR l := by unfold pR; positivity

theorem t0 : ((nLeaf 0).choose (failStrong 0) : ℝ) * pR 0 ^ failStrong 0 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
  tail_with_cap (by positivity) (tail_stirling_ratio (a := 9978) (d := 10000) (m := 320) (by decide) (by decide) (by decide)
    Sheet.tail0.1 Sheet.tail0.2.1 Sheet.tail0.2.2) (by norm_num [failStrong, Sheet.q, htB])
theorem t1s : ((nLeaf 1).choose 83 : ℝ) * pR 1 ^ 83 ≤ 2 * ((2 : ℝ) ^ 28)⁻¹ :=
  tail_with_cap (by positivity) (tail_num Sheet.tail1.1) (by norm_num [Sheet.q, htB])
theorem t1w : ((nLeaf 1).choose 145 : ℝ) * pR 1 ^ 145 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
  tail_with_cap (by positivity) (tail_num Sheet.tail1.2) (by norm_num [Sheet.q, htB])
theorem t2s : ((nLeaf 2).choose 3 : ℝ) * pR 2 ^ 3 ≤ 2 * ((2 : ℝ) ^ 33)⁻¹ :=
  tail_with_cap (by positivity) (tail_num Sheet.tail2.1) (by norm_num [Sheet.q, htB])
theorem t2w : ((nLeaf 2).choose 13 : ℝ) * pR 2 ^ 13 ≤ 2 * ((2 : ℝ) ^ 164)⁻¹ :=
  tail_with_cap (by positivity) (tail_num Sheet.tail2.2) (by norm_num [Sheet.q, htB])
theorem t3s : ((nLeaf 3).choose 1 : ℝ) * pR 3 ^ 1 ≤ 27 / 32 * ((2 : ℝ) ^ 25)⁻¹ := by
  norm_num [nLeaf, pR, Sheet.q, htB, Nat.choose_one_right]
theorem t3w : ((nLeaf 3).choose 6 : ℝ) * pR 3 ^ 6 ≤ ((2 : ℝ) ^ 161)⁻¹ := by
  rw [show (nLeaf 3).choose 6 = 7677892247487 from by norm_num [nLeaf, Nat.choose]]
  norm_num [pR, Sheet.q, htB]

theorem sum_strong : ∑ l : Fin 4, ((nLeaf l.val).choose (failStrong l.val) : ℝ) * pR l.val ^ failStrong l.val ≤ 1 / 2 ^ 24 := by
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add t0 t1s) t2s) t3s).trans (by norm_num)

theorem sum_weak : ∑ l : Fin 4, ((nLeaf l.val).choose (failWeak l.val) : ℝ) * pR l.val ^ failWeak l.val ≤ 1 / 2 ^ 160 := by
  rw [Fin.sum_univ_four]
  exact (add_le_add (add_le_add (add_le_add t0 t1w) t2w) t3w).trans (by norm_num)

end ShrincsGolfCandidate.S2795.Tail
