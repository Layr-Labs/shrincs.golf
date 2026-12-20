-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Sheet
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ENNReal.Real

/-!
# Load weights (`CenLoad.lean`)

Binomial mass of load `j` at a position of weight `s` when the usable weight is anywhere between `Y y` and `Z`, against the table `pe`.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-- `p^j e^(-mp)` is largest at an end of `[a, b]` if its peak `j/m` is not inside. -/
theorem peak {m a b p : ℝ} (j : Nat) (hm : 0 ≤ m) (ha : 0 < a) (h1 : a ≤ p) (h2 : p ≤ b) (h : (j : ℝ) ≤ m * a ∨ m * b ≤ j) :
    p ^ j * Real.exp (-(m * p)) ≤ max (a ^ j * Real.exp (-(m * a))) (b ^ j * Real.exp (-(m * b))) := by
  have key : ∀ c : ℝ, 0 < c → (j : ℝ) * (p / c - 1) ≤ m * (p - c) → p ^ j * Real.exp (-(m * p)) ≤ c ^ j * Real.exp (-(m * c)) := by
    intro c hc hle
    have h3 : (p / c) ^ j ≤ Real.exp (m * (p - c)) := by
      calc (p / c) ^ j ≤ Real.exp (p / c - 1) ^ j :=
            pow_le_pow_left₀ (div_nonneg (ha.le.trans h1) hc.le) (by linarith [Real.add_one_le_exp (p / c - 1)]) _
        _ = Real.exp (j * (p / c - 1)) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr hle
    have e : p ^ j = c ^ j * (p / c) ^ j := by rw [← mul_pow, mul_div_cancel₀ _ hc.ne']
    calc p ^ j * Real.exp (-(m * p)) ≤ c ^ j * Real.exp (m * (p - c)) * Real.exp (-(m * p)) := by rw [e]; gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases h with h | h
  · refine (key a ha ?_).trans (le_max_left _ _)
    have : (j : ℝ) * (p / a - 1) = j * ((p - a) / a) := by field_simp
    rw [this]
    calc (j : ℝ) * ((p - a) / a) ≤ m * a * ((p - a) / a) := mul_le_mul_of_nonneg_right h (div_nonneg (by linarith) ha.le)
      _ = _ := by field_simp
  · have hb : 0 < b := ha.trans_le (h1.trans h2)
    refine (key b hb ?_).trans (le_max_right _ _)
    have : (j : ℝ) * (p / b - 1) = -(j * ((b - p) / b)) := by field_simp; ring
    rw [this]
    have h4 : m * b * ((b - p) / b) ≤ j * ((b - p) / b) := mul_le_mul_of_nonneg_right h (div_nonneg (by linarith) hb.le)
    have h5 : m * b * ((b - p) / b) = m * (b - p) := by field_simp
    linarith

/-- Binomial mass by the Poisson form. -/
theorem binom_le {n j d : Nat} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hj : j ≤ d) (hd : d ≤ n) :
    (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) * (p ^ j * Real.exp (-(((n - d : Nat) : ℝ) * p))) := by
  have a : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
  have b : (1 - p) ^ (n - j) ≤ Real.exp (-(((n - d : Nat) : ℝ) * p)) := by
    calc (1 - p) ^ (n - j) ≤ (1 - p) ^ (n - d) := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      _ ≤ Real.exp (-p) ^ (n - d) := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_assoc]
  exact mul_le_mul a (mul_le_mul_of_nonneg_left b (by positivity)) (by have : 0 ≤ 1 - p := by linarith
                                                                       positivity) (by positivity)

theorem cdv_le {a b : Nat} (hb : 0 < b) : (a : ℝ) / b ≤ Sheet.cdv a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : a ≤ Sheet.cdv a b * b := by
    unfold Sheet.cdv
    have h := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast this

theorem expsum_le (X : Nat) : (Sheet.expsum X : ℝ) ≤ (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) * Real.exp ((X : ℝ) / 2 ^ 80) := by
  have hg : ∀ (g : Nat → Nat) (n : Nat), (List.range n).foldl (fun s k => s + g k) 0 = ∑ k ∈ Finset.range n, g k := fun g n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  unfold Sheet.expsum
  rw [hg]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (X : ℝ) / 2 ^ 80 by positivity) 90
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ 89 := by have := Finset.mem_range.mp hk; omega
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hk) hf]
  have e : ((2 ^ (80 * 89) : Nat) : ℝ) = (2 ^ 80) ^ k * ((2 ^ (80 * (89 - k)) : Nat) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  rw [Nat.cast_mul, e, Nat.cast_pow]
  generalize ((2 ^ (80 * (89 - k)) : Nat) : ℝ) = B
  generalize (Nat.factorial 89 : ℝ) = F
  have : ((2 : ℝ) ^ 80) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 80 = T at *
  rw [div_pow]; field_simp

theorem Y_facts : ∀ y < 3, 0 < Sheet.Y y ∧ Sheet.Y y ≤ Sheet.Z ∧ 36 < Sheet.Y y := by decide +kernel

end ShrincsGolfCandidate.S2795.Cen
