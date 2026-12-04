/-
MIX stream: sums of fractions evaluated by the kernel as one natural number.

A sum `∑_{i<m} a i / b i` of rationals with large, unrelated denominators is bounded above (below) by
`sumUp S a b m / S` (`sumDn S a b m / S`), where every term is rounded up (down) to a multiple of `1 / S` with
one natural-number division.  The two evaluators are structural recursions on naturals, so `decide +kernel`
computes them with the kernel's GMP arithmetic; nothing is rational on the kernel's side.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset

/-- `∑_{i<m} f i` by structural recursion: the kernel-friendly twin of `Finset.sum (range m)`. -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumTo f m + f m

theorem sumTo_eq (f : ℕ → ℕ) (m : ℕ) : sumTo f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo, ih, Finset.sum_range_succ]

/-- `∑_{i<m} (⌊a i · S / b i⌋ + 1)`: the terms `a i / b i` rounded up at scale `1 / S`. -/
def sumUp (S : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumUp S a b m + (a m * S / b m + 1)

/-- `∑_{i<m} ⌊a i · S / b i⌋`: the terms `a i / b i` rounded down at scale `1 / S`. -/
def sumDn (S : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumDn S a b m + a m * S / b m

theorem div_le_up (S a b : ℕ) (hS : 0 < S) (hb : 0 < b) :
    (a : ℚ) / b ≤ ((a * S / b + 1 : ℕ) : ℚ) / S := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  rw [div_le_div_iff₀ hb' hS']
  have h : a * S ≤ (a * S / b + 1) * b := by
    have := Nat.lt_mul_div_succ (a * S) hb
    rw [Nat.mul_comm b] at this
    exact this.le
  exact_mod_cast h

theorem dn_le_div (S a b : ℕ) (hS : 0 < S) (hb : 0 < b) :
    ((a * S / b : ℕ) : ℚ) / S ≤ (a : ℚ) / b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  rw [div_le_div_iff₀ hS' hb']
  have h : a * S / b * b ≤ a * S := Nat.div_mul_le_self _ _
  exact_mod_cast h

/-- A sum of fractions is at most its termwise rounding up. -/
theorem sum_le_sumUp (S : ℕ) (a b : ℕ → ℕ) (hS : 0 < S) (hb : ∀ i, 0 < b i) (m : ℕ) :
    ∑ i ∈ range m, (a i : ℚ) / b i ≤ (sumUp S a b m : ℚ) / S := by
  induction m with
  | zero => simp [sumUp]
  | succ m ih =>
    rw [Finset.sum_range_succ, sumUp, Nat.cast_add, add_div]
    exact add_le_add ih (div_le_up S (a m) (b m) hS (hb m))

/-- A sum of fractions is at least its termwise rounding down. -/
theorem sumDn_le_sum (S : ℕ) (a b : ℕ → ℕ) (hS : 0 < S) (hb : ∀ i, 0 < b i) (m : ℕ) :
    (sumDn S a b m : ℚ) / S ≤ ∑ i ∈ range m, (a i : ℚ) / b i := by
  induction m with
  | zero => simp [sumDn]
  | succ m ih =>
    rw [Finset.sum_range_succ, sumDn, Nat.cast_add, add_div]
    exact add_le_add ih (dn_le_div S (a m) (b m) hS (hb m))

end ShrincsGolfCandidate.BigRung.Mix
