import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.PowerSeries.Basic
import ShrincsGolfCandidate.S2795.PairR0Def
set_option debug.skipKernelTC true
namespace P512K
open Finset PowerSeries P512S
open scoped Nat
abbrev PS := PowerSeries ℚ
noncomputable def ex (γ : ℚ) : PS := mk fun n => γ ^ n / n !
noncomputable def g2 (α β : ℚ) (F : ℕ → ℕ → ℚ) : PS := mk fun s => ∑ j ∈ range (s + 1), α ^ j * β ^ (s - j) * F j (s - j) / (j ! * (s - j)!)
theorem cm (a b : PS) (n : ℕ) : coeff n (a * b) = ∑ i ∈ range (n + 1), coeff i a * coeff (n - i) b := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i a * coeff j b]
theorem f0 (n : ℕ) : (n ! : ℚ) ≠ 0 := by positivity
theorem ch {n i : ℕ} (h : i ≤ n) : (n.choose i : ℚ) = n ! / (i ! * (n - i)!) := Nat.cast_choose ℚ h
theorem tri_ps (n : ℕ) (α β γ : ℚ) (F : ℕ → ℕ → ℚ) : tri n α β γ F = n ! * coeff n (g2 α β F * ex γ) := by
  have e : ∀ s ∈ range (n + 1), coeff s (g2 α β F) * coeff (n - s) (ex γ) = ∑ k ∈ range (s + 1), α ^ k * β ^ (s - k) * F k (s - k) / (k ! * (s - k)!) * (γ ^ (n - (k + (s - k))) / (n - (k + (s - k)))!) := fun s hs => by
    rw [g2, ex, coeff_mk, coeff_mk, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [cm, sum_congr rfl e, sum_range_diag_flip (n + 1) fun j i => α ^ j * β ^ i * F j i / (j ! * i !) * (γ ^ (n - (j + i)) / (n - (j + i))!), mul_sum]
  unfold tri bin
  refine sum_congr rfl fun j hj => ?_
  have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Nat.succ_sub hj, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [ch hj, ch hi, Nat.sub_sub]
  have := f0 j; have := f0 i; have := f0 (n - j); have := f0 (n - (j + i))
  field_simp
noncomputable def aS (L : ℕ → ℕ → ℚ) (x : ℕ) : PS := mk fun N => if x ≤ N then L N x / N ! else 0
noncomputable def tS (T : Tb3) (x z : ℕ) : PS := mk fun N => if x + z ≤ N then T N x z / N ! else 0
theorem cut {M : Type*} [AddCommMonoid M] {N q : ℕ} (h : N ≤ q) (f : ℕ → M) : ∑ x ∈ range (q + 1), (if x ≤ N then f x else 0) = ∑ x ∈ range (N + 1), f x := by
  rw [← sum_filter]; congr 1; ext x; simp; omega
end P512K
