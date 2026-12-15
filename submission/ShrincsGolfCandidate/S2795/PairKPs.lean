-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify
import Mathlib.Data.List.GetD
import Mathlib.RingTheory.PowerSeries.Basic
import ShrincsGolfCandidate.S2795.PairR0Def
/-! # Rounds 0 and 1 as power series (`PairKPs.lean`)

Every sum over the numbers of signatures in disjoint classes is `q! *` the coefficient of `X ^ q` in a product of series, one factor for each class. -/
namespace P512K
open Finset PowerSeries P512S
open scoped Nat
abbrev PS := PowerSeries ℚ
noncomputable def ex (γ : ℚ) : PS := mk fun n => γ ^ n / n !
/-- Two classes with a joint value `F`. -/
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

/-! ### Own groups -/
/-- `x` hits among the signatures of one group; `x` and `z` hits at two leaves. -/
noncomputable def aS (L : ℕ → ℕ → ℚ) (x : ℕ) : PS := mk fun N => if x ≤ N then L N x / N ! else 0
noncomputable def tS (T : Tb3) (x z : ℕ) : PS := mk fun N => if x + z ≤ N then T N x z / N ! else 0
theorem cut {M : Type*} [AddCommMonoid M] {N q : ℕ} (h : N ≤ q) (f : ℕ → M) : ∑ x ∈ range (q + 1), (if x ≤ N then f x else 0) = ∑ x ∈ range (N + 1), f x := by
  rw [← sum_filter]; congr 1; ext x; simp; omega
theorem dB_ps {q n : ℕ} {L F : ℕ → ℕ → ℚ} {G : ℕ → PS} (hF : ∀ x R, x + R ≤ q → F x R = (1 / n) ^ R * (R ! * coeff R (G x))) :
    bin1 q (dB q n L F) = (1 / n) ^ q * (q ! * coeff q (∑ x ∈ range (q + 1), aS L x * G x)) := by
  simp only [map_sum, cm]
  rw [sum_comm, mul_sum, mul_sum]
  unfold bin1 dB
  refine sum_congr rfl fun N hN => ?_
  have hN := Nat.lt_succ_iff.mp (mem_range.mp hN)
  have e : ∀ x ∈ range (q + 1), coeff N (aS L x) * coeff (q - N) (G x) = if x ≤ N then L N x / N ! * coeff (q - N) (G x) else 0 := fun x _ => by
    rw [aS, coeff_mk]; split_ifs <;> ring
  rw [sum_congr rfl e, cut hN, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [hF x _ (by have := mem_range.mp hx; omega), ch hN, show ((1 : ℚ) / n) ^ q = (1 / n) ^ N * (1 / n) ^ (q - N) by rw [← pow_add]; congr 1; omega]
  have := f0 N; have := f0 (q - N)
  field_simp
theorem tB_ps {q n : ℕ} {T : Tb3} {F : ℕ → ℕ → ℕ → ℚ} {G : ℕ → ℕ → PS} (hF : ∀ x z R, x + z + R ≤ q → F x z R = (1 / n) ^ R * (R ! * coeff R (G x z))) :
    bin1 q (tB q n T F) = (1 / n) ^ q * (q ! * coeff q (∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), tS T x z * G x z)) := by
  have sw : coeff q (∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), tS T x z * G x z) = ∑ N ∈ range (q + 1), ∑ x ∈ range (N + 1), ∑ z ∈ range (N - x + 1), T N x z / N ! * coeff (q - N) (G x z) := by
    simp only [map_sum, cm]
    have e : ∀ x ∈ range (q + 1), (∑ z ∈ range (q - x + 1), ∑ i ∈ range (q + 1), coeff i (tS T x z) * coeff (q - i) (G x z)) = ∑ N ∈ range (q + 1), if x ≤ N then ∑ z ∈ range (N - x + 1), T N x z / N ! * coeff (q - N) (G x z) else 0 := fun x hx => by
      rw [sum_comm]
      refine sum_congr rfl fun N hN => ?_
      have hN := mem_range.mp hN
      split_ifs with h
      · rw [← cut (show N - x ≤ q - x by omega)]
        refine sum_congr rfl fun z _ => ?_
        rw [tS, coeff_mk]
        by_cases hz : x + z ≤ N
        · rw [if_pos hz, if_pos (by omega)]
        · rw [if_neg hz, if_neg (by omega), zero_mul]
      · exact sum_eq_zero fun z _ => by rw [tS, coeff_mk, if_neg (by omega), zero_mul]
    rw [sum_congr rfl e, sum_comm]
    exact sum_congr rfl fun N hN => cut (Nat.lt_succ_iff.mp (mem_range.mp hN)) _
  rw [sw, mul_sum, mul_sum]
  unfold bin1 tB
  refine sum_congr rfl fun N hN => ?_
  have hN := Nat.lt_succ_iff.mp (mem_range.mp hN)
  simp only [mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  rw [hF x z _ (by have := mem_range.mp hx; have := mem_range.mp hz; omega), ch hN, show ((1 : ℚ) / n) ^ q = (1 / n) ^ N * (1 / n) ^ (q - N) by rw [← pow_add]; congr 1; omega]
  have := f0 N; have := f0 (q - N)
  field_simp
theorem pB_ps {q n : ℕ} {L : ℕ → ℕ → ℚ} {F : ℕ → ℕ → ℕ → ℚ} {G : ℕ → ℕ → PS} (hF : ∀ x z R, x + z + R ≤ q → F x z R = (1 / n) ^ R * (R ! * coeff R (G x z))) :
    bin2 q (pB q n L F) = (1 / n) ^ q * (q ! * coeff q (∑ x ∈ range (q + 1), ∑ z ∈ range (q + 1), aS L x * (aS L z * G x z))) := by
  have sw : coeff q (∑ x ∈ range (q + 1), ∑ z ∈ range (q + 1), aS L x * (aS L z * G x z)) = ∑ N ∈ range (q + 1), ∑ M ∈ range (q - N + 1), ∑ x ∈ range (N + 1), ∑ z ∈ range (M + 1), L N x / N ! * (L M z / M ! * coeff (q - N - M) (G x z)) := by
    simp only [map_sum, cm]
    calc _ = ∑ x ∈ range (q + 1), ∑ N ∈ range (q + 1), ∑ z ∈ range (q + 1), coeff N (aS L x) * ∑ M ∈ range (q - N + 1), coeff M (aS L z) * coeff (q - N - M) (G x z) := sum_congr rfl fun x _ => sum_comm
      _ = ∑ N ∈ range (q + 1), ∑ x ∈ range (q + 1), ∑ z ∈ range (q + 1), coeff N (aS L x) * ∑ M ∈ range (q - N + 1), coeff M (aS L z) * coeff (q - N - M) (G x z) := sum_comm
      _ = _ := sum_congr rfl fun N hN => ?_
    have hN := Nat.lt_succ_iff.mp (mem_range.mp hN)
    have e : ∀ x ∈ range (q + 1), (∑ z ∈ range (q + 1), coeff N (aS L x) * ∑ M ∈ range (q - N + 1), coeff M (aS L z) * coeff (q - N - M) (G x z)) =
        if x ≤ N then ∑ M ∈ range (q - N + 1), ∑ z ∈ range (M + 1), L N x / N ! * (L M z / M ! * coeff (q - N - M) (G x z)) else 0 := fun x _ => by
      rw [aS, coeff_mk]
      split_ifs
      · simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun M hM => ?_
        rw [← cut (show M ≤ q by have := mem_range.mp hM; omega)]
        refine sum_congr rfl fun z _ => ?_
        rw [aS, coeff_mk]; split_ifs <;> ring
      · simp
    rw [sum_congr rfl e, cut hN, sum_comm]
  rw [sw, mul_sum, mul_sum]
  unfold bin2 pB
  refine sum_congr rfl fun N hN => ?_
  have hN := Nat.lt_succ_iff.mp (mem_range.mp hN)
  simp only [mul_sum]
  refine sum_congr rfl fun M hM => sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
  have hM := Nat.lt_succ_iff.mp (mem_range.mp hM)
  rw [hF x z _ (by have := mem_range.mp hx; have := mem_range.mp hz; omega), ch hN, ch hM, show ((1 : ℚ) / n) ^ q = (1 / n) ^ (N + M) * (1 / n) ^ (q - N - M) by rw [← pow_add]; congr 1; omega]
  have := f0 N; have := f0 M; have := f0 (q - N); have := f0 (q - N - M)
  field_simp
/-- Terms with more than `q` hits vanish. -/
theorem pS_cut {q : ℕ} (L : ℕ → ℕ → ℚ) (G : ℕ → ℕ → PS) : coeff q (∑ x ∈ range (q + 1), ∑ z ∈ range (q + 1), aS L x * (aS L z * G x z)) = coeff q (∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), aS L x * (aS L z * G x z)) := by
  simp only [map_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.mp hx
  refine (sum_subset (range_mono (by omega)) fun z _ hz => ?_).symm
  have hz : q < x + z := by simp at hz; omega
  rw [cm]
  refine sum_eq_zero fun N hN => ?_
  rw [aS, coeff_mk]
  split_ifs with h
  · rw [cm, sum_eq_zero fun M hM => ?_, mul_zero]
    rw [aS, coeff_mk, if_neg (by have := mem_range.mp hM; omega), zero_mul]
  · rw [zero_mul]
end P512K
