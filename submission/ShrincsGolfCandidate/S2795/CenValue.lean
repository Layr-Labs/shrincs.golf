-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.CenSplit
import ShrincsGolfCandidate.S2795.CenBound

namespace ShrincsGolfCandidate.S2795.Cen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

theorem sm_eq (n : Nat) (g : Nat → Nat) : Sheet.sm n g = ∑ i ∈ Finset.range n, g i := by
  unfold Sheet.sm
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

def lo (y : Nat) (T : List (List Nat)) (k : Nat) : Nat := Sheet.sm 28 fun i => wy y k (i + 1) * Sheet.at2 T k (i + 1)

theorem far_eq (p : Nat → Nat → Nat) (k : Nat) (g : Nat → Nat) (u : Nat) (hu : u ≤ 64) (F : Nat → ℚ)
    (h1 : ∀ i, u ≤ i → i < 64 → F (i + 1) = (p k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * g (i + 1) : Nat))
    (h2 : ∀ i < 16, F (65 + i) = (p k (65 + i) * Sheet.at2 Sheet.Mf k 0 * g 80 : Nat))
    (h3 : ∀ i < 16, F (81 + i) = (p k (81 + i) * Sheet.at2 Sheet.Mf k 1 * g 96 : Nat))
    (h4 : ∀ i < 32, F (97 + i) = (p k (97 + i) * Sheet.at2 Sheet.Mf k 2 * g 128 : Nat)) :
    ∑ i ∈ Finset.range 128, F (i + 1) = ∑ i ∈ Finset.range u, F (i + 1) +
      ((Sheet.sm (64 - u) fun i => p k (i + (u + 1)) * Sheet.at2 Sheet.Mt k (i + (u + 1)) * g (i + (u + 1))) + Sheet.far p g k : Nat) := by
  have e : (128 : Nat) = u + (64 - u) + 16 + 16 + 32 := by omega
  rw [e, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  unfold Sheet.far
  rw [sm_eq, sm_eq, sm_eq, sm_eq]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have r1 : ∀ i ∈ Finset.range (64 - u), F (u + i + 1) = (p k (i + (u + 1)) : ℚ) * Sheet.at2 Sheet.Mt k (i + (u + 1)) * g (i + (u + 1)) := fun i hi => by
    have := Finset.mem_range.mp hi
    rw [h1 (u + i) (by omega) (by omega), show i + (u + 1) = u + i + 1 by omega]; push_cast; rfl
  have r2 : ∀ i ∈ Finset.range 16, F (u + (64 - u) + i + 1) = (p k (65 + i) : ℚ) * Sheet.at2 Sheet.Mf k 0 * g 80 := fun i hi => by
    rw [show u + (64 - u) + i + 1 = 65 + i by omega, h2 i (Finset.mem_range.mp hi)]; push_cast; rfl
  have r3 : ∀ i ∈ Finset.range 16, F (u + (64 - u) + 16 + i + 1) = (p k (81 + i) : ℚ) * Sheet.at2 Sheet.Mf k 1 * g 96 := fun i hi => by
    rw [show u + (64 - u) + 16 + i + 1 = 81 + i by omega, h3 i (Finset.mem_range.mp hi)]; push_cast; rfl
  have r4 : ∀ i ∈ Finset.range 32, F (u + (64 - u) + 16 + 16 + i + 1) = (p k (97 + i) : ℚ) * Sheet.at2 Sheet.Mf k 2 * g 128 := fun i hi => by
    rw [show u + (64 - u) + 16 + 16 + i + 1 = 97 + i by omega, h4 i (Finset.mem_range.mp hi)]; push_cast; rfl
  rw [Finset.sum_congr rfl r1, Finset.sum_congr rfl r2, Finset.sum_congr rfl r3, Finset.sum_congr rfl r4]
  ring

def hiB (k i : Nat) : ℚ := if i ≤ 28 then 0 else mB k i

noncomputable def gam : ℝ≥0∞ := ofQ (1 + 1 / 10 ^ 9)
theorem gam_one : 1 ≤ gam := by rw [← qone]; exact qmono (by norm_num)
theorem qpow {a : ℚ} (ha : 0 ≤ a) (n : Nat) : ofQ a ^ n = ofQ (a ^ n) := by
  unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

theorem pay (a D s x κ L H P : ℚ) (ha : 0 ≤ a) (hD : 0 < D) (hs : 0 ≤ s) (hL : 0 ≤ L) (h : a * x ≤ κ / 2 ^ 8 * (4 * D)) :
    a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) + a * (s * (H / 2 ^ 260)) ≤
      a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) + a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) := by
  have h1 : a * x / (4 * D) ≤ κ / 2 ^ 8 := by rw [div_le_iff₀ (by positivity)]; exact h
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a * s * L / 2 ^ 285 by positivity)
  have e1 : a ^ 2 * (s * (x * (L / 2 ^ 285 + P / 2 ^ 440))) / (4 * D) =
      a * x / (4 * D) * (a * s * L / 2 ^ 285) + a ^ 2 * (s * x * P / 2 ^ 440) / (4 * D) := by ring
  have e2 : a * (s * (H * 2 ^ 33 + κ * L) / 2 ^ 293) = κ / 2 ^ 8 * (a * s * L / 2 ^ 285) + a * (s * (H / 2 ^ 260)) := by ring
  rw [e1, e2]; linarith

def heavy : ℚ := Sheet.s3 fun k => Sheet.sh 1 k * (lo 1 Sheet.Hc k / 2 ^ 260)

end ShrincsGolfCandidate.S2795.Cen
