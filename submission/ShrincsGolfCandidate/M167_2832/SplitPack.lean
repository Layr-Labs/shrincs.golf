-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import Mathlib.Algebra.Ring.GeomSum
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

/-! # Packed lists of naturals: slots of `W` bits (`SplitPack.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.SplitPack

open Finset

/-- Slot `i` of width `W` holds `f i`. -/
def pack (W n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * (2 ^ W) ^ i

variable {W : ℕ}

theorem pack_zero (f : ℕ → ℕ) : pack W 0 f = 0 := rfl

theorem pack_succ (n : ℕ) (f : ℕ → ℕ) : pack W (n + 1) f = f 0 + 2 ^ W * pack W n fun i => f (i + 1) := by
  unfold pack
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ => by ring

theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pack W n f = pack W n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem pack_lt : ∀ (n : ℕ) {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ W) → pack W n f < (2 ^ W) ^ n
  | 0, _, _ => by simp [pack]
  | n + 1, f, h => by
    have h0 := h 0 (by omega)
    have h1 := pack_lt n (f := fun i => f (i + 1)) fun i hi => h _ (by omega)
    rw [pack_succ, pow_succ']
    calc f 0 + 2 ^ W * pack W n (fun i => f (i + 1))
        < 2 ^ W + 2 ^ W * pack W n (fun i => f (i + 1)) := by omega
      _ = 2 ^ W * (pack W n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1

theorem pack_append (a b : ℕ) (f : ℕ → ℕ) :
    pack W (a + b) f = pack W a f + (2 ^ W) ^ a * pack W b fun i => f (a + i) := by
  unfold pack
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

theorem pack_mod {a : ℕ} (b : ℕ) {f : ℕ → ℕ} (h : ∀ i < a, f i < 2 ^ W) :
    pack W (a + b) f % (2 ^ W) ^ a = pack W a f := by
  rw [pack_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt a h)]

theorem pack_div {a : ℕ} (b : ℕ) {f : ℕ → ℕ} (h : ∀ i < a, f i < 2 ^ W) :
    pack W (a + b) f / (2 ^ W) ^ a = pack W b fun i => f (a + i) := by
  rw [pack_append, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pack_lt a h), Nat.zero_add]

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) : pack W n f + pack W n g = pack W n fun i => f i + g i := by
  unfold pack; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem pack_mul (n c : ℕ) (f : ℕ → ℕ) : pack W n f * c = pack W n fun i => f i * c := by
  unfold pack; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

/-- `n` slots equal to 1. -/
def ones (W n : ℕ) : ℕ := (2 ^ (W * n) - 1) / (2 ^ W - 1)

theorem ones_eq (hW : 0 < W) (n : ℕ) : ones W n = pack W n fun _ => 1 := by
  have h2 : 2 ≤ 2 ^ W := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  unfold ones pack
  simp only [one_mul]
  rw [Nat.geomSum_eq h2, pow_mul]

private theorem div_land {s : ℕ} (hs : s ≤ W) {a : ℕ} (b d : ℕ) (ha : a < 2 ^ W) :
    ((a + 2 ^ W * b) / 2 ^ s) &&& ((2 ^ (W - s) - 1) + 2 ^ W * d) = a / 2 ^ s + 2 ^ W * ((b / 2 ^ s) &&& d) := by
  have hc : 2 ^ (W - s) - 1 < 2 ^ W :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have ha' : a / 2 ^ s < 2 ^ W := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have has : a / 2 ^ s < 2 ^ (W - s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hs]; exact ha
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_div_two_pow, add_comm a, add_comm (2 ^ (W - s) - 1), add_comm (a / 2 ^ s),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ ha',
    Nat.testBit_two_pow_sub_one, Nat.testBit_and, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : i < W
  · simp only [h1, if_true]
    by_cases h2 : i < W - s
    · simp [h2, show i + s < W by omega]
    · have : a.testBit (i + s) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h2, this]
  · simp only [h1, if_false, show ¬ i + s < W by omega]
    rw [show i + s - W = i - W + s by omega]

/-- Slotwise division by `2 ^ s`, rounded up. -/
theorem pack_ceil {s : ℕ} (hs : s ≤ W) : ∀ (n : ℕ) {f : ℕ → ℕ}, (∀ i < n, f i + (2 ^ s - 1) < 2 ^ W) →
    ((pack W n f + pack W n fun _ => 2 ^ s - 1) / 2 ^ s) &&& (pack W n fun _ => 2 ^ (W - s) - 1) =
      pack W n fun i => (f i + (2 ^ s - 1)) / 2 ^ s
  | 0, _, _ => by simp [pack]
  | n + 1, f, h => by
    have ih := pack_ceil hs n (f := fun i => f (i + 1)) fun i hi => h _ (by omega)
    rw [pack_add] at ih ⊢
    rw [pack_succ, pack_succ, pack_succ, div_land hs _ _ (h 0 (by omega)), ih]

theorem pack_sum {J : Type*} (S : Finset J) (n : ℕ) (f : J → ℕ → ℕ) :
    ∑ j ∈ S, pack W n (f j) = pack W n fun i => ∑ j ∈ S, f j i := by
  unfold pack; simp_rw [sum_mul]; exact sum_comm

/-- Slot `i` of the product of a reversed kernel and a list of `n` values. -/
def cv (D n : ℕ) (w v : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ b ∈ range (D + 1), w b * if D ≤ i + b ∧ i + b < D + n then v (i + b - D) else 0

theorem cv_mid {D n l : ℕ} (h : l + D < n) (w v : ℕ → ℕ) : cv D n w v (D + l) = ∑ b ∈ range (D + 1), w b * v (l + b) := by
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  rw [if_pos (by omega)]
  congr 2; omega

theorem cv_le (D n : ℕ) (w v : ℕ → ℕ) {B : ℕ} (h : ∀ i, v i ≤ B) (i : ℕ) :
    cv D n w v i ≤ (∑ b ∈ range (D + 1), w b) * B := by
  unfold cv
  rw [sum_mul]
  exact sum_le_sum fun b _ => Nat.mul_le_mul_left _ (by split_ifs; exacts [h _, Nat.zero_le _])

/-- Product of a reversed kernel and a packed list. -/
theorem conv (D n : ℕ) (w v : ℕ → ℕ) :
    (∑ b ∈ range (D + 1), w b * (2 ^ W) ^ (D - b)) * pack W n v = pack W (D + n) (cv D n w v) := by
  unfold pack cv
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hbD : b ≤ D := by rw [mem_range] at hb; omega
  rw [mul_sum]
  symm
  rw [← sum_filter_add_sum_filter_not (range (D + n)) fun i => D ≤ i + b ∧ i + b < D + n]
  rw [add_eq_left.mpr (sum_eq_zero fun i hi => by rw [if_neg (mem_filter.mp hi).2]; simp)]
  refine sum_nbij' (fun i => i + b - D) (fun k => k + D - b) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_range] at hi ⊢; omega
  · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
  · intro i hi; simp only [mem_filter, mem_range] at hi; omega
  · intro k hk; simp only [mem_range] at hk; omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    rw [if_pos hi.2]
    have : (2 ^ W) ^ i = (2 ^ W) ^ (D - b) * (2 ^ W) ^ (i + b - D) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring

end ShrincsGolfCandidate.M167_2832.SplitPack
