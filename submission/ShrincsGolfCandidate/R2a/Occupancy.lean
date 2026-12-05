import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import ShrincsGolfCandidate.R2a.Params
import ShrincsGolfCandidate.V3.BgsCode

/-!
R2a BGS occupancy at delta 182018.

The 76 numerators are the V3 table. This module does not rebuild the DP.
It proves the lifetime sum at 448 trees and 2^40 signatures stays at most `rLo`.
Security composes the DP equality. The last numerator is 384081992838479.
-/

namespace ShrincsGolfCandidate.R2a.Occupancy

open ShrincsGolfCandidate.R2a.Params
open ShrincsGolfCandidate.V3.BgsCode
open BigOperators

def delta : Nat := Params.delta

theorem delta_eq : delta = 182018 := by decide

def trees : Nat := 448 * 2 ^ 28

def signatures : Nat := 2 ^ 40

theorem lifetime_balance : signatures * 7 = trees * 64 := by decide

def treeRate : ℚ := 1 / (trees : ℚ)

theorem moment : (signatures : ℚ) * treeRate = 64 / 7 := by
  norm_num [signatures, treeRate, trees]

/-- `(2/5) 2^-128` minus the `a2` point-mass term `(8/5) 2^-190`. -/
def rLo : ℚ := ((2 : ℚ) / 5) / 2 ^ 128 - ((8 : ℚ) / 5) / 2 ^ 190

def bgsN6 : Nat := 7640

def bgsN5 : Nat := 3150

theorem bgsN6_eq : bgsN6 = BGS_N6 := rfl

theorem bgsN5_eq : bgsN5 = BGS_N5 := rfl

def bgsN6Four : Nat := bgsN6 ^ 4

def bgsN6ThreeN5 : Nat := bgsN6 ^ 3 * bgsN5

/-- Accepted `H_MSG` outputs. Same shape as V3, with 448 trees and delta 182018. -/
def hmsgAcceptCount : Nat :=
  (delta * 448 * 2 ^ 23) * 2 ^ 64 * (bgsN6Four * 2 ^ 12) * (bgsN6ThreeN5 * 2 ^ 13)

def acceptRate : ℚ := (hmsgAcceptCount : ℚ) / 2 ^ 256

def scaledDen : Nat := 2 ^ 128

def zeroHitBound : ℚ := (106983 / 10 ^ 9) * (1000001 / 1000000)

def poissonTerm (q : Nat) : ℚ := (64 / 7 : ℚ) ^ q / q.factorial

def dpCounts : Array Nat := #[
  0, 1, 1, 1,
  2, 10, 37, 124,
  373, 1017, 2562, 6040,
  13461, 28584, 58216, 114325,
  217447, 402084, 725149, 1279038,
  2211677, 3756992, 6280843, 10349725,
  16832767, 27052006, 43002206, 67670078,
  105494595, 163026197, 249864510, 379983577,
  573593071, 859736577, 1279898027, 1892980180,
  2782141489, 4064139010, 5902036744, 8522416080,
  12238587240, 17481772759, 24842848124, 35128021889,
  49432870434, 69240478396, 96551160620, 134053464713,
  185349014648, 255247432582, 350152293754, 478565113621,
  651742099648, 884548280404, 1196566230790, 1613532674864,
  2169196687510, 2907719191835, 3886766417536, 5181491774991,
  6889653503547, 9138182341056, 12091597925202, 15962779158787,
  21026727942024, 27638134458930, 36253764263228, 47460953499961,
  62013832065949, 80879311883265, 105295399178302, 136845040974588,
  177549528062396, 229986487856307, 297438757959386, 384081992838479]

theorem dpCounts_size : dpCounts.size = 76 := by decide

theorem dpCounts_last : dpCounts.getD 75 0 = 384081992838479 := by decide

def binom (p : ℚ) (n k : Nat) : ℚ :=
  (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)

private theorem binom_nonneg {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) :
    0 ≤ binom p n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private theorem binom_sum (p : ℚ) (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), binom p n k = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binom
  ring

private theorem binom_tail (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) (hk : k ≤ n) :
    (∑ q ∈ (Finset.range (n + 1)).filter (k ≤ ·), binom p n q) ≤
      (n.choose k : ℚ) * p ^ k := by
  calc
    _ ≤ ∑ q ∈ (Finset.range (n + 1)).filter (k ≤ ·), binom p n q * (q.choose k : ℚ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hc : (1 : ℚ) ≤ q.choose k := by exact_mod_cast Nat.choose_pos (Finset.mem_filter.mp hq).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (binom_nonneg hp hp1 n q)
    _ = ∑ r ∈ Finset.range (n - k + 1), ((n.choose k : ℚ) * p ^ k) * binom p (n - k) r := by
      refine Finset.sum_bij (fun q _ => q - k) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
        omega
      · intro q hq q' hq' he
        simp only [Finset.mem_filter, Finset.mem_range] at hq hq'
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        refine ⟨r + k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        have hchoose : (n.choose q : ℚ) * q.choose k = (n.choose k : ℚ) * (n - k).choose (q - k) := by
          exact_mod_cast Nat.choose_mul hq.2
        have hexp : p ^ q = p ^ k * p ^ (q - k) := by rw [← pow_add, Nat.add_sub_of_le hq.2]
        unfold binom
        rw [show n - k - (q - k) = n - q by omega, hexp]
        calc
          _ = ((n.choose q : ℚ) * q.choose k) * p ^ k * p ^ (q - k) * (1 - p) ^ (n - q) := by ring
          _ = _ := by rw [hchoose]; ring
    _ = _ := by rw [← Finset.mul_sum, binom_sum, mul_one]

private theorem choose_rate_le (q : Nat) :
    (signatures.choose q : ℚ) * treeRate ^ q ≤ poissonTerm q := by
  have hf : (0 : ℚ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  apply (le_div_iff₀ hf).mpr
  calc
    _ = (signatures.descFactorial q : ℚ) * treeRate ^ q := by
      have h := congrArg (Nat.cast (R := ℚ)) (Nat.descFactorial_eq_factorial_mul_choose signatures q)
      push_cast at h
      rw [h]
      ring
    _ ≤ (signatures : ℚ) ^ q * treeRate ^ q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow signatures q)
        (pow_nonneg (by norm_num [treeRate, trees]) _)
    _ = _ := by rw [← mul_pow]; congr 1; norm_num [signatures, treeRate, trees]

private theorem one_add_mul_le_pow {x : ℚ} (hx : -1 ≤ x) (n : Nat) :
    1 + (n : ℚ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have h0 : 0 ≤ 1 + x := by linarith
    have hsq : 0 ≤ (n : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    calc
      1 + ((n : ℚ) + 1) * x
          = (1 + (n : ℚ) * x) * (1 + x) - (n : ℚ) * x ^ 2 := by ring
      _ ≤ (1 + (n : ℚ) * x) * (1 + x) := by linarith
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h0
      _ = (1 + x) ^ (n + 1) := by rw [pow_succ]

section

set_option exponentiation.threshold 10000
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem zero_hits : (1 - treeRate) ^ signatures ≤ 106983 / 10 ^ 9 := by
  have hp : (0 : ℝ) ≤ 1 - (treeRate : ℝ) := by norm_num [treeRate, trees]
  have hx := Real.add_one_le_exp (-(treeRate : ℝ))
  have hone : (1 - (treeRate : ℝ)) ^ trees ≤ (36788 : ℝ) / 100000 := by
    calc
      _ ≤ Real.exp (-(treeRate : ℝ)) ^ trees :=
        pow_le_pow_left₀ hp (by simpa only [neg_add_eq_sub] using hx) _
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num [treeRate, trees]
      _ ≤ _ := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have hq : (1 - treeRate) ^ trees ≤ 36788 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hone
  have hc : ((1 - treeRate) ^ signatures) ^ 7 ≤ ((106983 : ℚ) / 10 ^ 9) ^ 7 := by
    rw [← pow_mul, show signatures * 7 = trees * 64 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num [treeRate, trees]) hq 64).trans (by decide +kernel)
  exact le_of_not_gt fun h => (not_lt_of_ge hc) (pow_lt_pow_left₀ h (by norm_num) (by decide))

end

private theorem miss_power_bound : (1 - treeRate) ^ (signatures - 85) ≤ zeroHitBound := by
  have hp : 0 ≤ 1 - treeRate := by norm_num [treeRate, trees]
  have hm : (1000000 : ℚ) / 1000001 ≤ (1 - treeRate) ^ 85 := by
    calc
      _ ≤ 1 + 85 * (-treeRate) := by norm_num [treeRate, trees]
      _ ≤ _ := by
        simpa [sub_eq_add_neg, add_comm] using
          (one_add_mul_le_pow (show -1 ≤ -treeRate by norm_num [treeRate, trees]) 85)
  have he : (1 - treeRate) ^ (signatures - 85) * (1 - treeRate) ^ 85 =
      (1 - treeRate) ^ signatures := by
    rw [← pow_add, Nat.sub_add_cancel (by decide : 85 ≤ signatures)]
  have hh := (mul_le_mul_of_nonneg_left hm (pow_nonneg hp (signatures - 85))).trans
    (he ▸ zero_hits)
  unfold zeroHitBound
  linarith only [hh]

private theorem small_tree_weight (q : Nat) (hq : q ≤ 85) :
    binom treeRate signatures q ≤ poissonTerm q * zeroHitBound := by
  have hw : (1 - treeRate) ^ (signatures - q) ≤ (1 - treeRate) ^ (signatures - 85) :=
    pow_le_pow_of_le_one (by norm_num [treeRate, trees]) (by norm_num [treeRate, trees])
      (Nat.sub_le_sub_left hq _)
  unfold binom
  exact mul_le_mul (choose_rate_le q) (hw.trans miss_power_bound)
    (pow_nonneg (by norm_num [treeRate, trees]) _) (by unfold poissonTerm; positivity)

private theorem weighted_tree_bound (p : Nat → ℚ) (hp0 : ∀ q, 0 ≤ p q)
    (hp1 : ∀ q, p q ≤ 1) :
    (∑ q ∈ Finset.range (signatures + 1), binom treeRate signatures q * p q) ≤
      zeroHitBound * (∑ q ∈ Finset.range 86, poissonTerm q * p q) + poissonTerm 86 := by
  let s := Finset.range (signatures + 1)
  have he : s.filter (fun q => ¬ 86 ≤ q) = Finset.range 86 := by
    ext q
    simp only [s, Finset.mem_filter, Finset.mem_range, not_le]
    have : 86 ≤ signatures + 1 := by decide
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := (86 ≤ ·)), he, Finset.mul_sum, add_comm]
  apply add_le_add
  · refine Finset.sum_le_sum fun q hq => ?_
    have h := mul_le_mul_of_nonneg_right (small_tree_weight q (by
      have := Finset.mem_range.mp hq
      omega)) (hp0 q)
    linarith only [h, show poissonTerm q * zeroHitBound * p q =
      zeroHitBound * (poissonTerm q * p q) by ring]
  · calc
      _ ≤ ∑ q ∈ s.filter (86 ≤ ·), binom treeRate signatures q := by
        refine Finset.sum_le_sum fun q _ => ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp1 q)
          (binom_nonneg (by norm_num [treeRate, trees]) (by norm_num [treeRate, trees]) _ _)
      _ ≤ (signatures.choose 86 : ℚ) * treeRate ^ 86 :=
        binom_tail treeRate (by norm_num [treeRate, trees]) (by norm_num [treeRate, trees]) _ _
          (by decide)
      _ ≤ _ := choose_rate_le 86

private def sumRat : Nat → (Nat → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => sumRat n f + f n

private theorem sumRat_eq (n : Nat) (f : Nat → ℚ) :
    sumRat n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih => rw [sumRat, ih, Finset.sum_range_succ]

section

set_option exponentiation.threshold 10000
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem numeric_certificate :
    acceptRate * (zeroHitBound * ((∑ q ∈ Finset.range 76,
        poissonTerm q * ((dpCounts.getD q 0 : ℚ) / scaledDen)) +
          (∑ q ∈ Finset.range 10, poissonTerm (76 + q))) + poissonTerm 86) ≤ rLo := by
  rw [← sumRat_eq, ← sumRat_eq]
  decide +kernel

end

/-- Lifetime coverage, given the copied numerators bound the per-count mass through 75. -/
theorem coverage_bound (p : Nat → ℚ) (hp0 : ∀ q, 0 ≤ p q) (hp1 : ∀ q, p q ≤ 1)
    (hdp : ∀ q, q < 76 → p q ≤ (dpCounts.getD q 0 : ℚ) / scaledDen) :
    acceptRate * (∑ q ∈ Finset.range (signatures + 1), binom treeRate signatures q * p q) ≤
      rLo := by
  have hac : 0 ≤ acceptRate := by unfold acceptRate; positivity
  have hz : 0 ≤ zeroHitBound := by unfold zeroHitBound; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_tree_bound p hp0 hp1) hac)
  refine le_trans ?_ numeric_certificate
  apply mul_le_mul_of_nonneg_left _ hac
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hz
  rw [show (86 : Nat) = 76 + 10 by decide, Finset.sum_range_add]
  apply add_le_add
  · refine Finset.sum_le_sum fun q hq => ?_
    exact mul_le_mul_of_nonneg_left (hdp q (Finset.mem_range.mp hq))
      (by unfold poissonTerm; positivity)
  · refine Finset.sum_le_sum fun q _ => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp1 (76 + q))
      (show 0 ≤ poissonTerm (76 + q) by unfold poissonTerm; positivity)

end ShrincsGolfCandidate.R2a.Occupancy
