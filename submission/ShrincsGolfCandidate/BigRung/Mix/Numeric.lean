/-
MIX stream: the numeric certificate of the mixture bound for the frozen few-time layer.

Frozen parameters (`big/PARAMS.md`): `2^39` instances, a tape of `2^40` rows, forest of 4 trees with 128 children,
child HG-WOTS (7,3,32,31,5,16,25) with `|C| = 118,119,665,664` codewords.

`cbar` is the cover law used by the certificate: the exact values `cover(x) = N(x) / |C|^(x+1)` for `x ≤ 5`
(the integers `N(x)` are those proved in `Cover/ChildC75.lean`; `Mix/Bound.lean` makes the link), `0` at `x = 0`,
and `1` for `x ≥ 6`.  The theorem of this file is

    expCov cbar (1/128) 4 (1/2^39) (2^40) ≤ 18102380468320586563 / 2^176        (= 2^-112.0271867725)

The bounding steps, each with its loss relative to the exact value of the left-hand side
(`calc/mix/mixbound.py` performs the same steps in exact arithmetic; total loss 1.3e-10):

1. loads `L ≤ 64`: `Bin(2^40, 2^-39; L) ≤ 2^L / L! · (1 - 2^-39)^(2^40 - 64)`              (2.8e-11 + 1.0e-10)
2. `(1 - 2^-39)^(2^40 - 64) ≤ ebar := 10722365815413088268624124698 / 2^96` (`survival_le`), from 41 terms of
   the binomial expansion of `(1 + 1/(2^39 - 1))^(2^40 - 64)`: no exponential function is used   (8e-29)
3. loads `L > 64`: coverage at most 1 and mass at most `2 · 2^65 / 65!`                       (3e-33)
4. `(∑_{x ≤ L} Bin(L, 1/128; x) cbar x)^4 = (treeNum L / (128^L |C|^6))^4` with `treeNum L` a natural number
   computed from six binomial terms (`treeCov_cbar_eq`)                                         (exact)
5. the 65 head terms rounded up at scale `2^-320` and summed as one natural number (`head_sum_le`)  (1e-62)
6. one dyadic constant (`head_cert`)                                                            (9e-21)

Kernel work: `surv_cert` and `head_cert`, two `decide +kernel` checks on natural numbers of a few thousand
bits (0.15 s and 0.19 s of type checking), and the same two sums once more as explicit integers
(`surv_sum_value`, `head_sum_value`: the integers printed by `calc/mix/mixbound.py`).  The file checks in 1.4 s
with 1.84 GB resident, 1.73 GB of which is the import of Mathlib modules.
-/
import Mathlib.Algebra.BigOperators.Field
import ShrincsGolfCandidate.BigRung.Mix.Mixture
import ShrincsGolfCandidate.BigRung.Mix.Round

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset

/-! ### The cover law of the certificate -/

/-- `|C|`: codewords of the child (7,3,32,31,5,16,25). -/
def cardC : ℕ := 118119665664

/-- Common denominator `|C|^6` of `cover(0), ..., cover(5)`. -/
def covDen : ℕ := cardC ^ 6

/-- Numerators over `covDen`: `N(x) |C|^(5-x)` for `1 ≤ x ≤ 5` with `N(x)` the number of pairs (list of `x`
codewords, derivable target); `0` at `x = 0`; the whole denominator from `x = 6` on. -/
def covNum : ℕ → ℕ
  | 0 => 0
  | 1 => 118119665664 * cardC ^ 4
  | 2 => 7631780505171256495599842304 * cardC ^ 3
  | 3 => 51103007754892991106137927555741282520576 * cardC ^ 2
  | 4 => 40889022177145613831102003748733583417709632283033600 * cardC
  | 5 => 15516634328469601762004430482158502009099843627284988452324391424
  | _ => covDen

/-- The cover law of the certificate: exact for `x ≤ 5`, the trivial bound `1` beyond. -/
def cbar (x : ℕ) : ℚ := (covNum x : ℚ) / covDen

theorem covDen_pos : 0 < covDen := by decide +kernel

/- The three lemmas below never ask the elaborator to compare `covNum (x + 6)` with `covDen` by unfolding:
unifying a 221-bit literal with an open term makes it count in unary. -/

theorem covNum_add_six (x : ℕ) : covNum (x + 6) = covDen := by
  simp only [covNum]

theorem covNum_of_ge (x : ℕ) (h : 6 ≤ x) : covNum x = covDen := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 6 := ⟨x - 6, by omega⟩
  exact covNum_add_six y

theorem covNum_le_small : ∀ x, x < 6 → covNum x ≤ covDen := by decide +kernel

theorem covNum_mono_small : ∀ x, x < 6 → covNum x ≤ covNum (x + 1) := by decide +kernel

theorem covNum_le (x : ℕ) : covNum x ≤ covDen := by
  rcases Nat.lt_or_ge x 6 with h | h
  · exact covNum_le_small x h
  · exact (covNum_of_ge x h).le

theorem covNum_mono (x : ℕ) : covNum x ≤ covNum (x + 1) := by
  rcases Nat.lt_or_ge x 6 with h | h
  · exact covNum_mono_small x h
  · rw [covNum_of_ge x h, covNum_of_ge (x + 1) (by omega)]

theorem cbar_nonneg (x : ℕ) : 0 ≤ cbar x := by
  unfold cbar
  positivity

theorem cbar_le_one (x : ℕ) : cbar x ≤ 1 := by
  unfold cbar
  have h : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  rw [div_le_one h]
  exact_mod_cast covNum_le x

theorem cbar_mono (x : ℕ) : cbar x ≤ cbar (x + 1) := by
  unfold cbar
  have h : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  have h2 : (covNum x : ℚ) ≤ covNum (x + 1) := by exact_mod_cast covNum_mono x
  gcongr

theorem cbar_of_ge {x : ℕ} (h : 6 ≤ x) : cbar x = 1 := by
  unfold cbar
  rw [covNum_of_ge x h]
  exact div_self (by exact_mod_cast covDen_pos.ne')

theorem cbar_zero : cbar 0 = 0 := by simp [cbar, covNum]

/-- The values of `cbar` on `1..5`, in the form of `Cover/ChildC75.lean` (`cover1_eq .. cover5_eq`). -/
theorem cbar_values :
    cbar 1 = 118119665664 / 118119665664 ^ 2 ∧
    cbar 2 = 7631780505171256495599842304 / 118119665664 ^ 3 ∧
    cbar 3 = 51103007754892991106137927555741282520576 / 118119665664 ^ 4 ∧
    cbar 4 = 40889022177145613831102003748733583417709632283033600 / 118119665664 ^ 5 ∧
    cbar 5 = 15516634328469601762004430482158502009099843627284988452324391424 / 118119665664 ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [cbar, covNum, covDen, cardC]

/-! ### Natural-number twins evaluated by the kernel -/

/-- `C(n, k)` in a form the kernel evaluates in `k` steps. -/
def chooseK (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseK_eq (n k : ℕ) : chooseK n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- `128^L |C|^6 ∑_{x<6} Bin(L, 1/128; x) (1 - cbar x)`: what a tree of an instance of load `L` misses. -/
def missNum (L : ℕ) : ℕ := sumTo (fun x => chooseK L x * 127 ^ (L - x) * (covDen - covNum x)) 6

/-- Numerator over `128^L |C|^6` of the per-tree coverage `∑_{x ≤ L} Bin(L, 1/128; x) cbar x`. -/
def treeNum (L : ℕ) : ℕ := 128 ^ L * covDen - missNum L

/-- Numerator of the head term `2^L / L! · instCov cbar (1/128) 4 L`. -/
def headNum (L : ℕ) : ℕ := 2 ^ L * treeNum L ^ 4

/-- Its denominator. -/
def headDen (L : ℕ) : ℕ := L.factorial * (128 ^ L * covDen) ^ 4

/-- Rounding scale of the kernel sums: `2^-320`. -/
def scale : ℕ := 2 ^ 320

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem headDen_pos (L : ℕ) : 0 < headDen L := by
  unfold headDen
  have := covDen_pos
  positivity

/-- What a tree of an instance of load `L` misses, as a fraction with a natural numerator. -/
theorem miss_sum_eq (L : ℕ) :
    ∑ x ∈ range 6, binomPMF (1 / 128) L x * (1 - cbar x)
      = (missNum L : ℚ) / ((128 : ℚ) ^ L * covDen) := by
  have hD : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  unfold missNum
  rw [sumTo_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h128 := binomPMF_one_div 128 (by norm_num) L x
  rw [show ((128 : ℕ) : ℚ) = 128 by norm_num, show (128 - 1 : ℕ) = 127 by norm_num] at h128
  have hc : (1 : ℚ) - cbar x = ((covDen - covNum x : ℕ) : ℚ) / covDen := by
    unfold cbar
    rw [Nat.cast_sub (covNum_le x)]
    field_simp
  rw [h128, hc, chooseK_eq]
  push_cast
  field_simp

theorem treeCov_cbar_eq_sub (L : ℕ) :
    binomExp (1 / 128) L cbar = 1 - (missNum L : ℚ) / ((128 : ℚ) ^ L * covDen) := by
  rw [binomExp_eq_one_sub (1 / 128) L 6 cbar fun x hx => cbar_of_ge hx, miss_sum_eq]

/-- The truncated subtraction in `treeNum` never truncates. -/
theorem missNum_le (L : ℕ) : missNum L ≤ 128 ^ L * covDen := by
  have hD : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  have hden : (0 : ℚ) < (128 : ℚ) ^ L * covDen := by positivity
  have h0 : 0 ≤ binomExp (1 / 128) L cbar :=
    binomExp_nonneg (by norm_num) (by norm_num) L fun x _ => cbar_nonneg x
  rw [treeCov_cbar_eq_sub, sub_nonneg, div_le_one hden] at h0
  exact_mod_cast h0

/-- Per-tree coverage of an instance of load `L` under `cbar`, as a fraction with a natural numerator. -/
theorem treeCov_cbar_eq (L : ℕ) :
    binomExp (1 / 128) L cbar = (treeNum L : ℚ) / ((128 : ℚ) ^ L * covDen) := by
  have hD : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  have hden : (0 : ℚ) < (128 : ℚ) ^ L * covDen := by positivity
  rw [treeCov_cbar_eq_sub, eq_div_iff hden.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
  unfold treeNum
  rw [Nat.cast_sub (missNum_le L)]
  push_cast
  ring

/-- Coverage of an instance of load `L` under `cbar`. -/
theorem instCov_cbar_eq (L : ℕ) :
    instCov cbar (1 / 128) 4 L = (treeNum L : ℚ) ^ 4 / ((128 : ℚ) ^ L * covDen) ^ 4 := by
  unfold instCov
  rw [treeCov_cbar_eq, div_pow]

/-- One head term as a fraction of naturals. -/
theorem head_term_eq (L : ℕ) :
    (2 : ℚ) ^ L / L.factorial * instCov cbar (1 / 128) 4 L = (headNum L : ℚ) / headDen L := by
  have hD : (0 : ℚ) < covDen := by exact_mod_cast covDen_pos
  rw [instCov_cbar_eq]
  unfold headNum headDen
  push_cast
  field_simp

/-- The head of the mixture, loads `0..64`, as one natural number over `scale`. -/
theorem head_sum_le :
    ∑ L ∈ range 65, (2 : ℚ) ^ L / L.factorial * instCov cbar (1 / 128) 4 L
      ≤ (sumUp scale headNum headDen 65 : ℚ) / scale :=
  (Finset.sum_le_sum fun L _ => (head_term_eq L).le).trans
    (sum_le_sumUp scale headNum headDen scale_pos headDen_pos 65)

/-! ### The probability that an instance receives none of `2^40 - 64` rows -/

/-- `2^40 - 64`. -/
def survN : ℕ := 2 ^ 40 - 64

/-- Numerator of the `k`-th term `C(survN, k) / (2^39 - 1)^k` of the expansion of `(1 + 1/(2^39 - 1))^survN`. -/
def survNum (k : ℕ) : ℕ := survN.descFactorial k

/-- Its denominator. -/
def survDen (k : ℕ) : ℕ := k.factorial * (2 ^ 39 - 1) ^ k

theorem survDen_pos (k : ℕ) : 0 < survDen k := by
  unfold survDen
  positivity

/-- Numerator of `ebar = ebarNum / 2^96 = 0.135335283252...` (`e^-2 = 0.135335283236...`). -/
def ebarNum : ℕ := 10722365815413088268624124698

/-- Kernel check: `1 / ebar` is at most the sum of the first 41 terms of the expansion, rounded down. -/
theorem surv_cert : scale * 2 ^ 96 ≤ ebarNum * sumDn scale survNum survDen 41 := by decide +kernel

/-- The rounded-down sum itself: the integer that `calc/mix/mixbound.py` prints as `sdn`
(`sdn / 2^320 = 7.38905609...`, a lower bound of `(1 + 1/(2^39 - 1))^(2^40 - 64)`). -/
theorem surv_sum_value : sumDn scale survNum survDen 41 =
    15782928033199536842759431679134817447701224147175425441025861733026152082248503223359409491209416 := by
  decide +kernel

/-- `(1 - 2^-39)^(2^40 - 64) ≤ ebar`. -/
theorem survival_le : (1 - 1 / 2 ^ 39 : ℚ) ^ (2 ^ 40 - 64) ≤ (ebarNum : ℚ) / 2 ^ 96 := by
  have hS : (0 : ℚ) < scale := by exact_mod_cast scale_pos
  have hmain := survival_mul_partial_sum_le_one (p := 1 / 2 ^ 39) (by positivity) (by norm_num)
    (n := survN) (K := 40) (by unfold survN; norm_num)
  have hterm : ∀ k, (survN.choose k : ℚ) * ((1 / 2 ^ 39 : ℚ) / (1 - 1 / 2 ^ 39)) ^ k
      = (survNum k : ℚ) / survDen k := by
    intro k
    have hr : ((1 : ℚ) / 2 ^ 39) / (1 - 1 / 2 ^ 39) = 1 / ((2 ^ 39 - 1 : ℕ) : ℚ) := by norm_num
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hm : ((2 ^ 39 - 1 : ℕ) : ℚ) ≠ 0 := by norm_num
    rw [hr]
    unfold survNum survDen
    rw [Nat.descFactorial_eq_factorial_mul_choose, one_div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    generalize ((2 ^ 39 - 1 : ℕ) : ℚ) = m at hm ⊢
    field_simp
  have hsum : (sumDn scale survNum survDen 41 : ℚ) / scale
      ≤ ∑ k ∈ range (40 + 1), (survN.choose k : ℚ) * ((1 / 2 ^ 39 : ℚ) / (1 - 1 / 2 ^ 39)) ^ k := by
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    exact sumDn_le_sum scale survNum survDen scale_pos survDen_pos 41
  have hcert : ((scale : ℚ)) * 2 ^ 96 ≤ (ebarNum : ℚ) * (sumDn scale survNum survDen 41 : ℚ) := by
    exact_mod_cast surv_cert
  have hsd : (0 : ℚ) < (sumDn scale survNum survDen 41 : ℚ) := by
    by_contra hneg
    have : (sumDn scale survNum survDen 41 : ℚ) = 0 :=
      le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hcert
    have : (0 : ℚ) < (scale : ℚ) * 2 ^ 96 := by positivity
    linarith
  have hx0 : (0 : ℚ) ≤ (1 - 1 / 2 ^ 39 : ℚ) ^ survN := by
    have : (0 : ℚ) ≤ 1 - 1 / 2 ^ 39 := by norm_num
    positivity
  -- x · (sdn / scale) ≤ 1 and scale · 2^96 ≤ ebarNum · sdn give x ≤ ebarNum / 2^96
  have h1 : (1 - 1 / 2 ^ 39 : ℚ) ^ survN * ((sumDn scale survNum survDen 41 : ℚ) / scale) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsum hx0).trans hmain
  have h2 : (1 - 1 / 2 ^ 39 : ℚ) ^ survN ≤ (scale : ℚ) / (sumDn scale survNum survDen 41 : ℚ) := by
    rw [le_div_iff₀ hsd]
    have := mul_le_mul_of_nonneg_right h1 hS.le
    rw [mul_assoc, div_mul_cancel₀ _ hS.ne', one_mul] at this
    exact this
  have h3 : (scale : ℚ) / (sumDn scale survNum survDen 41 : ℚ) ≤ (ebarNum : ℚ) / 2 ^ 96 := by
    rw [div_le_div_iff₀ hsd (by positivity)]
    exact hcert
  exact h2.trans h3

/-! ### The certificate -/

/-- Numerator of the certified bound `EbarNum / 2^176 = 2^-112.0271867725` on the expected coverage. -/
def EbarNum : ℕ := 18102380468320586563

/-- Kernel check: `ebar · (head rounded up) + 2 · 2^65 / 65! ≤ EbarNum / 2^176`, denominators cleared. -/
theorem head_cert :
    ebarNum * sumUp scale headNum headDen 65 * (65).factorial * 2 ^ 176
        + 2 * 2 ^ 65 * 2 ^ 96 * scale * 2 ^ 176
      ≤ EbarNum * 2 ^ 96 * scale * (65).factorial := by decide +kernel

/-- The rounded-up head sum itself: the integer that `calc/mix/mixbound.py` prints as `hup`
(`hup / 2^320 = 2^-109.1418...`: the head of the mixture before the factor `ebar`). -/
theorem head_sum_value : sumUp scale headNum headDen 65 =
    2982936634187346697457369234707982048861241744773512064576724424 := by
  decide +kernel

/-- Division of the kernel inequality by its denominators; stated with variables so that no step compares
closed numerals by unfolding. -/
private theorem cert_arith (A Hh F s E a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hF : 0 < F) (hs : 0 < s)
    (h : A * Hh * F * b + 2 * c * a * s * b ≤ E * a * s * F) :
    (A : ℚ) / a * (Hh / s) + 2 * (c / F) ≤ E / b := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hF' : (0 : ℚ) < F := by exact_mod_cast hF
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  have h' : (A : ℚ) * Hh * F * b + 2 * c * a * s * b ≤ E * a * s * F := by exact_mod_cast h
  have e : (E : ℚ) / b - ((A : ℚ) / a * (Hh / s) + 2 * (c / F))
      = (E * a * s * F - (A * Hh * F * b + 2 * c * a * s * b)) / (a * s * F * b) := by
    field_simp
  have hpos : (0 : ℚ) < a * s * F * b := by positivity
  have := div_nonneg (sub_nonneg.mpr h') hpos.le
  rw [← e] at this
  linarith

/-- **The numeric certificate.**  Expected coverage of an instance of the frozen forest under a tape of `2^40`
rows, with the cover law `cbar` (exact for `x ≤ 5`, `1` beyond): at most `EbarNum / 2^176`. -/
theorem expCov_cbar_le :
    expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) ≤ (EbarNum : ℚ) / 2 ^ 176 := by
  have hq0 : (0 : ℚ) ≤ 1 / 128 := by norm_num
  have hq1 : (1 : ℚ) / 128 ≤ 1 := by norm_num
  have h := binomExp_le_head_add_tail (p := 1 / 2 ^ 39) (σ := (ebarNum : ℚ) / 2 ^ 96) (by positivity)
    (by norm_num) (N := 2 ^ 40) (L0 := 64) (by norm_num) survival_le (by norm_num)
    (f := instCov cbar (1 / 128) 4) (fun L => instCov_nonneg hq0 hq1 cbar_nonneg 4 L)
    (fun L => instCov_le_one hq0 hq1 cbar_nonneg cbar_le_one 4 L)
  have hlam : ((2 ^ 40 : ℕ) : ℚ) * (1 / 2 ^ 39) = 2 := by norm_num
  rw [hlam] at h
  have hσ : (0 : ℚ) ≤ (ebarNum : ℚ) / 2 ^ 96 := by positivity
  have hfin := cert_arith ebarNum (sumUp scale headNum headDen 65) (65).factorial scale EbarNum
    (2 ^ 96) (2 ^ 176) (2 ^ 65) (by positivity) (by positivity) (by positivity) scale_pos head_cert
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hfin
  have hhead := mul_le_mul_of_nonneg_left head_sum_le hσ
  unfold expCov
  refine h.trans (le_trans ?_ hfin)
  exact add_le_add hhead (le_refl _)

end ShrincsGolfCandidate.BigRung.Mix
