-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import ShrincsGolfCandidate.S2795.Cost

section
-- (merged from ShrincsGolfCandidate/Match/SurvAnalysis.lean)
/-! Real analysis of the survival bound (Slice H, step H3): the tangent line of `x ↦ x ^ Q` (Jensen for the concave per-tape
value `1 - (1 - h) ^ Q`), the power-to-exponential bound, the decreasing ratio `(1 - e^{-kQ}) / Q`, a rational lower bound of
`e^{-y}`, and their combination on one window `Q₁ ≤ Q`. -/
namespace MatchSurv

open Real

/-- Tangent line of the convex `x ↦ x ^ (n+1)` at `y` (`x, y ≥ 0`). -/
theorem pow_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ n : ℕ, y ^ (n + 1) + (n + 1) * y ^ n * (x - y) ≤ x ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ ((n : ℝ) + 1) * (x - y) ^ 2 * y ^ n := by positivity
    have key : x * (y ^ (n + 1) + (n + 1) * y ^ n * (x - y)) - (y ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * y ^ (n + 1) * (x - y)) =
        ((n : ℝ) + 1) * (x - y) ^ 2 * y ^ n := by ring
    have e : x ^ (n + 1 + 1) = x * x ^ (n + 1) := by ring
    rw [e]; push_cast
    linarith [h1, h2, key]

/-- Jensen form with nonnegative terms only: `(1-b)^Q + Q(1-b)^(Q-1) b ≤ (1-h)^Q + Q(1-b)^(Q-1) h` on `[0,1]`. -/
theorem pow_tangent_one {h b : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (Q : ℕ) :
    (1 - b) ^ Q + Q * (1 - b) ^ (Q - 1) * b ≤ (1 - h) ^ Q + Q * (1 - b) ^ (Q - 1) * h := by
  cases Q with
  | zero => simp
  | succ n =>
    have := pow_tangent (x := 1 - h) (y := 1 - b) (by linarith) (by linarith) n
    simp only [Nat.add_sub_cancel]; push_cast
    nlinarith [this]

/-- `e^{-a(1+2a)} ≤ 1 - a` on `[0, 1/2]`. -/
theorem exp_le_one_sub {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : exp (-(a * (1 + 2 * a))) ≤ 1 - a := by
  have hpos : 0 < 1 - a := by linarith
  have hl := one_sub_inv_le_log_of_pos hpos
  have hk : -(a * (1 + 2 * a)) ≤ 1 - (1 - a)⁻¹ := by
    rw [show 1 - (1 - a)⁻¹ = -(a / (1 - a)) by field_simp; ring]
    rw [neg_le_neg_iff, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg a0 a0) (show 0 ≤ 1 - 2 * a by linarith)]
  calc exp (-(a * (1 + 2 * a))) ≤ exp (log (1 - a)) := exp_le_exp.mpr (hk.trans hl)
    _ = 1 - a := exp_log hpos

/-- Power to exponential (`pow_surv`): `e^{-Q a (1+2a)} ≤ (1-a)^Q` on `[0, 1/2]`. -/
theorem pow_surv {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (Q : ℕ) : exp (-((Q * a) * (1 + 2 * a))) ≤ (1 - a) ^ Q := by
  rw [show -((Q * a) * (1 + 2 * a)) = Q * (-(a * (1 + 2 * a))) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_one_sub a0 a1) Q

/-- `(1 - e^{-kQ}) / Q` decreases: `Q₁ (1 - e^{-kQ}) ≤ Q (1 - e^{-kQ₁})` for `0 < Q₁ ≤ Q`. -/
theorem one_sub_exp_ratio {k Q₁ Q : ℝ} (hQ1 : 0 < Q₁) (hQ : Q₁ ≤ Q) :
    Q₁ * (1 - exp (-(k * Q))) ≤ Q * (1 - exp (-(k * Q₁))) := by
  have hQp : 0 < Q := hQ1.trans_le hQ
  set t := Q₁ / Q with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one hQp]; exact hQ
  have hc := convexOn_exp.2 (Set.mem_univ (-(k * Q))) (Set.mem_univ 0) t0 (show 0 ≤ 1 - t by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
  have e : t * -(k * Q) = -(k * Q₁) := by rw [ht]; field_simp
  rw [e] at hc
  have := mul_le_mul_of_nonneg_left hc hQp.le
  have e2 : Q * (t * exp (-(k * Q)) + (1 - t)) = Q₁ * exp (-(k * Q)) + Q - Q₁ := by
    have : Q * t = Q₁ := by rw [ht]; field_simp
    linear_combination (exp (-(k * Q)) - 1) * this
  linarith [this, e2]

/-- Rational lower bound of `e^{-y}` on `[0,1]` from the Taylor bound of `e^y`. -/
theorem exp_neg_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n : ℕ} (hn : 0 < n) :
    ((∑ m ∈ Finset.range n, y ^ m / m.factorial) + y ^ n * (n + 1) / (n.factorial * n))⁻¹ ≤ exp (-y) := by
  rw [exp_neg]
  exact inv_anti₀ (exp_pos y) (exp_bound' h0 h1 hn)

/-- **One window.** For `0 ≤ b ≤ 1/2`, `0 < Q₁ ≤ Q` and `Lw ≤ e^{-Q₁ b (1+2b)}`: `1 - (1-b)^Q ≤ Q (1 - Lw) / Q₁`. -/
theorem surv_window {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1 / 2) {Q₁ Q : ℕ} (hQ1 : 0 < Q₁) (hQ : Q₁ ≤ Q) {Lw : ℝ}
    (hL : Lw ≤ exp (-((Q₁ * b) * (1 + 2 * b)))) :
    1 - (1 - b) ^ Q ≤ Q * ((1 - Lw) / Q₁) := by
  have hq1 : (0 : ℝ) < Q₁ := by exact_mod_cast hQ1
  have hq : (Q₁ : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp := pow_surv b0 b1 Q
  have hr := one_sub_exp_ratio (k := b * (1 + 2 * b)) hq1 hq
  rw [show -((Q * b) * (1 + 2 * b)) = -(b * (1 + 2 * b) * Q) by ring] at hp
  rw [show -((Q₁ * b) * (1 + 2 * b)) = -(b * (1 + 2 * b) * Q₁) by ring] at hL
  rw [mul_div_assoc', le_div_iff₀ hq1]
  have hQ0 : (0 : ℝ) ≤ Q := hq1.le.trans hq
  nlinarith [mul_le_mul_of_nonneg_left hL hQ0, mul_le_mul_of_nonneg_left hp hq1.le]

end MatchSurv
end

section
-- (merged from ShrincsGolfCandidate/Match/SurvCost.lean)
/-!
# Survival form of the digest-game cost (Slice H, steps H1 and H2)

H1 `runO_surv`: per tape `C`, with `won = (some tag3 answer covered by C)`, for `s0 ≤ 1` and `min 1 (Ycov C) ≤ cc + (1 - s0)`:
`E[won + cc · #other] ≤ (1 - s0^rem) + cc · rem` from a state that has not won.
H2 `detGame_badH_le_gen`: `detGame_badH_le_avg` (S2795/Cost) with the per-tape term `Q · max cc (Ycov t)` replaced by any `Gt t`
bounding `Pr[A] + cc · E[#other]` on the tape; `detGame_badH_le_avg'` re-derives today's bound from it, and
`detGame_badH_le_surv` takes `Gt t = (1 - sT t ^ Q) + cc · Q` with `sT t = 1 - min 1 (max cc (Ycov t) - cc)`.
The private step lemmas of `S2795/Cost` (`hqStep_phiH_le`, `signStep_phiH_le` and their helpers) are restated here.
-/

namespace ShrincsGolfCandidate.MatchSurv.Cost

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

section Surv

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### Restated private step lemmas of `S2795/Cost` -/

/-! ### H1: the survival potential -/

/-! ### H2: general per-tape term -/

/-- Survival ratio of one tape: `1 - min 1 (max cc Y - cc)`. -/
noncomputable def sT (cc Y : ℝ≥0∞) : ℝ≥0∞ := 1 - min 1 (max cc Y - cc)

end Surv

end ShrincsGolfCandidate.MatchSurv.Cost
end

section
-- (merged from ShrincsGolfCandidate/Match/SurvJensen.lean)
/-! Jensen over tapes for the survival term (Slice H): if `E_t[max cc (Y t)] ≤ cc + b` with `b ≤ 1`, then
`E_t[1 - sT cc (Y t) ^ Q] ≤ 1 - (1 - b) ^ Q` (tangent line `MatchSurv.pow_tangent_one`, concavity of `h ↦ 1 - (1-h)^Q`). -/
namespace ShrincsGolfCandidate.MatchSurv.Cost

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal

/-- Tangent line in `ℝ≥0∞` on `[0,1]`: `(1-b)^Q + K b ≤ (1-h)^Q + K h`, `K = Q (1-b)^(Q-1)`. -/
theorem tangent_ennreal {h b : ℝ≥0∞} (h1 : h ≤ 1) (b1 : b ≤ 1) (Q : ℕ) :
    (1 - b) ^ Q + (Q : ℝ≥0∞) * (1 - b) ^ (Q - 1) * b ≤ (1 - h) ^ Q + (Q : ℝ≥0∞) * (1 - b) ^ (Q - 1) * h := by
  have hh : h ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top b1
  have hr1 : h.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have br1 : b.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top b1
  have key := MatchSurv.pow_tangent_one ENNReal.toReal_nonneg hr1 ENNReal.toReal_nonneg br1 Q
  have conv : ∀ x : ℝ≥0∞, x ≤ 1 → (1 - x) = ENNReal.ofReal (1 - x.toReal) := fun x hx => by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]
  have hQ : (Q : ℝ≥0∞) = ENNReal.ofReal Q := (ENNReal.ofReal_natCast Q).symm
  have hs : ∀ x : ℝ≥0∞, x ≤ 1 → 0 ≤ 1 - x.toReal := fun x hx => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hx; simp at this; linarith
  rw [conv h h1, conv b b1, hQ, ← ENNReal.ofReal_toReal hh, ← ENNReal.ofReal_toReal hb,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_pow (hs b b1), ← ENNReal.ofReal_pow (hs h h1), ← ENNReal.ofReal_pow (hs b b1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg Q), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- **Jensen over tapes.** -/
theorem ev_surv_le {α : Type} (mx : ProbComp α) (Y : α → ℝ≥0∞) {cc b : ℝ≥0∞} (hcc : cc ≠ ⊤) (b1 : b ≤ 1)
    (hB : expectedValue mx (fun t => max cc (Y t)) ≤ cc + b) (Q : ℕ) :
    expectedValue mx (fun t => 1 - sT cc (Y t) ^ Q) ≤ 1 - (1 - b) ^ Q := by
  set hf : α → ℝ≥0∞ := fun t => min 1 (max cc (Y t) - cc) with hfd
  have hf1 : ∀ t, hf t ≤ 1 := fun t => min_le_left _ _
  have hsT : ∀ t, sT cc (Y t) = 1 - hf t := fun t => rfl
  -- (1) the mean of `hf`
  have hE : expectedValue mx hf ≤ b := by
    have e : expectedValue mx (fun t => max cc (Y t) - cc) + cc = expectedValue mx (fun t => max cc (Y t)) := by
      rw [← ev_const mx cc, ← expectedValue_add]
      congr 1; funext t; rw [ev_const]; exact tsub_add_cancel_of_le (le_max_left _ _)
    have h2 : expectedValue mx (fun t => max cc (Y t) - cc) ≤ b := by
      have := e ▸ hB
      rw [add_comm cc b] at this
      exact (ENNReal.add_le_add_iff_right hcc).mp this
    exact (expectedValue_mono _ fun t => min_le_right _ _).trans h2
  -- (2), (3) tangent line and averaging
  set K : ℝ≥0∞ := (Q : ℝ≥0∞) * (1 - b) ^ (Q - 1) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q) (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  have hpt : ∀ t, (1 - b) ^ Q + K * b ≤ (1 - hf t) ^ Q + K * hf t := fun t => tangent_ennreal (hf1 t) b1 Q
  have hav : (1 - b) ^ Q + K * b ≤ expectedValue mx (fun t => (1 - hf t) ^ Q) + K * b := by
    calc (1 - b) ^ Q + K * b = expectedValue mx (fun _ => (1 - b) ^ Q + K * b) := (ev_const _ _).symm
      _ ≤ expectedValue mx (fun t => (1 - hf t) ^ Q + K * hf t) := expectedValue_mono _ hpt
      _ = expectedValue mx (fun t => (1 - hf t) ^ Q) + K * expectedValue mx hf := by
          rw [expectedValue_add, ev_const_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hE)
  have hg : (1 - b) ^ Q ≤ expectedValue mx (fun t => (1 - hf t) ^ Q) :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hKt (ne_top_of_le_ne_top ENNReal.one_ne_top b1))).mp hav
  -- (4) complement
  have hg1 : ∀ t, (1 - hf t) ^ Q ≤ 1 := fun t => pow_le_one₀ (by positivity) tsub_le_self
  have hgt : expectedValue mx (fun t => (1 - hf t) ^ Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((expectedValue_mono _ hg1).trans (le_of_eq (ev_const _ _)))
  have hsum : expectedValue mx (fun t => 1 - (1 - hf t) ^ Q) + expectedValue mx (fun t => (1 - hf t) ^ Q) = 1 := by
    rw [← expectedValue_add]
    calc _ = expectedValue mx (fun _ => (1 : ℝ≥0∞)) := by congr 1; funext t; exact tsub_add_cancel_of_le (hg1 t)
      _ = 1 := ev_const _ _
  have hc : expectedValue mx (fun t => 1 - (1 - hf t) ^ Q) = 1 - expectedValue mx (fun t => (1 - hf t) ^ Q) :=
    ENNReal.eq_sub_of_add_eq hgt hsum
  simp only [hsT]
  rw [hc]
  exact tsub_le_tsub_left hg 1

end ShrincsGolfCandidate.MatchSurv.Cost
end

section
-- (merged from ShrincsGolfCandidate/Match/SurvCost2.lean)
/-! # Survival bound with the exact-DP potential "H5" (Slice H, builder o58)

Per tape, with `m ≥ cc` an upper bound of the digest-step win probability (`min 1 Ycov ≤ m`), `a = 1 - m`, `e = m - cc`:
`E[won + cc · #other] ≤ cc · rem + e · S_rem(a)`, `S_n(a) = ∑_{i<n} a^i`, i.e. `(1 - cc/m)(1 - (1-m)^rem) + cc · rem`.
The parameters enter as `a + (cc + e) = 1` (no subtraction in the induction).
* `runO_surv2`: the per-tape induction (potential `cc k + e S_k`, value of a won state `1 + cc k ≤ cc k + e S_k + (cc S_k + a^k)`);
* `detGame_badH_le_surv2`: the game-level bound with the per-tape term `cc Q + (mT - cc) S_Q(1 - mT)`, `mT = min 1 (max cc Ycov)`;
* `ev_surv2_le`: tape average without joint concavity: `(m - cc) S = (1 - (1-m)^Q) - cc S`, the first part concave (Jensen, tangent),
  `S_Q(1-m)` convex decreasing in `m` (tangent of each power), so `E[mT] ≤ B` gives `E[(mT - cc) S_Q(1-mT)] ≤ (B - cc) S_Q(1 - B)`;
* `surv2_real`: `(B - cc) S_Q(1-B) = (1 - cc/B)(1 - (1-B)^Q)` over `ℝ`. -/
namespace ShrincsGolfCandidate.MatchSurv.Cost

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

section Surv2

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

end Surv2

/-! ### Tape average (no joint concavity) -/

end ShrincsGolfCandidate.MatchSurv.Cost
end
