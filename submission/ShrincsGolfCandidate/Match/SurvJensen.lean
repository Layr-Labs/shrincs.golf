-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

theorem hqStep_otherBad (P : Prm G D) (r : G) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (hqStep P r m s), p.2.core.otherBad = s.core.otherBad := by
  intro p hp
  unfold hqStep hqPre at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨pre, hpre, hp⟩ := hp
  rw [mem_support_bind_iff] at hpre; obtain ⟨c1, hc1, hpre⟩ := hpre
  have h1 : c1.otherBad = s.core.otherBad := (touch_support P m s.core c1 hc1).2.2.2.2.1
  rcases hqLookup_support P r m c1 pre hpre with ⟨a, c2, rfl, -, -, -, -, h2⟩ | ⟨x, rfl, -⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact h2.trans h1
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp; exact h1

theorem signLookup_otherBad (m : Msg) (c : Core G Msg D) :
    (signLookup m c).core.otherBad = c.otherBad := by
  unfold signLookup; cases c.mst m <;> rfl

theorem signStep_otherBad (P : Prm G D) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (signStep P m s), p.2.core.otherBad = s.core.otherBad := by
  intro p hp
  unfold signStep sgPre at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨pre, hpre, hp⟩ := hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
  obtain ⟨c1, hc1, rfl⟩ := hpre
  have h1 : c1.otherBad = s.core.otherBad := (touch_support P m s.core c1 hc1).2.2.2.2.1
  have h2 := signLookup_otherBad m c1
  cases hpre : signLookup m c1 with
  | fin a c2 =>
    rw [hpre] at hp h2; simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact h2.trans h1
  | fresh x c2 =>
    rw [hpre] at hp h2; simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨q, -, rfl⟩ := hp; exact h2.trans h1

theorem ind_ne_top' (p : Prop) : ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one p)

theorem hqStep_phiH_le' (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (s : St G Msg D) :
    expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core) ≤
      phiH covered C s.core + Ycov P covered C := by
  have h := hqStep_phi_le covered C P r m s
  have hsupp : ∀ p ∈ support (hqStep P r m s),
      phi covered C p.2.core =
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + phiH covered C p.2.core := by
    intro p hp; unfold phi phiH; rw [hqStep_otherBad P r m s p hp]
  rw [expectedValue_congr_of_support hsupp, expectedValue_add, ev_const] at h
  change ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + _ ≤
      (ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + phiH covered C s.core) + _ at h
  rw [add_assoc] at h
  exact (ENNReal.add_le_add_iff_left (ind_ne_top' _)).mp h

theorem signStep_phiH_le' (covered : List D → D → Prop) (C : List D) (P : Prm G D) (m : Msg)
    (s : St G Msg D) :
    expectedValue (signStep P m s) (fun p => phiH covered C p.2.core) ≤ phiH covered C s.core := by
  have h := signStep_phi_le covered C P m s
  have hsupp : ∀ p ∈ support (signStep P m s),
      phi covered C p.2.core =
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (s.core.otherBad = true) + phiH covered C p.2.core := by
    intro p hp; unfold phi phiH; rw [signStep_otherBad P m s p hp]
  rw [expectedValue_congr_of_support hsupp, expectedValue_add, ev_const] at h
  exact (ENNReal.add_le_add_iff_left (ind_ne_top' _)).mp h

/-! ### H1: the survival potential -/

/-- Some `tag3` answer is covered by the tape `C`. -/
def wonH (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) : Prop :=
  ∃ e ∈ c.tag3, covered C e.2.2

theorem ind_won_le (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) :
    ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C c) ≤ phiH covered C c := by
  by_cases h : wonH covered C c
  · rw [ind_of h]
    obtain ⟨e', he', hc⟩ := h
    exact one_le_sum_of_mem'
      (f := fun x : G × Msg × D => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered C x.2.2))
      he' (by simp only [ind_of hc, le_refl])
  · rw [ind_of_not h]; exact bot_le

theorem phiH_zero (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) (h : ¬ wonH covered C c) :
    phiH covered C c = 0 := by
  unfold phiH
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ind_of_not fun hc => h ⟨e, he, hc⟩

theorem ev_ind_le_one {α : Type} (mx : ProbComp α) (q : α → Prop) :
    expectedValue mx (fun x => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (q x)) ≤ 1 :=
  (expectedValue_mono _ fun x => ind_le_one (q x)).trans (le_of_eq (ev_const _ _))

theorem hq_won_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (s : St G Msg D) (hn : ¬ wonH covered C s.core) :
    expectedValue (hqStep P r m s) (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) ≤
      min 1 (Ycov P covered C) := by
  refine le_min (ev_ind_le_one _ _) ?_
  calc _ ≤ expectedValue (hqStep P r m s) (fun p => phiH covered C p.2.core) :=
        expectedValue_mono _ fun p => ind_won_le covered C p.2.core
    _ ≤ phiH covered C s.core + Ycov P covered C := hqStep_phiH_le' covered C P r m s
    _ = Ycov P covered C := by rw [phiH_zero covered C s.core hn, zero_add]

theorem sign_won_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (m : Msg)
    (s : St G Msg D) (hn : ¬ wonH covered C s.core) :
    expectedValue (signStep P m s) (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) = 0 := by
  apply le_antisymm _ bot_le
  calc _ ≤ expectedValue (signStep P m s) (fun p => phiH covered C p.2.core) :=
        expectedValue_mono _ fun p => ind_won_le covered C p.2.core
    _ ≤ phiH covered C s.core := signStep_phiH_le' covered C P m s
    _ = 0 := phiH_zero covered C s.core hn

theorem otherStep_tag3 (P : Prm G D) (s : St G Msg D) :
    ∀ s1 ∈ support (otherStep P s), s1.core.tag3 = s.core.tag3 := by
  intro s1 hs1
  unfold otherStep at hs1
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs1
  obtain ⟨b, -, rfl⟩ := hs1; rfl

/-- `(1 - a) + (1 - s0) a = 1 - s0 a` for `a, s0 ≤ 1`. -/
theorem surv_alg {a s0 : ℝ≥0∞} (ha : a ≤ 1) (hs : s0 ≤ 1) : (1 - a) + (1 - s0) * a = 1 - s0 * a := by
  have hsa : s0 * a ≤ a := mul_le_of_le_one_left' hs
  rw [ENNReal.sub_mul (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top ha), one_mul]
  exact tsub_add_tsub_cancel ha hsa

theorem runO_won_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc : ℝ≥0∞)
    (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D) :
    expectedValue (runO P adv rem srem s)
      (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
      1 + cc * (rem : ℝ≥0∞) := by
  refine (expectedValue_mono_of_support (h := fun _ => 1 + cc * (rem : ℝ≥0∞)) fun p hp => ?_).trans (le_of_eq (ev_const _ _))
  exact add_le_add (ind_le_one _) (mul_le_mul' le_rfl (by exact_mod_cast runO_snd_le P adv rem srem s p hp))

/-- **H1.** Survival potential of one tape. -/
theorem runO_surv (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc s0 : ℝ≥0∞) (hs0 : s0 ≤ 1)
    (hY : min 1 (Ycov P covered C) ≤ cc + (1 - s0)) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D), ¬ wonH covered C s.core →
      expectedValue (runO P adv rem srem s)
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        (1 - s0 ^ rem) + cc * (rem : ℝ≥0∞) := by
  have hpow : ∀ n : Nat, s0 ^ n ≤ 1 := fun n => pow_le_one₀ (by positivity) hs0
  -- value after one step, both cases of `won`
  have hcase : ∀ (k : Adv G Msg D) (rem srem : Nat) (t : St G Msg D),
      (¬ wonH covered C t.core → expectedValue (runO P k rem srem t)
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        (1 - s0 ^ rem) + cc * (rem : ℝ≥0∞)) →
      expectedValue (runO P k rem srem t)
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        ((1 - s0 ^ rem) + s0 ^ rem * ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C t.core)) +
          cc * (rem : ℝ≥0∞) := by
    intro k rem srem t ih
    by_cases hw : wonH covered C t.core
    · rw [ind_of hw, mul_one, tsub_add_cancel_of_le (hpow rem)]
      exact runO_won_le covered C P cc k rem srem t
    · rw [ind_of_not hw, mul_zero, add_zero]; exact ih hw
  have hmono : ∀ n : Nat, 1 - s0 ^ n ≤ 1 - s0 ^ (n + 1) := fun n =>
    tsub_le_tsub_left (by rw [pow_succ]; exact mul_le_of_le_one_right' hs0) 1
  have hcc : ∀ n : Nat, cc * (n : ℝ≥0∞) + cc = cc * ((n + 1 : Nat) : ℝ≥0∞) := fun n => by push_cast; ring
  intro adv
  induction adv with
  | done =>
    intro rem srem s hn
    simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
  | hq r m k ih =>
    intro rem srem s hn
    cases rem with
    | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
    | succ rem =>
      simp only [runO]; rw [expectedValue_bind]
      calc _ ≤ expectedValue (hqStep P r m s) (fun p =>
              ((1 - s0 ^ rem) + s0 ^ rem * ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) +
                cc * (rem : ℝ≥0∞)) :=
            expectedValue_mono _ fun p => hcase (k p.1) rem srem p.2 (ih p.1 rem srem p.2)
        _ = ((1 - s0 ^ rem) + s0 ^ rem * expectedValue (hqStep P r m s)
              (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core))) + cc * (rem : ℝ≥0∞) := by
            rw [expectedValue_add, expectedValue_add, ev_const, ev_const, ev_const_mul]
        _ ≤ ((1 - s0 ^ rem) + s0 ^ rem * (cc + (1 - s0))) + cc * (rem : ℝ≥0∞) :=
            add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl ((hq_won_le covered C P r m s hn).trans hY))) le_rfl
        _ ≤ ((1 - s0 ^ rem) + (1 - s0) * s0 ^ rem + cc) + cc * (rem : ℝ≥0∞) := by
            refine add_le_add ?_ le_rfl
            rw [mul_add, add_assoc]
            refine add_le_add le_rfl ?_
            rw [mul_comm (s0 ^ rem) (1 - s0), add_comm (s0 ^ rem * cc)]
            exact add_le_add le_rfl (mul_le_of_le_one_left' (hpow rem))
        _ = (1 - s0 ^ (rem + 1)) + cc * ((rem + 1 : Nat) : ℝ≥0∞) := by
            rw [surv_alg (hpow rem) hs0, ← pow_succ', add_assoc, add_comm cc, hcc]
  | sign m k ih =>
    intro rem srem s hn
    cases rem with
    | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
    | succ rem =>
      cases srem with
      | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
      | succ srem =>
        simp only [runO]; rw [expectedValue_bind]
        calc _ ≤ expectedValue (signStep P m s) (fun p =>
                ((1 - s0 ^ rem) + s0 ^ rem * ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) +
                  cc * (rem : ℝ≥0∞)) :=
              expectedValue_mono _ fun p => hcase (k p.1) rem srem p.2 (ih p.1 rem srem p.2)
          _ = ((1 - s0 ^ rem) + s0 ^ rem * expectedValue (signStep P m s)
                (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core))) + cc * (rem : ℝ≥0∞) := by
              rw [expectedValue_add, expectedValue_add, ev_const, ev_const, ev_const_mul]
          _ = (1 - s0 ^ rem) + cc * (rem : ℝ≥0∞) := by rw [sign_won_le covered C P m s hn, mul_zero, add_zero]
          _ ≤ (1 - s0 ^ (rem + 1)) + cc * ((rem + 1 : Nat) : ℝ≥0∞) := by
              rw [← hcc]; exact add_le_add (hmono rem) le_self_add
  | other k ih =>
    intro rem srem s hn
    cases rem with
    | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
    | succ rem =>
      simp only [runO]; rw [expectedValue_bind]
      have hstep : ∀ s1 ∈ support (otherStep P s),
          expectedValue (runO P k rem srem s1 >>= fun p => pure (p.1, p.2 + 1))
            (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
          (1 - s0 ^ (rem + 1)) + cc * ((rem + 1 : Nat) : ℝ≥0∞) := by
        intro s1 hs1
        have hn1 : ¬ wonH covered C s1.core := by
          unfold wonH; rw [otherStep_tag3 P s s1 hs1]; exact hn
        rw [expectedValue_bind]; simp only [expectedValue_pure]
        calc expectedValue (runO P k rem srem s1) (fun q =>
              ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C q.1.core) + cc * ((q.2 + 1 : Nat) : ℝ≥0∞))
            = expectedValue (runO P k rem srem s1) (fun q =>
                (ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C q.1.core) + cc * (q.2 : ℝ≥0∞)) + cc) := by
              congr 1; funext q; push_cast; ring
          _ = expectedValue (runO P k rem srem s1) (fun q =>
                ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C q.1.core) + cc * (q.2 : ℝ≥0∞)) + cc := by
              rw [expectedValue_add, ev_const]
          _ ≤ ((1 - s0 ^ rem) + cc * (rem : ℝ≥0∞)) + cc := add_le_add (ih rem srem s1 hn1) le_rfl
          _ ≤ (1 - s0 ^ (rem + 1)) + cc * ((rem + 1 : Nat) : ℝ≥0∞) := by
              rw [add_assoc, hcc]; exact add_le_add (hmono rem) le_rfl
      exact expectedValue_le_of_support hstep

/-! ### H2: general per-tape term -/

theorem detGame_badH_le_gen (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (Gt : List D → ℝ≥0∞)
    (hG : ∀ b e : List D, Pr[fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2 | run P adv Q L (initSt b e)] +
        cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) ≤ Gt (b ++ e)) :
    r97Cost P covered cc adv Q L ≤
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N)) Gt +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => cov P covered t ^ 2)) := by
  classical
  unfold r97Cost
  have hJ := detGame_eq_blind P adv Q L N
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := by
    intro q
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s; rw [expectedValue_pure]
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := by
    intro F
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext s; rw [expectedValue_pure]
  have hN : expectedValue (detGameO P adv Q L) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) := by
    rw [ev_congr_S (detGameO_eq_blind P adv Q L N), expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext p; rw [expectedValue_pure]
  rw [hPr (detBadH covered), hPr (fun c => N < c.early.length), hEv, hN]
  have hcomb : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)])) +
      cc * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
            cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) := by
    rw [← ev_const_mul, ← expectedValue_add]
    apply congrArg; funext b; rw [← ev_const_mul, ← expectedValue_add]
  rw [hcomb]
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    Gt (b ++ e) +
      Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range N, fK P adv Q L k b e *
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L),
      ∀ e ∈ support (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N),
      Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
        cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    let A : St G Msg D → Prop := fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2
    let Bv : St G Msg D → Prop := fun s => N < s.core.early.length
    let Cv : St G Msg D → Prop := fun s =>
      ∃ k, k < N ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), detBadH covered s.core →
        (A s ∨ Bv s) ∨ Cv s := by
      intro s hs hbad
      obtain ⟨srem', hI⟩ := run_inv P b e adv Q L (initSt b e) (inv_init b e L (by omega)) s hs
      by_cases hK : s.core.early.length ≤ e.length
      · rcases detBadH_imp covered hmono hI hK hbad with h1 | ⟨k, hk, hX⟩
        · exact Or.inl (Or.inl h1)
        · have hel : e.length = N := sampleList_length_of_mem P.dist N e he
          refine Or.inr ⟨k, by omega, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
      · have hel : e.length = N := sampleList_length_of_mem P.dist N e he
        exact Or.inl (Or.inr (by simp only [Bv]; omega))
    have hC : Pr[Cv | run P adv Q L (initSt b e)] ≤
        ∑ k ∈ Finset.range N, fK P adv Q L k b e *
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k) := by
      calc Pr[Cv | run P adv Q L (initSt b e)]
          ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
              run P adv Q L (initSt b e)] :=
            probEvent_exists_range_le' _
              (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
        _ ≤ ∑ k ∈ Finset.range N, fK P adv Q L k b e *
              ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k) := by
            apply Finset.sum_le_sum; intro k _
            by_cases hX : XkT covered L (b ++ e) k
            · rw [ind_of hX, mul_one]; exact probEvent_mono fun s _ h => h.1
            · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
              intro s _ h; exact hX h.2
    calc Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
          cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞))
        ≤ ((Pr[A | run P adv Q L (initSt b e)] + Pr[Bv | run P adv Q L (initSt b e)]) +
            Pr[Cv | run P adv Q L (initSt b e)]) +
          cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) := by
          refine add_le_add ?_ le_rfl
          exact (probEvent_mono hincl).trans
            ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl))
      _ = (Pr[A | run P adv Q L (initSt b e)] +
            cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞))) +
          Pr[Bv | run P adv Q L (initSt b e)] + Pr[Cv | run P adv Q L (initSt b e)] := by ring
      _ ≤ F b e := add_le_add (add_le_add (hG b e) le_rfl) hC
  have hstep : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => detBadH covered s.core | run P adv Q L (initSt b e)] +
            cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)))) ≤
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e => F b e)) := by
    apply expectedValue_mono_of_support; intro b hb
    exact expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  have hsplit : expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e => F b e)) =
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N)) Gt +
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range N, expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) *
          ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e => F b e) =
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
          (fun e => Gt (b ++ e)) +
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
          (fun e => Pr[fun s => N < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N)
          (fun e => ∑ k ∈ Finset.range N, fK P adv Q L k b e *
            ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k)) := by
      intro b; rw [← expectedValue_add, ← expectedValue_add]
    simp_rw [e1]; rw [expectedValue_add, expectedValue_add]
    congr 1; congr 1
    · rw [ev_cat P L N Gt]
    · simp_rw [expectedValue_finset_sum']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ev_cat2 P L N (fun b e => fK P adv Q L k b e *
        ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L (b ++ e) k))]
      apply expectedValue_congr_of_support; intro t _; rw [List.take_append_drop]
  rw [hsplit]
  have hC : ∑ k ∈ Finset.range N,
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
          (fun t => fK P adv Q L k (t.take L) (t.drop L) *
            ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k)) ≤
      θ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
        expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
          expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2))) +
      θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
        (fun t => cov P covered t ^ 2) := by
    calc ∑ k ∈ Finset.range N,
          expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => fK P adv Q L k (t.take L) (t.drop L) *
              ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (XkT covered L t k))
        ≤ ∑ k ∈ Finset.range N,
          expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => fK P adv Q L k (t.take L) (t.drop L) * cov P covered t) := by
          apply Finset.sum_le_sum; intro k hk
          exact ev_fK_XkT_le P covered hmono adv Q L N k (Finset.mem_range.mp hk)
      _ = expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
            expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
              (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e))) := by
          rw [ev_cat2 P L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)),
            ← expectedValue_finset_sum']
          apply expectedValue_congr_of_support; intro t _
          rw [Finset.sum_mul, List.take_append_drop]
      _ ≤ expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist L) (fun b =>
            expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
              θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                θ⁻¹ * cov P covered (b ++ e) ^ 2)) := by
          apply expectedValue_mono; intro b; apply expectedValue_mono; intro e
          calc (∑ k ∈ Finset.range N, fK P adv Q L k b e) * cov P covered (b ++ e)
              ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞)) *
                  cov P covered (b ++ e) := mul_le_mul' (sum_fK_le P adv Q L N b e) le_rfl
            _ = expectedValue (run P adv Q L (initSt b e))
                  (fun s => (s.core.early.length : ℝ≥0∞) * cov P covered (b ++ e)) :=
                (expectedValue_mul_const _ _ _).symm
            _ ≤ expectedValue (run P adv Q L (initSt b e))
                  (fun s => θ * (s.core.early.length : ℝ≥0∞) ^ 2 + θ⁻¹ * cov P covered (b ++ e) ^ 2) :=
                expectedValue_mono _ fun x => mul_le_amgm _ _ θ hθ0 hθt
            _ = _ := by rw [expectedValue_add, ev_const_mul, ev_const]
      _ = _ := by
          rw [show (fun b => expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                  θ⁻¹ * cov P covered (b ++ e) ^ 2)) =
              (fun b => θ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2)) +
                θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist N) (fun e =>
                  cov P covered (b ++ e) ^ 2)) by
              funext b; rw [expectedValue_add, ev_const_mul, ev_const_mul]]
          rw [expectedValue_add, ev_const_mul, ev_const_mul, ev_cat P L N (fun t => cov P covered t ^ 2)]
  exact add_le_add le_rfl hC

/-- Today's bound (`detGame_badH_le_avg`) re-derived from the general form (sanity check of H2). -/
theorem detGame_badH_le_avg' (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      (Q : ℝ≥0∞) * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
          (fun t => max cc (Ycov P covered t)) +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => cov P covered t ^ 2)) := by
  rw [← ev_const_mul]
  refine detGame_badH_le_gen P covered hmono adv Q L N cc θ hθ0 hθt _ fun b e => ?_
  have hA : Pr[fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2 | run P adv Q L (initSt b e)] ≤
      expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) := by
    calc _ ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => phiH covered (b ++ e) s.core) := by
          apply probEvent_le_ev_ind'; intro s _ hA'
          obtain ⟨e', he', hc⟩ := hA'
          exact one_le_sum_of_mem'
            (f := fun x : G × Msg × D => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (covered (b ++ e) x.2.2))
            he' (by simp only [ind_of hc, le_refl])
      _ = expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) := by
          rw [← runO_fst P adv Q L (initSt b e), expectedValue_bind]; simp only [expectedValue_pure]
  have hpot : expectedValue (runO P adv Q L (initSt b e)) (fun p => phiH covered (b ++ e) p.1.core) +
      cc * expectedValue (runO P adv Q L (initSt b e)) (fun p => (p.2 : ℝ≥0∞)) ≤
      (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) := by
    rw [← ev_const_mul, ← expectedValue_add]
    refine (runO_phiH_le covered (b ++ e) P cc adv Q L (initSt b e)).trans (le_of_eq ?_)
    simp [phiH, initSt, emptyCore]
  exact (add_le_add hA le_rfl).trans hpot

/-- Survival ratio of one tape: `1 - min 1 (max cc Y - cc)`. -/
noncomputable def sT (cc Y : ℝ≥0∞) : ℝ≥0∞ := 1 - min 1 (max cc Y - cc)

theorem sT_le_one (cc Y : ℝ≥0∞) : sT cc Y ≤ 1 := tsub_le_self

theorem sT_hyp (cc Y : ℝ≥0∞) : min 1 Y ≤ cc + (1 - sT cc Y) := by
  unfold sT
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (min_le_left _ _)]
  by_cases hm : max cc Y - cc ≤ 1
  · rw [min_eq_right hm, add_tsub_cancel_of_le (le_max_left _ _)]
    exact (min_le_right _ _).trans (le_max_right _ _)
  · rw [min_eq_left (not_le.mp hm).le]
    exact (min_le_left _ _).trans le_add_self

/-- **H2.** `detGame_badH_le_avg` with the per-tape survival term `(1 - sT^Q) + cc · Q` in place of `Q · max cc Ycov`. -/
theorem detGame_badH_le_surv (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
          (fun t => (1 - sT cc (Ycov P covered t) ^ Q) + cc * (Q : ℝ≥0∞)) +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => cov P covered t ^ 2)) := by
  refine detGame_badH_le_gen P covered hmono adv Q L N cc θ hθ0 hθt _ fun b e => ?_
  have hA : Pr[fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2 | run P adv Q L (initSt b e)] ≤
      expectedValue (runO P adv Q L (initSt b e))
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered (b ++ e) p.1.core)) := by
    calc _ ≤ expectedValue (run P adv Q L (initSt b e))
            (fun s => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered (b ++ e) s.core)) := by
          apply probEvent_le_ev_ind'; intro s _ hA'
          rw [ind_of (show wonH covered (b ++ e) s.core from hA')]
      _ = _ := by
          rw [← runO_fst P adv Q L (initSt b e), expectedValue_bind]; simp only [expectedValue_pure]
  have h0 : ¬ wonH covered (b ++ e) (initSt b e : St G Msg D).core := by
    simp [wonH, initSt, emptyCore]
  refine (add_le_add hA le_rfl).trans ?_
  rw [← ev_const_mul, ← expectedValue_add]
  exact runO_surv covered (b ++ e) P cc _ (sT_le_one _ _) (sT_hyp _ _) adv Q L (initSt b e) h0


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

/-- Geometric sum `∑_{i<n} a^i`. -/
noncomputable def geomS (a : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range n, a ^ i

theorem geomS_succ (a : ℝ≥0∞) (n : ℕ) : geomS a (n + 1) = geomS a n + a ^ n := by
  unfold geomS; rw [Finset.sum_range_succ]

theorem geomS_id {a m : ℝ≥0∞} (h : a + m = 1) : ∀ n : ℕ, m * geomS a n + a ^ n = 1 := by
  intro n
  induction n with
  | zero => simp [geomS]
  | succ n ih =>
    rw [geomS_succ, mul_add, pow_succ]
    calc m * geomS a n + m * a ^ n + a ^ n * a = m * geomS a n + a ^ n * (a + m) := by ring
      _ = 1 := by rw [h, mul_one, ih]

theorem geomS_le_mono (a : ℝ≥0∞) (n : ℕ) : geomS a n ≤ geomS a (n + 1) := by
  rw [geomS_succ]; exact le_self_add

section Surv2

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-- **H5 per tape.** `a + (cc + e) = 1` and `min 1 Ycov ≤ cc + e`. -/
theorem runO_surv2 (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc e a : ℝ≥0∞)
    (hsum : a + (cc + e) = 1) (hY : min 1 (Ycov P covered C) ≤ cc + e) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D), ¬ wonH covered C s.core →
      expectedValue (runO P adv rem srem s)
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        cc * (rem : ℝ≥0∞) + e * geomS a rem := by
  have hid : ∀ n, (cc + e) * geomS a n + a ^ n = 1 := geomS_id hsum
  -- value of a state, both cases of `won`
  have hcase : ∀ (k : Adv G Msg D) (rem srem : Nat) (t : St G Msg D),
      (¬ wonH covered C t.core → expectedValue (runO P k rem srem t)
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        cc * (rem : ℝ≥0∞) + e * geomS a rem) →
      expectedValue (runO P k rem srem t)
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        (cc * (rem : ℝ≥0∞) + e * geomS a rem) +
          (cc * geomS a rem + a ^ rem) * ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C t.core) := by
    intro k rem srem t ih
    by_cases hw : wonH covered C t.core
    · rw [ind_of hw, mul_one]
      refine (runO_won_le covered C P cc k rem srem t).trans (le_of_eq ?_)
      calc 1 + cc * (rem : ℝ≥0∞) = cc * (rem : ℝ≥0∞) + ((cc + e) * geomS a rem + a ^ rem) := by rw [hid rem, add_comm]
        _ = _ := by ring
    · rw [ind_of_not hw, mul_zero, add_zero]; exact ih hw
  have hmono : ∀ n : Nat, cc * (n : ℝ≥0∞) + e * geomS a n + cc ≤ cc * ((n + 1 : Nat) : ℝ≥0∞) + e * geomS a (n + 1) := by
    intro n
    have : cc * (n : ℝ≥0∞) + e * geomS a n + cc = cc * ((n + 1 : Nat) : ℝ≥0∞) + e * geomS a n := by push_cast; ring
    rw [this]; exact add_le_add le_rfl (mul_le_mul' le_rfl (geomS_le_mono a n))
  -- the digest step: `(cc S + a^r) p ≤ (cc S + a^r)(cc + e) = cc + e a^r`
  have hdig : ∀ (n : Nat) (p : ℝ≥0∞), p ≤ cc + e →
      (cc * (n : ℝ≥0∞) + e * geomS a n) + (cc * geomS a n + a ^ n) * p ≤
        cc * ((n + 1 : Nat) : ℝ≥0∞) + e * geomS a (n + 1) := by
    intro n p hp
    have e1 : (cc * geomS a n + a ^ n) * (cc + e) = cc + e * a ^ n := by
      calc (cc * geomS a n + a ^ n) * (cc + e) = cc * ((cc + e) * geomS a n + a ^ n) + e * a ^ n := by ring
        _ = cc + e * a ^ n := by rw [hid n, mul_one]
    calc (cc * (n : ℝ≥0∞) + e * geomS a n) + (cc * geomS a n + a ^ n) * p
        ≤ (cc * (n : ℝ≥0∞) + e * geomS a n) + (cc * geomS a n + a ^ n) * (cc + e) := add_le_add le_rfl (mul_le_mul' le_rfl hp)
      _ = cc * ((n + 1 : Nat) : ℝ≥0∞) + e * geomS a (n + 1) := by rw [e1, geomS_succ]; push_cast; ring
  have hzero : ∀ (s : St G Msg D), ¬ wonH covered C s.core →
      expectedValue (pure (s, 0) : ProbComp (St G Msg D × Nat))
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
        cc * ((0 : Nat) : ℝ≥0∞) + e * geomS a 0 := by
    intro s hn
    simp only [expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
  intro adv
  induction adv with
  | done =>
    intro rem srem s hn
    simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
  | hq r m k ih =>
    intro rem srem s hn
    cases rem with
    | zero => simp only [runO]; exact hzero s hn
    | succ rem =>
      simp only [runO]; rw [expectedValue_bind]
      calc _ ≤ expectedValue (hqStep P r m s) (fun p =>
              (cc * (rem : ℝ≥0∞) + e * geomS a rem) +
                (cc * geomS a rem + a ^ rem) * ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) :=
            expectedValue_mono _ fun p => hcase (k p.1) rem srem p.2 (ih p.1 rem srem p.2)
        _ = (cc * (rem : ℝ≥0∞) + e * geomS a rem) + (cc * geomS a rem + a ^ rem) * expectedValue (hqStep P r m s)
              (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) := by
            rw [expectedValue_add, ev_const, ev_const_mul]
        _ ≤ _ := hdig rem _ ((hq_won_le covered C P r m s hn).trans hY)
  | sign m k ih =>
    intro rem srem s hn
    cases rem with
    | zero => simp only [runO]; exact hzero s hn
    | succ rem =>
      cases srem with
      | zero => simp only [runO, expectedValue_pure, Nat.cast_zero, mul_zero, add_zero, ind_of_not hn]; exact bot_le
      | succ srem =>
        simp only [runO]; rw [expectedValue_bind]
        calc _ ≤ expectedValue (signStep P m s) (fun p =>
                (cc * (rem : ℝ≥0∞) + e * geomS a rem) +
                  (cc * geomS a rem + a ^ rem) * ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) :=
              expectedValue_mono _ fun p => hcase (k p.1) rem srem p.2 (ih p.1 rem srem p.2)
          _ = (cc * (rem : ℝ≥0∞) + e * geomS a rem) + (cc * geomS a rem + a ^ rem) * expectedValue (signStep P m s)
                (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.2.core)) := by
              rw [expectedValue_add, ev_const, ev_const_mul]
          _ = cc * (rem : ℝ≥0∞) + e * geomS a rem := by rw [sign_won_le covered C P m s hn, mul_zero, add_zero]
          _ ≤ _ := le_self_add.trans (hmono rem)
  | other k ih =>
    intro rem srem s hn
    cases rem with
    | zero => simp only [runO]; exact hzero s hn
    | succ rem =>
      simp only [runO]; rw [expectedValue_bind]
      have hstep : ∀ s1 ∈ support (otherStep P s),
          expectedValue (runO P k rem srem s1 >>= fun p => pure (p.1, p.2 + 1))
            (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C p.1.core) + cc * (p.2 : ℝ≥0∞)) ≤
          cc * ((rem + 1 : Nat) : ℝ≥0∞) + e * geomS a (rem + 1) := by
        intro s1 hs1
        have hn1 : ¬ wonH covered C s1.core := by
          unfold wonH; rw [otherStep_tag3 P s s1 hs1]; exact hn
        rw [expectedValue_bind]; simp only [expectedValue_pure]
        calc expectedValue (runO P k rem srem s1) (fun q =>
              ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C q.1.core) + cc * ((q.2 + 1 : Nat) : ℝ≥0∞))
            = expectedValue (runO P k rem srem s1) (fun q =>
                (ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C q.1.core) + cc * (q.2 : ℝ≥0∞)) + cc) := by
              congr 1; funext q; push_cast; ring
          _ = expectedValue (runO P k rem srem s1) (fun q =>
                ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered C q.1.core) + cc * (q.2 : ℝ≥0∞)) + cc := by
              rw [expectedValue_add, ev_const]
          _ ≤ (cc * (rem : ℝ≥0∞) + e * geomS a rem) + cc := add_le_add (ih rem srem s1 hn1) le_rfl
          _ ≤ _ := hmono rem
      exact expectedValue_le_of_support hstep

/-- Win-probability bound of a tape: `mT cc Y = min 1 (max cc Y)`. -/
noncomputable def mT (cc Y : ℝ≥0∞) : ℝ≥0∞ := min 1 (max cc Y)

theorem mT_le_one (cc Y : ℝ≥0∞) : mT cc Y ≤ 1 := min_le_left _ _

theorem cc_le_mT {cc : ℝ≥0∞} (hc : cc ≤ 1) (Y : ℝ≥0∞) : cc ≤ mT cc Y := le_min hc (le_max_left _ _)

/-- **H5 game level.** `detGame_badH_le_avg` with the per-tape term `cc Q + (mT - cc) S_Q(1 - mT)`. -/
theorem detGame_badH_le_surv2 (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞) (hc1 : cc ≤ 1) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    r97Cost P covered cc adv Q L ≤
      expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
          (fun t => cc * (Q : ℝ≥0∞) + (mT cc (Ycov P covered t) - cc) * geomS (1 - mT cc (Ycov P covered t)) Q) +
        Pr[fun c => N < c.early.length | detGame P adv Q L] +
        (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
          θ⁻¹ * expectedValue (ShrincsGolfCandidate.Bgs4.Ext2899.R97.sampleList P.dist (L + N))
            (fun t => cov P covered t ^ 2)) := by
  refine detGame_badH_le_gen P covered hmono adv Q L N cc θ hθ0 hθt _ fun b e => ?_
  have hA : Pr[fun s => ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2 | run P adv Q L (initSt b e)] ≤
      expectedValue (runO P adv Q L (initSt b e))
        (fun p => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered (b ++ e) p.1.core)) := by
    calc _ ≤ expectedValue (run P adv Q L (initSt b e))
            (fun s => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (wonH covered (b ++ e) s.core)) := by
          apply probEvent_le_ev_ind'; intro s _ hA'
          rw [ind_of (show wonH covered (b ++ e) s.core from hA')]
      _ = _ := by
          rw [← runO_fst P adv Q L (initSt b e), expectedValue_bind]; simp only [expectedValue_pure]
  have h0 : ¬ wonH covered (b ++ e) (initSt b e : St G Msg D).core := by
    simp [wonH, initSt, emptyCore]
  refine (add_le_add hA le_rfl).trans ?_
  rw [← ev_const_mul, ← expectedValue_add]
  set m := mT cc (Ycov P covered (b ++ e))
  have hcm : cc ≤ m := cc_le_mT hc1 _
  have hsum : (1 - m) + (cc + (m - cc)) = 1 := by
    rw [add_tsub_cancel_of_le hcm]; exact tsub_add_cancel_of_le (mT_le_one _ _)
  have hY : min 1 (Ycov P covered (b ++ e)) ≤ cc + (m - cc) := by
    rw [add_tsub_cancel_of_le hcm]; exact min_le_min le_rfl (le_max_right _ _)
  exact runO_surv2 covered (b ++ e) P cc (m - cc) (1 - m) hsum hY adv Q L (initSt b e) h0

end Surv2

/-! ### Tape average (no joint concavity) -/

/-- Jensen for one power: `E[x] ≤ b`, `x ≤ 1`, `b ≤ 1` give `(1-b)^n ≤ E[(1-x)^n]` (tangent line, `tangent_ennreal`). -/
theorem ev_pow_ge {α : Type} (mx : ProbComp α) (x : α → ℝ≥0∞) {b : ℝ≥0∞} (hx : ∀ t, x t ≤ 1) (b1 : b ≤ 1)
    (hE : expectedValue mx x ≤ b) (n : ℕ) : (1 - b) ^ n ≤ expectedValue mx (fun t => (1 - x t) ^ n) := by
  set K : ℝ≥0∞ := (n : ℝ≥0∞) * (1 - b) ^ (n - 1) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  have hpt : ∀ t, (1 - b) ^ n + K * b ≤ (1 - x t) ^ n + K * x t := fun t => tangent_ennreal (hx t) b1 n
  have hav : (1 - b) ^ n + K * b ≤ expectedValue mx (fun t => (1 - x t) ^ n) + K * b := by
    calc (1 - b) ^ n + K * b = expectedValue mx (fun _ => (1 - b) ^ n + K * b) := (ev_const _ _).symm
      _ ≤ expectedValue mx (fun t => (1 - x t) ^ n + K * x t) := expectedValue_mono _ hpt
      _ = expectedValue mx (fun t => (1 - x t) ^ n) + K * expectedValue mx x := by
          rw [expectedValue_add, ev_const_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hE)
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hKt (ne_top_of_le_ne_top ENNReal.one_ne_top b1))).mp hav

theorem geomS_le_n {a : ℝ≥0∞} (ha : a ≤ 1) (n : ℕ) : geomS a n ≤ n := by
  unfold geomS
  calc ∑ i ∈ Finset.range n, a ^ i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ => pow_le_one₀ (by positivity) ha
    _ = n := by simp

/-- **Tape average of H5.** `E[mT] ≤ B`, `cc ≤ B ≤ 1`, `cc ≤ 1`: `E[(mT - cc) S_Q(1-mT)] ≤ (B - cc) S_Q(1-B)`. -/
theorem ev_surv2_le {α : Type} (mx : ProbComp α) (m : α → ℝ≥0∞) {cc B : ℝ≥0∞} (hm1 : ∀ t, m t ≤ 1) (hcm : ∀ t, cc ≤ m t)
    (hcB : cc ≤ B) (hB1 : B ≤ 1) (hE : expectedValue mx m ≤ B) (Q : ℕ) :
    expectedValue mx (fun t => (m t - cc) * geomS (1 - m t) Q) ≤ (B - cc) * geomS (1 - B) Q := by
  have hcc : cc ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hcB.trans hB1)
  -- the convex part: `S_Q(1-B) ≤ E[S_Q(1-m)]`
  have hS : geomS (1 - B) Q ≤ expectedValue mx (fun t => geomS (1 - m t) Q) := by
    unfold geomS
    have hs := expectedValue_finset_sum' mx (Finset.range Q) (fun i t => (1 - m t) ^ i)
    rw [hs]
    exact Finset.sum_le_sum fun i _ => ev_pow_ge mx m hm1 hB1 hE i
  -- the concave part: `E[1 - (1-m)^Q] ≤ 1 - (1-B)^Q`
  have hg1 : ∀ t, (1 - m t) ^ Q ≤ 1 := fun t => pow_le_one₀ (by positivity) tsub_le_self
  have hgt : expectedValue mx (fun t => (1 - m t) ^ Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((expectedValue_mono _ hg1).trans (le_of_eq (ev_const _ _)))
  have hsum : expectedValue mx (fun t => 1 - (1 - m t) ^ Q) + expectedValue mx (fun t => (1 - m t) ^ Q) = 1 := by
    rw [← expectedValue_add]
    calc _ = expectedValue mx (fun _ => (1 : ℝ≥0∞)) := by congr 1; funext t; exact tsub_add_cancel_of_le (hg1 t)
      _ = 1 := ev_const _ _
  have hc : expectedValue mx (fun t => 1 - (1 - m t) ^ Q) = 1 - expectedValue mx (fun t => (1 - m t) ^ Q) :=
    ENNReal.eq_sub_of_add_eq hgt hsum
  have hG : expectedValue mx (fun t => 1 - (1 - m t) ^ Q) ≤ 1 - (1 - B) ^ Q := by
    rw [hc]; exact tsub_le_tsub_left (ev_pow_ge mx m hm1 hB1 hE Q) 1
  -- per tape: `(m - cc) S + cc S = m S = 1 - (1-m)^Q`
  have hsplit : ∀ y : ℝ≥0∞, cc ≤ y → y ≤ 1 → (y - cc) * geomS (1 - y) Q + cc * geomS (1 - y) Q = 1 - (1 - y) ^ Q := by
    intro y hcy hy1
    have h1 : (1 - y) + y = 1 := tsub_add_cancel_of_le hy1
    have h2 := geomS_id h1 Q
    rw [← add_mul, tsub_add_cancel_of_le hcy]
    have hpt : (1 - y) ^ Q ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    exact ENNReal.eq_sub_of_add_eq hpt h2
  have hL : expectedValue mx (fun t => (m t - cc) * geomS (1 - m t) Q) + cc * expectedValue mx (fun t => geomS (1 - m t) Q) ≤
      (B - cc) * geomS (1 - B) Q + cc * geomS (1 - B) Q := by
    rw [← ev_const_mul, ← expectedValue_add, hsplit B hcB hB1]
    calc _ = expectedValue mx (fun t => 1 - (1 - m t) ^ Q) := by
          congr 1; funext t; exact hsplit (m t) (hcm t) (hm1 t)
      _ ≤ _ := hG
  have hfin : cc * geomS (1 - B) Q ≠ ⊤ :=
    ENNReal.mul_ne_top hcc (ne_top_of_le_ne_top (ENNReal.natCast_ne_top Q) (geomS_le_n tsub_le_self Q))
  have hL' := (add_le_add le_rfl (mul_le_mul' le_rfl hS)).trans hL
  exact (ENNReal.add_le_add_iff_right hfin).mp hL'

/-- Real form of the window term: `(B - cc) S_Q(1-B) = (1 - cc/B)(1 - (1-B)^Q)` for `0 < B ≤ 1`, so
`(B - cc) S_Q(1-B) ≤ ((B - cc)/B) Q (1 - Lw)/Q₁` on a window `Q₁ ≤ Q` (`surv_window`). -/
theorem surv2_window {cc B : ℝ} (hc0 : 0 ≤ cc) (hcB : cc ≤ B) (hB2 : B ≤ 1 / 2) (hB0 : 0 < B) {Q₁ Q : ℕ} (hQ1 : 0 < Q₁)
    (hQ : Q₁ ≤ Q) {Lw : ℝ} (hL : Lw ≤ Real.exp (-((Q₁ * B) * (1 + 2 * B)))) :
    (B - cc) * ∑ i ∈ Finset.range Q, (1 - B) ^ i ≤ Q * ((B - cc) / B * (1 - Lw) / Q₁) := by
  have hgeo : B * ∑ i ∈ Finset.range Q, (1 - B) ^ i = 1 - (1 - B) ^ Q := by
    have := geom_sum_mul (1 - B) Q
    rw [show (1 - B) - 1 = -B by ring] at this
    linear_combination -this
  have hw := MatchSurv.surv_window (b := B) hB0.le hB2 hQ1 hQ hL
  have e : (B - cc) * ∑ i ∈ Finset.range Q, (1 - B) ^ i = (B - cc) / B * (1 - (1 - B) ^ Q) := by
    rw [← hgeo]; field_simp
  rw [e]
  have hr : 0 ≤ (B - cc) / B := div_nonneg (by linarith) hB0.le
  calc (B - cc) / B * (1 - (1 - B) ^ Q) ≤ (B - cc) / B * (Q * ((1 - Lw) / Q₁)) := mul_le_mul_of_nonneg_left hw hr
    _ = Q * ((B - cc) / B * (1 - Lw) / Q₁) := by ring

end ShrincsGolfCandidate.MatchSurv.Cost
end
