import ShrincsGolfCandidate.Match.CodeWCovClose
import ShrincsGolfCandidate.Match.SurvJensen

section
-- (merged from ShrincsGolfCandidate/Match/WinClose.lean)
/-! # Window closing (Slice H, steps H4/H5): survival bound with a per-window early-hit cap (`WinClose.lean`)

Generic part. For a window `Qlo ≤ Q ≤ Qhi` with early-hit cap `N`, a value `Bw` (`MaxFormHyp` at `LIFETIME + N`), a second moment
`m` (`Cov2Hyp` at `LIFETIME + N`) and a weight `th` of the early-hit square:
* `cap_ratio_le_w`: tail of the early hits at the cap `N` with `w = 2^-k` (`1 + w ≥ e^{w/(1+w)}`): at most `e^-255`;
* `strong_win`: a good key costs at most `Q * winRate`, `winRate = c + (1 - Lq y)/Qlo + half + th (s + Qhi s²) + (m/th + 2^-367)/Qlo`,
  `y = Qlo bU (1 + 2 bU)`, `bU ≥ Bw - c`, `s = 2^-SALT_Q`, `Lq y ≤ e^-y` (Taylor), the survival term by Jensen (`ev_surv_le`) and
  `surv_window`;
* `weak_win`: a weak key costs at most `5 Q R` if `9/2 c + 5 (r - Btot) ≤ 5 R` for `r = rateA, rateB` (full cap, today's bound);
* `bill_le_of_rate`: the bill from a rate `r` for strong and weak keys (same closing sum as `bill_le`);
* `bill_le_regress`: today's `bill_le` re-derived through `bill_le_of_rate` (one window, no survival term). -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

/-! ### Early-hit tail at a cap `N` (step 2) -/

/-- `1 + w ≥ e^{w/(1+w)}` for `w ≥ 0`. -/
theorem exp_div_le_one_add {w : ℝ} (hw : 0 ≤ w) : Real.exp (w / (1 + w)) ≤ 1 + w := by
  have hpos : 0 < 1 + w := by linarith
  have h := Real.add_one_le_exp (-(w / (1 + w)))
  have e1 : -(w / (1 + w)) + 1 = (1 + w)⁻¹ := by field_simp; ring
  rw [e1, Real.exp_neg] at h
  exact (inv_le_inv₀ hpos (Real.exp_pos _)).mp h

/-- Tail ratio of the early hits at cap `N`, weight `w = 2^-k`, if `Q q ≤ X` and `X w - (N+1) w/(1+w) ≤ -255`. -/
theorem cap_ratio_le_w (Q N k : ℕ) (q : ℝ≥0∞) (hq : q ≠ ⊤) {X : ℚ} (hX : 0 ≤ X) (hQq : (Q : ℝ≥0∞) * q ≤ ofQ X)
    (hnum : X * (1 / 2 ^ k) - (N + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    (1 + ENNReal.ofReal (1 / 2 ^ k) * q) ^ Q / (1 + ENNReal.ofReal (1 / 2 ^ k)) ^ (N + 1) ≤
      ENNReal.ofReal (Real.exp (-255)) := by
  set w : ℝ := 1 / 2 ^ k with hw
  have hw0 : 0 ≤ w := by positivity
  set qr := q.toReal with hqr
  have hq' : q = ENNReal.ofReal qr := (ENNReal.ofReal_toReal hq).symm
  have hqr0 : 0 ≤ qr := ENNReal.toReal_nonneg
  have hQqr : (Q : ℝ) * qr ≤ (X : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by exact_mod_cast hX)] at h
    exact h
  have hnum' : (X : ℝ) * w - (N + 1) * (w / (1 + w)) ≤ -255 := by
    have := (Rat.cast_le (K := ℝ)).mpr hnum
    push_cast at this; rw [hw]; exact this
  have hnumE : (1 + ENNReal.ofReal w * q) ^ Q = ENNReal.ofReal ((1 + w * qr) ^ Q) := by
    rw [hq', ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  have hnum_le : (1 + w * qr) ^ Q ≤ Real.exp (X * w) := by
    calc (1 + w * qr) ^ Q ≤ Real.exp (w * qr) ^ Q := by
          refine pow_le_pow_left₀ (by positivity) ?_ Q
          linarith [Real.add_one_le_exp (w * qr)]
      _ = Real.exp (Q * (w * qr)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (X * w) := by
          apply Real.exp_le_exp.mpr
          have : (Q : ℝ) * (w * qr) = (Q * qr) * w := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hQqr hw0
  have hden : (1 + ENNReal.ofReal w) ^ (N + 1) = ENNReal.ofReal ((1 + w) ^ (N + 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hw0, ← ENNReal.ofReal_pow (by positivity)]
  have hden_ge : Real.exp ((N + 1 : ℕ) * (w / (1 + w))) ≤ (1 + w) ^ (N + 1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_div_le_one_add hw0) _
  have hdpos : 0 < (1 + w) ^ (N + 1) := by positivity
  rw [hnumE, hden, ← ENNReal.ofReal_div_of_pos hdpos]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + w * qr) ^ Q / (1 + w) ^ (N + 1)
      ≤ Real.exp (X * w) / Real.exp ((N + 1 : ℕ) * (w / (1 + w))) :=
        div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hden_ge
    _ = Real.exp (X * w - (N + 1 : ℕ) * (w / (1 + w))) := by rw [Real.exp_sub]
    _ ≤ Real.exp (-255) := by
        apply Real.exp_le_exp.mpr; push_cast; exact hnum'

/-- Tail of the early hits at the cap `N` of a window. -/
theorem tail_cap_le_w {α : Type} {mx : ProbComp α} {K : α → ℕ} {Q N k : ℕ} {q : ℝ≥0∞} {X : ℚ}
    (h : FMHyp mx K Q q) (hq : q ≠ ⊤) (hX : 0 ≤ X) (hQq : (Q : ℝ≥0∞) * q ≤ ofQ X)
    (hnum : X * (1 / 2 ^ k) - (N + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    Pr[fun x => N < K x | mx] ≤ ofQ (1 / 2 ^ 367) := by
  refine ((tail_le_of_FM h (ENNReal.ofReal (1 / 2 ^ k)) ENNReal.ofReal_ne_top N).trans
    (cap_ratio_le_w Q N k q hq hX hQq hnum)).trans ?_
  unfold ofQ; apply ENNReal.ofReal_le_ofReal; push_cast; exact exp_neg255_le

/-! ### Rate of a window (step 3) -/

/-- Taylor lower bound of `e^-y` (`MatchSurv.exp_neg_ge`, `n = 4`). -/
def Lq (y : ℚ) : ℚ := (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * 5 / 96)⁻¹

theorem Lq_le {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ((Lq y : ℚ) : ℝ) ≤ Real.exp (-(y : ℝ)) := by
  have h := MatchSurv.exp_neg_ge (y := (y : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) (n := 4) (by norm_num)
  have e : ((Lq y : ℚ) : ℝ) = ((∑ m ∈ Finset.range 4, (y : ℝ) ^ m / m.factorial) + (y : ℝ) ^ 4 * (4 + 1) / ((4 : ℕ).factorial * 4))⁻¹ := by
    unfold Lq; push_cast; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring_nf
  rw [e]; exact_mod_cast h

/-- Rate per query of a good key in the window `[Qlo, Qhi]`. -/
def winRate (Qlo Qhi : ℕ) (bU th m : ℚ) : ℚ :=
  Sheet.c + (1 - Lq (Qlo * bU * (1 + 2 * bU))) / Qlo + Sheet.half +
    th * (1 / 2 ^ SALT_Q + Qhi * (1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q))) + (m / th + 1 / 2 ^ 367) / Qlo

theorem halfCost_le_half {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zm ≤ wgt S) :
    halfCost P ≤ ofQ Sheet.half := by
  obtain ⟨-, -, -, n4, n5, -, -, n8⟩ := numbers
  rw [← n8, ofQ_mul n5, ofQ_add (by positivity) (by positivity)]
  unfold halfCost cE
  refine mul_le_mul' le_rfl (add_le_add ?_ (rootBad_le S P hP hS))
  have : ofQ (hb / 2) = ofQ hb / 2 := by
    unfold ofQ; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]
  exact ENNReal.div_le_div_right (halfBad_le S P hP hS) 2

theorem ofQ_add_le {x y : ℝ≥0∞} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ ofQ a) (hy : y ≤ ofQ b) : x + y ≤ ofQ (a + b) := by
  rw [ofQ_add ha hb]; exact add_le_add hx hy

/-- **A good key in a window.** -/
theorem strong_win {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {N k Qlo Qhi Q : ℕ} {Bw m th bU : ℚ}
    (hMF : MaxFormHyp P covL LIFETIME N cE (ofQ Bw)) (hC2 : Cov2Hyp P covL LIFETIME N (ofQ m))
    (hlo : 0 < Qlo) (hQ1 : Qlo ≤ Q) (hQ2 : Q ≤ Qhi) (hQhi : Qhi ≤ 2 ^ 127)
    (hb : Bw ≤ Sheet.c + bU) (hb0 : 0 ≤ bU) (hb1 : bU ≤ 1 / 2) (hy : Qlo * bU * (1 + 2 * bU) ≤ 1)
    (hth : 0 < th) (hm : 0 ≤ m)
    (htail : (Qhi * (1 / 2 ^ SALT_Q) : ℚ) * (1 / 2 ^ k) - (N + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    keyCost P A Q ≤ ofQ (Q * winRate Qlo Qhi bU th m) := by
  obtain ⟨-, -, -, -, n5, -⟩ := numbers
  obtain ⟨hFM, hqt, hqle, -⟩ := ShrincsGolfCandidate.S2769.DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q LIFETIME (hQ2.trans hQhi)
  replace hqle : _ ≤ ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ := hqle
  have hs0 : (0 : ℚ) ≤ 1 / 2 ^ SALT_Q := by positivity
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  have hth0 : 0 ≤ th := hth.le
  have hl0 : (0 : ℚ) < Qlo := by exact_mod_cast hlo
  have hy0 : (0 : ℚ) ≤ Qlo * bU * (1 + 2 * bU) := by positivity
  have hb1r : (bU : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hb1; push_cast at this; exact this
  have hb0r : (0 : ℝ) ≤ bU := by exact_mod_cast hb0
  have hL : ((Lq (Qlo * bU * (1 + 2 * bU)) : ℚ) : ℝ) ≤ Real.exp (-(((Qlo : ℝ) * (bU : ℝ)) * (1 + 2 * (bU : ℝ)))) := by
    have := Lq_le hy0 hy; push_cast at this; exact this
  have hL1 : 0 ≤ 1 - Lq (Qlo * bU * (1 + 2 * bU)) := by
    have h0 : (0 : ℝ) ≤ (Qlo : ℝ) * (bU : ℝ) * (1 + 2 * (bU : ℝ)) := by exact_mod_cast hy0
    have h1 : Real.exp (-(((Qlo : ℝ) * (bU : ℝ)) * (1 + 2 * (bU : ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : ((Lq (Qlo * bU * (1 + 2 * bU)) : ℚ) : ℝ) ≤ 1 := hL.trans h1
    have h3 : Lq (Qlo * bU * (1 + 2 * bU)) ≤ 1 := by exact_mod_cast h2
    linarith
  -- weight of the early-hit square
  have hθ0 : ofQ th ≠ 0 := by unfold ofQ; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact_mod_cast hth
  have hθt : ofQ th ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ofQ th)⁻¹ = ofQ (1 / th) := by
    unfold ofQ; rw [one_div, Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hth)]
  have hS := MatchSurv.Cost.detGame_badH_le_surv P covL covL_mono A Q LIFETIME N cE (ofQ th) hθ0 hθt
  -- survival term (Jensen + one window)
  have hcE : cE = ofQ Sheet.c := rfl
  have hB : expectedValue (sampleList P.dist (LIFETIME + N)) (fun t => max cE (Ycov P covL t)) ≤ cE + ofQ bU := by
    refine hMF.trans ?_; rw [hcE, ← ofQ_add n5 hb0]; exact ofQ_mono hb
  have hbU1 : ofQ bU ≤ 1 := by
    have h1 : ofQ bU ≤ ofQ 1 := ofQ_mono (by linarith)
    have h2 : ofQ 1 = 1 := by unfold ofQ; simp
    rw [h2] at h1; exact h1
  have hJ := MatchSurv.Cost.ev_surv_le (sampleList P.dist (LIFETIME + N)) (Ycov P covL) (cc := cE) (b := ofQ bU)
    ENNReal.ofReal_ne_top hbU1 hB Q
  have hW := MatchSurv.surv_window (b := (bU : ℝ)) hb0r hb1r hlo hQ1 hL
  have hsurv : (1 : ℝ≥0∞) - (1 - ofQ bU) ^ Q ≤ ofQ (Q * ((1 - Lq (Qlo * bU * (1 + 2 * bU))) / Qlo)) := by
    have hb0' : (0 : ℝ) ≤ bU := hb0r
    have hb1' : (bU : ℝ) ≤ 1 := by linarith
    unfold ofQ
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hb0', ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_sub _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast; exact hW
  have hE : expectedValue (sampleList P.dist (LIFETIME + N))
      (fun t => (1 - MatchSurv.Cost.sT cE (Ycov P covL t) ^ Q) + cE * (Q : ℝ≥0∞)) ≤
      ofQ (Q * ((1 - Lq (Qlo * bU * (1 + 2 * bU))) / Qlo) + Q * Sheet.c) := by
    rw [expectedValue_add, expectedValue_const (by simp)]
    refine ofQ_add_le (by positivity) (by positivity) (hJ.trans hsurv) (le_of_eq ?_)
    rw [hcE, ofQ_mul hQ0, ofQ_nat, mul_comm]
  -- tail at the cap
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ ShrincsGolfCandidate.S2769.SALT_BITS) ≤ ofQ (Qhi * (1 / 2 ^ SALT_Q)) := by
    rw [ofQ_mul (by positivity), ofQ_nat, ofQ_pow_inv]
    exact mul_le_mul' (by exact_mod_cast hQ2) hqle
  have hT := tail_cap_le_w (N := N) (k := k) hFM hqt (by positivity) hQq htail
  -- early-hit square and second moment
  have hQq' : (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ ShrincsGolfCandidate.S2769.SALT_BITS) ≤ ofQ (Q * (1 / 2 ^ SALT_Q)) := by
    rw [ofQ_mul hQ0, ofQ_nat, ofQ_pow_inv]
    exact mul_le_mul' le_rfl hqle
  have hsq : ofQ th * expectedValue (detGame P A Q LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) ≤
      ofQ (th * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q)))) := by
    rw [ofQ_mul hth0]
    refine mul_le_mul' le_rfl ((ev_sq_le_of_FM hFM).trans (ofQ_add_le (by positivity) (by positivity) hQq' ?_))
    rw [ofQ_mul (by positivity), sq]; exact mul_le_mul' hQq' hQq'
  have hc2 : (ofQ th)⁻¹ * expectedValue (sampleList P.dist (LIFETIME + N)) (fun t => cov P covL t ^ 2) ≤ ofQ (1 / th * m) := by
    rw [hinv, ofQ_mul (by positivity)]; exact mul_le_mul' le_rfl hC2
  have hh : (Q : ℝ≥0∞) * halfCost P ≤ ofQ (Q * Sheet.half) := by
    rw [ofQ_mul hQ0, ofQ_nat]; exact mul_le_mul' le_rfl (halfCost_le_half hP hM)
  have hhalf : 0 ≤ Sheet.half := numbers.2.1
  -- sum
  have hsum := add_le_add (hS.trans (ofQ_add_le (by positivity) (by positivity)
      (ofQ_add_le (by positivity) (by positivity) hE hT) (ofQ_add_le (by positivity) (by positivity) hsq hc2))) hh
  unfold keyCost
  refine hsum.trans ((ofQ_add_le (by positivity) (by positivity) le_rfl le_rfl).trans (ofQ_mono ?_))
  -- rational closing: Q ≥ Qlo, Q ≤ Qhi
  have hQlo : (Qlo : ℚ) ≤ Q := by exact_mod_cast hQ1
  have hQhi' : (Q : ℚ) ≤ Qhi := by exact_mod_cast hQ2
  have k1 : (1 / 2 ^ 367 : ℚ) + 1 / th * m ≤ Q * ((m / th + 1 / 2 ^ 367) / Qlo) := by
    have hx : (0 : ℚ) ≤ m / th + 1 / 2 ^ 367 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hl0]
    have : (1 / 2 ^ 367 + 1 / th * m) * Qlo = (m / th + 1 / 2 ^ 367) * Qlo := by ring
    rw [this, mul_comm (Q : ℚ)]; exact mul_le_mul_of_nonneg_left hQlo hx
  have k2 : th * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) ≤
      Q * (th * (1 / 2 ^ SALT_Q + Qhi * (1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q)))) := by
    have h3 : th * ((1 / 2 ^ SALT_Q) * (1 / 2 ^ SALT_Q)) * (Q * Q) ≤ th * ((1 / 2 ^ SALT_Q) * (1 / 2 ^ SALT_Q)) * (Q * Qhi) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQhi' hQ0) (by positivity)
    have e1 : th * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) =
        th * (1 / 2 ^ SALT_Q) * Q + th * ((1 / 2 ^ SALT_Q) * (1 / 2 ^ SALT_Q)) * (Q * Q) := by ring
    have e2 : (Q : ℚ) * (th * (1 / 2 ^ SALT_Q + Qhi * (1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q)))) =
        th * (1 / 2 ^ SALT_Q) * Q + th * ((1 / 2 ^ SALT_Q) * (1 / 2 ^ SALT_Q)) * (Q * Qhi) := by ring
    rw [e1, e2]; linarith
  have e3 : (Q : ℚ) * winRate Qlo Qhi bU th m = Q * ((1 - Lq (Qlo * bU * (1 + 2 * bU))) / Qlo) + Q * Sheet.c + Q * Sheet.half +
      Q * (th * (1 / 2 ^ SALT_Q + Qhi * (1 / 2 ^ SALT_Q * (1 / 2 ^ SALT_Q)))) + Q * ((m / th + 1 / 2 ^ 367) / Qlo) := by
    unfold winRate; ring
  rw [e3]; linarith [k1, k2]

/-! ### Weak keys and the bill from a rate -/

/-- **A weak key** in any window: the full-cap bound of today. -/
theorem weak_win (H : TableFacts) {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) {R : ℚ}
    (hR : ∀ r ∈ [rateA, rateB], 9 / 2 * Sheet.c + 5 * (r - Btot) ≤ 5 * R) :
    keyCost P A Q ≤ 5 * ofQ (Q * R) := by
  obtain ⟨n1, n2, n3, n4, n5, -, n7, -⟩ := numbers
  obtain ⟨r, hr, hle⟩ := betaQ_le h1 h2
  have hR' := hR r hr
  have h1' := r97_le hP A h2 (Cross.weak_facts_cross H (fireFact H) S P hP hS) (by positivity) (by positivity)
  refine (add_le_add h1' (mul_le_mul' le_rfl (halfCost_le P))).trans ?_
  have h5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  rw [← ofQ_nat Q, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity), h5, ← ofQ_mul (by norm_num)]
  apply ofQ_mono
  have hx : (0 : ℚ) ≤ 1 / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) := by positivity
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  have hm := mul_le_mul_of_nonneg_left hR' hQ0
  have hβ : betaQ Q ≤ Q * r := hle
  unfold betaQ at hβ
  have hy : (0 : ℚ) ≤ 2 ^ thE Q * Cross.m2C := by positivity
  generalize (1 : ℚ) / 2 ^ thE Q * (Q * (1 / 2 ^ SALT_Q) + Q * (1 / 2 ^ SALT_Q) * (Q * (1 / 2 ^ SALT_Q))) = x at *
  generalize (2 : ℚ) ^ thE Q = z at *
  have h367 : (0 : ℚ) ≤ 1 / 2 ^ 367 := by positivity
  generalize (1 : ℚ) / 2 ^ 367 = e at *
  nlinarith

/-- **The bill from a rate**: strong keys at most `Q r`, weak keys at most `5 Q r` (as `bill_le`). -/
theorem bill_le_of_rate {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) {r ε : ℚ} (hr0 : 0 ≤ r) (hε : 0 ≤ ε)
    (hs : ∀ e, Sheet.Zm ≤ wgt (alive (fails e)) → keyCost (P e) (A e) Q ≤ ofQ (Q * r))
    (hw : ∀ e, Sheet.Zw ≤ wgt (alive (fails e)) → keyCost (P e) (A e) Q ≤ 5 * ofQ (Q * r))
    (hnum : (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * r + 4 * (1 / 2 ^ 160) / Q_KEYGEN) + ε / Q_KEYGEN ≤ 1 / 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ ε ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨hts, htw⟩ := alive_tail σ fails hF
  have havg := twoTier_avg σ (fun e => keyCost (P e) (A e) Q) (fun e => wgt (alive (fails e)))
    (fun e h => hs e h) (fun e h => hw e h) (fun e => any_key (P e) (A e) h2) hts htw
  have e1 : (1 : ℝ≥0∞) = ofQ 1 := by unfold ofQ; simp
  have e4 : (4 : ℝ≥0∞) = ofQ 4 := by unfold ofQ; simp
  have e5 : (5 : ℝ≥0∞) = ofQ 5 := by unfold ofQ; simp
  have eR : (Q : ℝ≥0∞) / 2 ^ 127 = ofQ (Q * (1 / 2 ^ 127)) := by
    rw [ofQ_mul (by positivity), ofQ_nat, ofQ_pow_inv, div_eq_mul_inv]
  refine (add_le_add (mul_le_mul' le_rfl havg) le_rfl).trans ?_
  rw [eR, e1, e4, e5, ← ofQ_mul (by norm_num), ← ofQ_add (by norm_num) (by positivity), ← ofQ_add (by norm_num) (by positivity),
    ← ofQ_mul (by positivity), ← ofQ_mul (by norm_num), ← ofQ_add (by positivity) (by positivity), ← ofQ_mul (by positivity),
    ← ofQ_add (by positivity) hε]
  apply ofQ_mono
  have hq0 : (0 : ℚ) < (Q_KEYGEN : Nat) := by exact Nat.cast_pos.mpr (by decide +kernel)
  have h1' : ((Q_KEYGEN : Nat) : ℚ) ≤ Q := by exact_mod_cast h1
  have key : ∀ {x : ℚ}, 0 ≤ x → x ≤ Q * (x / (Q_KEYGEN : Nat)) := fun {x} hx => by
    rw [mul_div_assoc', le_div_iff₀ hq0, mul_comm]; exact mul_le_mul_of_nonneg_right h1' hx
  have a := key (x := 4 * (1 / 2 ^ 160)) (by positivity)
  have b := key (x := ε) hε
  calc (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * (Q * r) + 4 * (1 / 2 ^ 160)) + ε
      ≤ (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * (Q * r) + Q * (4 * (1 / 2 ^ 160) / (Q_KEYGEN : Nat))) + Q * (ε / (Q_KEYGEN : Nat)) := by
        gcongr
    _ = Q * ((1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * r + 4 * (1 / 2 ^ 160) / (Q_KEYGEN : Nat)) + ε / (Q_KEYGEN : Nat)) := by ring
    _ ≤ Q * (1 / 2 ^ 127) := mul_le_mul_of_nonneg_left hnum (by positivity)

/-- **Regression**: today's `bill_le` (one window `[Q_KEYGEN, 2^127]` at the full cap, union bound, rates `rateA`/`rateB`) through
`bill_le_of_rate`, given today's closing numerals for `rateA` and `rateB`. -/
theorem bill_le_regress (H : TableFacts) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    (hnum : ∀ r ∈ [rateA, rateB], (1 + 1 / 2 ^ 80) * ((1 + 5 * (1 / 2 ^ 24)) * r + 4 * (1 / 2 ^ 160) / Q_KEYGEN) + 1 / 2 ^ 145 / Q_KEYGEN ≤ 1 / 2 ^ 127)
    {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨r, hr, hle⟩ := betaQ_le h1 h2
  have hβ : 0 ≤ betaQ Q := by
    obtain ⟨n1, n2, n3, -⟩ := numbers
    unfold betaQ Btot; positivity
  have hQ : (0 : ℚ) < Q := lt_of_lt_of_le (show (0 : ℚ) < (Q_KEYGEN : Nat) by exact Nat.cast_pos.mpr (by decide +kernel)) (by exact_mod_cast h1)
  have hr0 : 0 ≤ r := by
    by_contra hn; push Not at hn
    have : (Q : ℚ) * r < 0 := mul_neg_of_pos_of_neg hQ hn
    linarith
  have hb : ofQ (betaQ Q) ≤ ofQ (Q * r) := ofQ_mono hle
  exact bill_le_of_rate σ fails P A hF hP h1 h2 hr0 (by positivity)
    (fun e h => (strong_key H (hP e) h (A e) h2).trans hb)
    (fun e h => (weak_key H (hP e) h (A e) h2).trans (mul_le_mul' le_rfl hb))
    (hnum r hr)

end ShrincsGolfCandidate.KeyW.Security
end

section
-- (merged from ShrincsGolfCandidate/Match/WinClose2.lean)
/-! # Window closing with the H5 survival potential (builder o58)

`strong_win2`: a good key in a window `Qlo ≤ Q ≤ Qhi` costs at most `Q * winRate2`,
`winRate2 = c + (bU/B)(1 - LqN nT y)/Qlo + half + th (s + Qhi s²) + (m/th + 2^-367)/Qlo`, `B = c + bU`, `y = Qlo B (1 + 2B)`,
`s = 2^-sQ` with the salt numeral `sQ ≤ SALT_Q` (salt-`sQ+1` numerals check on any tree whose salt is at least that), `LqN nT`
the Taylor lower bound of `e^-y` of order `nT`. The per-tape term is `detGame_badH_le_surv2`, the tape average `ev_surv2_le`
(no joint concavity), the window `surv2_window`. -/
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Cost
open scoped BigOperators ENNReal

/-- Taylor lower bound of `e^-y` of order `n` (`MatchSurv.exp_neg_ge`). -/
def LqN (n : ℕ) (y : ℚ) : ℚ :=
  ((∑ m ∈ Finset.range n, y ^ m / (m.factorial : ℚ)) + y ^ n * (n + 1) / ((n.factorial : ℚ) * n))⁻¹

theorem LqN_le {n : ℕ} (hn : 0 < n) {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ((LqN n y : ℚ) : ℝ) ≤ Real.exp (-(y : ℝ)) := by
  have h := MatchSurv.exp_neg_ge (y := (y : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) hn
  have e : ((LqN n y : ℚ) : ℝ) = ((∑ m ∈ Finset.range n, (y : ℝ) ^ m / m.factorial) + (y : ℝ) ^ n * (n + 1) / (n.factorial * n))⁻¹ := by
    unfold LqN; push_cast; rfl
  rw [e]; exact h

/-- Rate per query of a good key in the window `[Qlo, Qhi]` (H5 survival). -/
def winRate2 (nT sQ Qlo Qhi : ℕ) (bU th m : ℚ) : ℚ :=
  Sheet.c + bU / (Sheet.c + bU) * (1 - LqN nT (Qlo * (Sheet.c + bU) * (1 + 2 * (Sheet.c + bU)))) / Qlo + Sheet.half +
    th * (1 / 2 ^ sQ + Qhi * (1 / 2 ^ sQ * (1 / 2 ^ sQ))) + (m / th + 1 / 2 ^ 367) / Qlo

/-- `ofQ x = ENNReal.ofReal x` for the geometric sum. -/
theorem geomS_ofReal {x : ℝ} (hx : 0 ≤ x) (Q : ℕ) :
    MatchSurv.Cost.geomS (ENNReal.ofReal x) Q = ENNReal.ofReal (∑ i ∈ Finset.range Q, x ^ i) := by
  unfold MatchSurv.Cost.geomS
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg hx i)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_pow hx i).symm

/-- **A good key in a window (H5).** -/
theorem strong_win2 {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hM : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {N k nT sQ Qlo Qhi Q : ℕ} {Bw m th bU : ℚ}
    (hMF : MaxFormHyp P covL LIFETIME N cE (ofQ Bw)) (hC2 : Cov2Hyp P covL LIFETIME N (ofQ m))
    (hsQ : sQ ≤ SALT_Q) (hnT : 0 < nT)
    (hlo : 0 < Qlo) (hQ1 : Qlo ≤ Q) (hQ2 : Q ≤ Qhi) (hQhi : Qhi ≤ 2 ^ 127)
    (hb : Bw ≤ Sheet.c + bU) (hb0 : 0 ≤ bU) (hcpos : 0 < Sheet.c) (hb1 : Sheet.c + bU ≤ 1 / 2)
    (hy : Qlo * (Sheet.c + bU) * (1 + 2 * (Sheet.c + bU)) ≤ 1)
    (hth : 0 < th) (hm : 0 ≤ m)
    (htail : (Qhi * (1 / 2 ^ sQ) : ℚ) * (1 / 2 ^ k) - (N + 1) * ((1 / 2 ^ k) / (1 + 1 / 2 ^ k)) ≤ -255) :
    keyCost P A Q ≤ ofQ (Q * winRate2 nT sQ Qlo Qhi bU th m) := by
  obtain ⟨-, -, -, -, n5, -⟩ := numbers
  obtain ⟨hFM, hqt, hqle0, -⟩ := ShrincsGolfCandidate.S2769.DetFMSalt.detFMHyp_salt P hP.line hP.r0 A Q LIFETIME (hQ2.trans hQhi)
  replace hqle0 : _ ≤ ((2 : ℝ≥0∞) ^ SALT_Q)⁻¹ := hqle0
  have hqle : (2 - P.accProb) / 2 ^ ShrincsGolfCandidate.S2769.SALT_BITS ≤ ((2 : ℝ≥0∞) ^ sQ)⁻¹ :=
    hqle0.trans (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hsQ))
  have hQ0 : (0 : ℚ) ≤ Q := by positivity
  have hth0 : 0 ≤ th := hth.le
  have hl0 : (0 : ℚ) < Qlo := by exact_mod_cast hlo
  set Bq : ℚ := Sheet.c + bU with hBq
  set yq : ℚ := Qlo * Bq * (1 + 2 * Bq) with hyq
  have hB0 : 0 < Bq := by rw [hBq]; linarith
  have hy0 : (0 : ℚ) ≤ yq := by rw [hyq]; positivity
  have hL : ((LqN nT yq : ℚ) : ℝ) ≤ Real.exp (-(((Qlo : ℝ) * (Bq : ℝ)) * (1 + 2 * (Bq : ℝ)))) := by
    have := LqN_le hnT hy0 hy
    have e : ((yq : ℚ) : ℝ) = (Qlo : ℝ) * (Bq : ℝ) * (1 + 2 * (Bq : ℝ)) := by rw [hyq]; push_cast; ring
    rw [e] at this; exact this
  have hL1 : 0 ≤ 1 - LqN nT yq := by
    have h0 : (0 : ℝ) ≤ (Qlo : ℝ) * (Bq : ℝ) * (1 + 2 * (Bq : ℝ)) := by exact_mod_cast (show (0 : ℚ) ≤ Qlo * Bq * (1 + 2 * Bq) from hy0)
    have h1 : Real.exp (-(((Qlo : ℝ) * (Bq : ℝ)) * (1 + 2 * (Bq : ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : ((LqN nT yq : ℚ) : ℝ) ≤ 1 := hL.trans h1
    have h3 : LqN nT yq ≤ 1 := by exact_mod_cast h2
    linarith
  -- weight of the early-hit square
  have hθ0 : ofQ th ≠ 0 := by unfold ofQ; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact_mod_cast hth
  have hθt : ofQ th ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ofQ th)⁻¹ = ofQ (1 / th) := by
    unfold ofQ; rw [one_div, Rat.cast_inv, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hth)]
  have hcE : cE = ofQ Sheet.c := rfl
  have hc1 : cE ≤ 1 := by
    rw [hcE]; have h : ofQ Sheet.c ≤ ofQ 1 := ofQ_mono (by linarith)
    have h2 : ofQ 1 = 1 := by unfold ofQ; simp
    rwa [h2] at h
  have hS := MatchSurv.Cost.detGame_badH_le_surv2 P covL covL_mono A Q LIFETIME N cE hc1 (ofQ th) hθ0 hθt
  -- survival term (tape average + one window)
  have hBE : expectedValue (sampleList P.dist (LIFETIME + N)) (fun t => MatchSurv.Cost.mT cE (Ycov P covL t)) ≤ ofQ Bq :=
    (expectedValue_mono _ fun t => min_le_right _ _).trans (hMF.trans (ofQ_mono hb))
  have hcB : cE ≤ ofQ Bq := by rw [hcE]; exact ofQ_mono (by rw [hBq]; linarith)
  have hB1 : ofQ Bq ≤ 1 := by
    have h : ofQ Bq ≤ ofQ 1 := ofQ_mono (by linarith)
    have h2 : ofQ 1 = 1 := by unfold ofQ; simp
    rwa [h2] at h
  have hJ := MatchSurv.Cost.ev_surv2_le (sampleList P.dist (LIFETIME + N)) (fun t => MatchSurv.Cost.mT cE (Ycov P covL t))
    (fun t => MatchSurv.Cost.mT_le_one _ _) (fun t => MatchSurv.Cost.cc_le_mT hc1 _) hcB hB1 hBE Q
  have hBr2 : (Bq : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr hb1; push_cast at this; exact this
  have hW := MatchSurv.Cost.surv2_window (cc := (Sheet.c : ℝ)) (B := (Bq : ℝ)) (by exact_mod_cast n5)
    (by rw [hBq]; push_cast; linarith [(show (0 : ℝ) ≤ bU by exact_mod_cast hb0)])
    hBr2 (by exact_mod_cast hB0) hlo hQ1 hL
  have hsurv : (ofQ Bq - cE) * MatchSurv.Cost.geomS (1 - ofQ Bq) Q ≤
      ofQ (Q * (bU / Bq * (1 - LqN nT yq) / Qlo)) := by
    have hBr : (0 : ℝ) ≤ (Bq : ℝ) := by exact_mod_cast hB0.le
    have e1 : ofQ Bq - cE = ENNReal.ofReal ((Bq : ℝ) - (Sheet.c : ℝ)) := by
      rw [hcE]; unfold ofQ; rw [ENNReal.ofReal_sub _ (by exact_mod_cast n5)]
    have e2 : (1 : ℝ≥0∞) - ofQ Bq = ENNReal.ofReal (1 - (Bq : ℝ)) := by
      unfold ofQ; rw [ENNReal.ofReal_sub _ hBr, ENNReal.ofReal_one]
    rw [e1, e2, geomS_ofReal (by linarith), ← ENNReal.ofReal_mul (by rw [hBq]; push_cast; linarith [(show (0 : ℝ) ≤ bU by exact_mod_cast hb0)])]
    unfold ofQ
    apply ENNReal.ofReal_le_ofReal
    have e3 : (bU : ℝ) = (Bq : ℝ) - (Sheet.c : ℝ) := by rw [hBq]; push_cast; ring
    push_cast; rw [e3]; exact hW
  have hE : expectedValue (sampleList P.dist (LIFETIME + N))
      (fun t => cE * (Q : ℝ≥0∞) + (MatchSurv.Cost.mT cE (Ycov P covL t) - cE) *
        MatchSurv.Cost.geomS (1 - MatchSurv.Cost.mT cE (Ycov P covL t)) Q) ≤
      ofQ (Q * (bU / Bq * (1 - LqN nT yq) / Qlo) + Q * Sheet.c) := by
    rw [expectedValue_add, expectedValue_const (by simp), add_comm]
    refine ofQ_add_le (by positivity) (by positivity) (hJ.trans hsurv) (le_of_eq ?_)
    rw [hcE, ofQ_mul hQ0, ofQ_nat, mul_comm]
  -- tail at the cap
  have hQq : (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ ShrincsGolfCandidate.S2769.SALT_BITS) ≤ ofQ (Qhi * (1 / 2 ^ sQ)) := by
    rw [ofQ_mul (by positivity), ofQ_nat, ofQ_pow_inv]
    exact mul_le_mul' (by exact_mod_cast hQ2) hqle
  have hT := tail_cap_le_w (N := N) (k := k) hFM hqt (by positivity) hQq htail
  -- early-hit square and second moment
  have hQq' : (Q : ℝ≥0∞) * ((2 - P.accProb) / 2 ^ ShrincsGolfCandidate.S2769.SALT_BITS) ≤ ofQ (Q * (1 / 2 ^ sQ)) := by
    rw [ofQ_mul hQ0, ofQ_nat, ofQ_pow_inv]
    exact mul_le_mul' le_rfl hqle
  have hsq : ofQ th * expectedValue (detGame P A Q LIFETIME) (fun c => (c.early.length : ℝ≥0∞) ^ 2) ≤
      ofQ (th * (Q * (1 / 2 ^ sQ) + Q * (1 / 2 ^ sQ) * (Q * (1 / 2 ^ sQ)))) := by
    rw [ofQ_mul hth0]
    refine mul_le_mul' le_rfl ((ev_sq_le_of_FM hFM).trans (ofQ_add_le (by positivity) (by positivity) hQq' ?_))
    rw [ofQ_mul (by positivity), sq]; exact mul_le_mul' hQq' hQq'
  have hc2 : (ofQ th)⁻¹ * expectedValue (sampleList P.dist (LIFETIME + N)) (fun t => cov P covL t ^ 2) ≤ ofQ (1 / th * m) := by
    rw [hinv, ofQ_mul (by positivity)]; exact mul_le_mul' le_rfl hC2
  have hh : (Q : ℝ≥0∞) * halfCost P ≤ ofQ (Q * Sheet.half) := by
    rw [ofQ_mul hQ0, ofQ_nat]; exact mul_le_mul' le_rfl (halfCost_le_half hP hM)
  have hhalf : 0 ≤ Sheet.half := numbers.2.1
  have hrate0 : 0 ≤ bU / Bq * (1 - LqN nT yq) / Qlo := by positivity
  -- sum
  have hsum := add_le_add (hS.trans (ofQ_add_le (by positivity) (by positivity)
      (ofQ_add_le (by positivity) (by positivity) hE hT) (ofQ_add_le (by positivity) (by positivity) hsq hc2))) hh
  unfold keyCost
  refine hsum.trans ((ofQ_add_le (by positivity) (by positivity) le_rfl le_rfl).trans (ofQ_mono ?_))
  -- rational closing: Q ≥ Qlo, Q ≤ Qhi
  have hQlo : (Qlo : ℚ) ≤ Q := by exact_mod_cast hQ1
  have hQhi' : (Q : ℚ) ≤ Qhi := by exact_mod_cast hQ2
  have k1 : (1 / 2 ^ 367 : ℚ) + 1 / th * m ≤ Q * ((m / th + 1 / 2 ^ 367) / Qlo) := by
    have hx : (0 : ℚ) ≤ m / th + 1 / 2 ^ 367 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hl0]
    have : (1 / 2 ^ 367 + 1 / th * m) * Qlo = (m / th + 1 / 2 ^ 367) * Qlo := by ring
    rw [this, mul_comm (Q : ℚ)]; exact mul_le_mul_of_nonneg_left hQlo hx
  have k2 : th * (Q * (1 / 2 ^ sQ) + Q * (1 / 2 ^ sQ) * (Q * (1 / 2 ^ sQ))) ≤
      Q * (th * (1 / 2 ^ sQ + Qhi * (1 / 2 ^ sQ * (1 / 2 ^ sQ)))) := by
    have h3 : th * ((1 / 2 ^ sQ) * (1 / 2 ^ sQ)) * (Q * Q) ≤ th * ((1 / 2 ^ sQ) * (1 / 2 ^ sQ)) * (Q * Qhi) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQhi' hQ0) (by positivity)
    have e1 : th * (Q * (1 / 2 ^ sQ) + Q * (1 / 2 ^ sQ) * (Q * (1 / 2 ^ sQ))) =
        th * (1 / 2 ^ sQ) * Q + th * ((1 / 2 ^ sQ) * (1 / 2 ^ sQ)) * (Q * Q) := by ring
    have e2 : (Q : ℚ) * (th * (1 / 2 ^ sQ + Qhi * (1 / 2 ^ sQ * (1 / 2 ^ sQ)))) =
        th * (1 / 2 ^ sQ) * Q + th * ((1 / 2 ^ sQ) * (1 / 2 ^ sQ)) * (Q * Qhi) := by ring
    rw [e1, e2]; linarith
  have e3 : (Q : ℚ) * winRate2 nT sQ Qlo Qhi bU th m = Q * (bU / Bq * (1 - LqN nT yq) / Qlo) + Q * Sheet.c + Q * Sheet.half +
      Q * (th * (1 / 2 ^ sQ + Qhi * (1 / 2 ^ sQ * (1 / 2 ^ sQ)))) + Q * ((m / th + 1 / 2 ^ 367) / Qlo) := by
    unfold winRate2; rw [hyq, hBq]; ring
  rw [e3]; linarith [k1, k2]

end ShrincsGolfCandidate.KeyW.Security
end

section
-- (merged from ShrincsGolfCandidate/Match/Win/WinBill94.lean)
/-! # The window bill as one hypothesis (`Win/WinBill94.lean`)

`WinBill94` is the statement of `bill_wide_win` (`Win/WinTable.lean`) verbatim, at the tree's numbers (`K_MSG`, `SALT_BITS`, tables).
It is discharged by the window table generated for this tree (o58: survival potential `strong_win2`, windows at salt 94);
until then the certificate `certificate_of_open` takes it as an explicit hypothesis. -/

namespace ShrincsGolfCandidate.KeyW.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- **The window bill** (statement of `bill_wide_win`). -/
def WinBill94 : Prop :=
  ∀ (_H : TableFacts) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (_hF : FailLaw σ fails) (_hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (_h1 : Q_KEYGEN ≤ Q) (_h2 : Q ≤ 2 ^ 127),
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 127) ≤ (Q : ℝ≥0∞) / 2 ^ 127

/-- The statement of `bill_le_win` from `WinBill94`. -/
theorem bill_le_of_winBill94 (hW : WinBill94) (H : TableFacts) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat))
    (P : Env → Prm Salt GoodDigest) (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  le_trans (add_le_add le_rfl (ofQ_mono (by norm_num))) (hW H σ fails P A hF hP h1 h2)

end ShrincsGolfCandidate.KeyW.Security
end
