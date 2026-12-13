import ShrincsGolfCandidate.Match.J7Early
import ShrincsGolfCandidate.Match.J4Guess

/-! Window bounds for the tape mean and the two early-hit charges in J8. -/

namespace ShrincsGolfCandidate.J9

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769 S2769.Scheme S2769.Red
open S2769.SaltCore (Salt)
open S2769.Security (cE covL ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono)
open KeyW.Security (LqN LqN_le ofQ_pow_inv)
open scoped ENNReal

set_option exponentiation.threshold 512

structure Window where
  lo : ℕ
  hi : ℕ
  cap : ℕ
  k : ℕ
  order : ℕ
  excess : ℚ
  theta : ℚ

def floorQ : ℚ := 1 / 2 ^ 128

def Window.hazard (w : Window) : ℚ := Match2769.c + w.excess - floorQ

def Window.y (w : Window) : ℚ := w.lo * w.hazard * (1 + 2 * w.hazard)

def Window.tapeRate (w : Window) : ℚ := floorQ + (1 - LqN w.order w.y) / w.lo

def saltRate : ℚ := 1 / 2 ^ SALT_Q

def Window.earlyRate (w : Window) (m : ℚ) : ℚ :=
  w.theta * (saltRate + w.hi * saltRate ^ 2) + (m / w.theta + 1 / 2 ^ 367) / w.lo

def winRateJ8 (w : Window) (m : ℚ) : ℚ :=
  w.tapeRate + w.earlyRate m + Match2769.half

/-- Scalar hypotheses on a single row. The threshold for the Taylor bound uses the excess
above the J8 guess floor, whereas the max-form bound includes that floor. -/
structure Window.Valid (w : Window) : Prop where
  lo_pos : 0 < w.lo
  hi_le : w.hi ≤ 2 ^ 127
  order_pos : 0 < w.order
  hazard_nonneg : 0 ≤ w.hazard
  hazard_le : w.hazard ≤ 1 / 2
  y_le : w.y ≤ 1
  theta_pos : 0 < w.theta
  tail : (w.hi * saltRate) * (1 / 2 ^ w.k) -
    ((w.cap + 1 : ℕ) : ℚ) * ((1 / 2 ^ w.k) / (1 + 1 / 2 ^ w.k)) ≤ -255

noncomputable def tapeCost (P : Prm Salt GoodDigest) (N Q : ℕ) : ℝ≥0∞ :=
  expectedValue (sampleList P.dist (ShrincsGolf.LIFETIME + N)) fun t =>
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov P covL t) - PkE.nS)) ^ Q)

theorem floor_eq : ofQ floorQ = PkE.nS := by
  rw [J4.nS_eq_div, floorQ, ofQ_pow_inv, one_div]

private theorem taylor_loss_nonneg {w : Window} (v : w.Valid) : 0 ≤ 1 - LqN w.order w.y := by
  have hb := v.hazard_nonneg
  have hy : 0 ≤ w.y := by unfold Window.y; positivity
  have hyR : (0 : ℝ) ≤ w.y := by exact_mod_cast hy
  have h := (LqN_le v.order_pos hy v.y_le).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hyR))
  exact sub_nonneg.mpr (by exact_mod_cast h)

theorem tapeRate_nonneg {w : Window} (v : w.Valid) : 0 ≤ w.tapeRate :=
  add_nonneg (by norm_num [floorQ]) (div_nonneg (taylor_loss_nonneg v) (Nat.cast_nonneg _))

theorem tapeRate_le_window {P : Prm Salt GoodDigest} {w : Window} (v : w.Valid)
    (hMF : MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess)))
    {Q : ℕ} (hlo : w.lo ≤ Q) : tapeCost P w.cap Q ≤ ofQ (Q * w.tapeRate) := by
  let mx := sampleList P.dist (ShrincsGolf.LIFETIME + w.cap)
  let M := fun t => max cE (Ycov P covL t)
  have hfloor (t) : PkE.nS ≤ M t := J4.nS_le_cE.trans (le_max_left _ _)
  have hb := v.hazard_nonneg
  have hb' := v.hazard_le
  have hB : expectedValue mx (fun t => max PkE.nS (M t)) ≤ PkE.nS + ofQ w.hazard := by
    simp only [max_eq_right (hfloor _)]
    rw [← floor_eq, ← ofQ_add (by norm_num [floorQ]) hb]
    exact hMF.trans (ofQ_mono (by unfold Window.hazard; linarith))
  have hb1 : ofQ w.hazard ≤ 1 :=
    (ofQ_mono (show w.hazard ≤ 1 by linarith)).trans_eq (by simp [ofQ])
  have hj := MatchSurv.Cost.ev_surv_le mx M J4.nS_ne_top hb1 hB Q
  have hclip (t) : MatchSurv.Cost.sT PkE.nS (M t) = 1 - (M t - PkE.nS) := by
    unfold MatchSurv.Cost.sT
    rw [max_eq_right (hfloor t)]
    rcases le_total (M t - PkE.nS) 1 with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h, tsub_self, tsub_eq_zero_of_le h]
  simp only [hclip] at hj
  have hy : 0 ≤ w.y := by unfold Window.y; positivity
  have hL := LqN_le v.order_pos hy v.y_le
  have hyR : (w.y : ℝ) = w.lo * (w.hazard : ℝ) * (1 + 2 * (w.hazard : ℝ)) := by
    unfold Window.y; push_cast; rfl
  rw [hyR] at hL
  have h0r : (0 : ℝ) ≤ w.hazard := by exact_mod_cast hb
  have h1r : (w.hazard : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hb'
  have hsurv0 : 0 ≤ 1 - (w.hazard : ℝ) := by linarith
  have hw := MatchSurv.surv_window h0r h1r v.lo_pos hlo hL
  have hl := taylor_loss_nonneg v
  have hpow : 1 - (1 - ofQ w.hazard) ^ Q ≤ ofQ (Q * ((1 - LqN w.order w.y) / w.lo)) := by
    unfold ofQ
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0r, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_sub _ (pow_nonneg hsurv0 Q)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    exact hw
  unfold tapeCost Window.tapeRate
  rw [expectedValue_add, ev_const, mul_add, ofQ_add (by unfold floorQ; positivity) (by positivity),
    ofQ_mul (Nat.cast_nonneg Q) floorQ, ofQ_nat, floor_eq, mul_comm (Q : ℝ≥0∞)]
  exact add_le_add le_rfl (hj.trans hpow)

private theorem early_scalar {w : Window} (v : w.Valid) {Q : ℕ} (hlo : w.lo ≤ Q)
    (hhi : Q ≤ w.hi) {m : ℚ} (hm : 0 ≤ m) :
    1 / 2 ^ 367 + (w.theta * (Q * saltRate + Q * saltRate * (Q * saltRate)) +
      (1 / w.theta) * m) ≤ Q * w.earlyRate m := by
  have h0 : (0 : ℚ) < w.lo := by exact_mod_cast v.lo_pos
  have hl : (w.lo : ℚ) ≤ Q := by exact_mod_cast hlo
  have hh : (Q : ℚ) ≤ w.hi := by exact_mod_cast hhi
  have ht := v.theta_pos
  have hs : 0 ≤ saltRate := by unfold saltRate; positivity
  have hconst : m / w.theta + 1 / 2 ^ 367 ≤ Q * ((m / w.theta + 1 / 2 ^ 367) / w.lo) := by
    rw [mul_div_assoc', le_div_iff₀ h0, mul_comm (Q : ℚ)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hquad := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ w.theta * (Q : ℚ) * saltRate ^ 2 by positivity)
  unfold Window.earlyRate
  rw [mul_add (Q : ℚ)]
  calc _ = w.theta * (Q * saltRate + Q * saltRate * (Q * saltRate)) + (m / w.theta + 1 / 2 ^ 367) := by ring
       _ ≤ _ := add_le_add (by linarith only [hquad]) hconst

theorem earlyRate_nonneg {w : Window} (v : w.Valid) {m : ℚ} (hm : 0 ≤ m) :
    0 ≤ w.earlyRate m := by
  have := v.theta_pos
  unfold Window.earlyRate saltRate
  positivity

theorem earlyCap_le_rate92 {w : Window} (v : w.Valid) {Q : ℕ} (hlo : w.lo ≤ Q)
    (hhi : Q ≤ w.hi) {m : ℚ} (hm : J7.m2Cap92 w.cap ≤ m) :
    J7.earlyStrongCap w.cap Q ≤ ofQ (Q * w.earlyRate m) := by
  have hX : (Q : ℚ) * saltRate ≤ w.hi * saltRate :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by unfold saltRate; positivity)
  have ht := J7.earlyTailCap_le_of_w w.cap Q w.k (by unfold saltRate; positivity) hX v.tail
  have ha := J7.earlyAmgmCap_le_of_th92 w.cap Q v.theta_pos
  have hθ := v.theta_pos
  have h0 := J7.m2Cap92_nonneg w.cap
  refine (KeyW.Security.ofQ_add_le (by positivity) (by positivity) ht ha).trans (ofQ_mono ?_)
  exact (early_scalar v hlo hhi h0).trans (by
    unfold Window.earlyRate; gcongr)

theorem earlyCap_le_rate {w : Window} (v : w.Valid) {Q : ℕ} (hlo : w.lo ≤ Q)
    (hhi : Q ≤ w.hi) {m : ℚ} (hm : J7.m2Cap w.cap ≤ m) :
    J7.earlyStrongCap w.cap Q ≤ ofQ (Q * w.earlyRate m) := by
  exact earlyCap_le_rate92 v hlo hhi ((J7.m2Cap92_le _).trans hm)

/-- Strong key with an actual early-exception probability and the key's half cost. -/
theorem strong_winJ8 {w : Window} (v : w.Valid) {S : Finset HTPos} {P : Prm Salt GoodDigest}
    (hP : S2769.Security.IsKey S P) (hS : KeyW.Sheet.Zm ≤ KeyW.wgt S)
    (A : Adv Salt Message GoodDigest) {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi)
    (hMF : MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess)))
    {m : ℚ} (hm : 0 ≤ m) (hC2 : Cov2Hyp P covL ShrincsGolf.LIFETIME w.cap (ofQ m)) :
    tapeCost P w.cap Q +
      (expectedValue (sampleList P.dist ShrincsGolf.LIFETIME) fun b =>
        expectedValue (sampleList P.dist w.cap) fun e =>
          Pr[fun s => J3.EarlyException covL b e s.core |
            run P A Q ShrincsGolf.LIFETIME (initSt b e)]) +
      Q * S2769.Security.halfCost P ≤ ofQ (Q * winRateJ8 w m) := by
  have hθ := v.theta_pos
  have hθr : (0 : ℝ) < w.theta := by exact_mod_cast hθ
  have he := J7.earlyKey_le_cap_theta hP A (hhi.trans v.hi_le) w.cap (ofQ w.theta)
    (ENNReal.ofReal_ne_zero_iff.mpr hθr) ENNReal.ofReal_ne_top hC2
  have hX : (Q : ℚ) * saltRate ≤ w.hi * saltRate :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by unfold saltRate; positivity)
  have ht := J7.earlyTailCap_le_of_w w.cap Q w.k (by unfold saltRate; positivity) hX v.tail
  have hinv : (ofQ w.theta)⁻¹ = ofQ (1 / w.theta) := by
    unfold ofQ; rw [one_div, Rat.cast_inv, ENNReal.ofReal_inv_of_pos hθr]
  rw [hinv, ← ofQ_mul hθ.le, ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity)] at he
  have hearly := he.trans ((KeyW.Security.ofQ_add_le (by positivity) (by positivity) ht le_rfl).trans
    (ofQ_mono (early_scalar v hlo hhi hm)))
  have htape := tapeRate_le_window v hMF hlo
  have hhalf := KeyW.Security.halfCost_le_half hP hS
  have hT := tapeRate_nonneg v
  have hE := earlyRate_nonneg v hm
  have hH := S2769.Security.numbers.2.1
  unfold winRateJ8
  rw [mul_add, mul_add, ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul (Nat.cast_nonneg Q) Match2769.half, ofQ_nat]
  exact add_le_add (add_le_add htape hearly) (mul_le_mul' le_rfl hhalf)

end ShrincsGolfCandidate.J9
