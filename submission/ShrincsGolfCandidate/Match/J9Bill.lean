-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J8Sec
import ShrincsGolfCandidate.S54W.Marginal9
import ShrincsGolfCandidate.Match.CodeWCovHalf

/-! A window of the stride game. The coverage proofs supply the
strong maximum estimates for H through O. Prefix monotonicity lets G
use H’s estimate. The M estimate covers weak keys in G and H by thinning.
From I onward the budget pays for all keys below the strong cutoff.
The same cap is used for both tapes at a shared endpoint. -/
namespace ShrincsGolfCandidate.J9.Stride91
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769 S2769.Red
open S2769.SaltCore (Salt)
open S2769.Security (Q_MIN)
open PkJ (RowFailLaw rowAlive)
open S2795.Security (ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono ofQ_pow_inv twoTier_avg)
open KeyW.Security (LqN LqN_le)
open S54 (saltRate ReferenceKey)
open J7 (saltRate_pos)
open scoped ENNReal
local notation "cE" => PkE.circuitCharge
local notation "covL" => J3.rowCovered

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

def Window.earlyRate (w : Window) (m : ℚ) : ℚ :=
  w.theta * (saltRate + w.hi * saltRate ^ 2) + (m / w.theta + 1 / 2 ^ 367) / w.lo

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
  have hs := saltRate_pos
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
  have hs := saltRate_pos
  unfold Window.earlyRate
  positivity

theorem earlyCap_le_rate92 {w : Window} (v : w.Valid) {Q : ℕ} (hlo : w.lo ≤ Q)
    (hhi : Q ≤ w.hi) {m : ℚ} (hm : J7.m2Cap92 w.cap ≤ m) :
    J7.earlyStrongCap w.cap Q ≤ ofQ (Q * w.earlyRate m) := by
  have hs := saltRate_pos
  have hX : (Q : ℚ) * saltRate ≤ w.hi * saltRate :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
  have ht := J7.earlyTailCap_le_of_w w.cap Q w.k (by positivity) hX v.tail
  have ha := J7.earlyAmgmCap_le_of_th92 w.cap Q v.theta_pos
  have hθ := v.theta_pos
  have h0 := J7.m2Cap92_nonneg w.cap
  refine (KeyW.Security.ofQ_add_le (by positivity) (by positivity) ht ha).trans (ofQ_mono ?_)
  exact (early_scalar v hlo hhi h0).trans (by
    unfold Window.earlyRate; gcongr)

def Window.Strong (w : Window) : Prop :=
  ∀ {S P}, ReferenceKey S P → Match2769.Zm ≤ wgt S →
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess))

structure Window.MaxFacts (w : Window) : Prop where
  strong : ∀ {S P}, ReferenceKey S P → Match2769.Zm ≤ wgt S →
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess))
  weak : ∀ {S P}, ReferenceKey S P → Match2769.Zw ≤ wgt S →
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (3 * Match2769.c))

/-- The weak-key max-form estimate used by the full-cap bound also bounds the additive
envelope of J8. Window tables supply this estimate at their own tape length. -/
theorem weak_winJ8 {w : Window} {P : Prm Salt GoodDigest}
    (hMF : MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (3 * Match2769.c)))
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) (Q : ℕ) :
    tapeCost P w.cap Q ≤ 5 * ofQ (Q * w.tapeRate) := by
  refine (expectedValue_mono _ (fun t => J8.j8_term_le_additive (Ycov P covL t) Q)).trans ?_
  rw [ev_const_mul]
  have h := mul_le_mul' (le_refl (Q : ℝ≥0∞)) (hMF.trans (ofQ_mono hw))
  rw [ofQ_mul (by norm_num : (0 : ℚ) ≤ 5)] at h
  rw [ofQ_mul (Nat.cast_nonneg Q), ofQ_nat]
  simpa only [show ofQ 5 = 5 by norm_num [ofQ], mul_left_comm] using h

private theorem tapeCost_le_two (P : Prm Salt GoodDigest) (N Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    tapeCost P N Q ≤ 2 := by
  have hn : PkE.nS * (Q : ℝ≥0∞) ≤ 1 := by
    rw [J4.nS_eq_div, one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hQ.trans (by decide : 2 ^ 127 ≤ 2 ^ 128)
  refine (expectedValue_mono _ fun t => add_le_add hn
    (tsub_le_self (a := (1 : ℝ≥0∞)) (b := (1 - (max cE (Ycov P covL t) - PkE.nS)) ^ Q))).trans ?_
  rw [ev_const]; norm_num

theorem averageTape {w : Window} (v : w.Valid) (f : w.MaxFacts)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi)
    {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params)
    (hF : RowFailLaw σ fails) (hk : ∀ a, ReferenceKey (rowAlive (fails a)) (P a)) :
    (expectedValue σ fun a => tapeCost (P a) w.cap Q) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (Q * w.tapeRate) + 2 * ofQ (1 / 2 ^ 160) := by
  obtain ⟨hs, hl⟩ := KeyW.Security.alive_tail σ fails hF
  exact twoTier_avg σ (fun x => tapeCost (P x) w.cap Q)
    (fun x => wgt (rowAlive (fails x)))
    (fun x h => tapeRate_le_window v (f.strong (hk x) h) hlo)
    (fun x h => weak_winJ8 (f.weak (hk x) h) hw Q)
    (fun x => tapeCost_le_two (P x) _ _ (hhi.trans v.hi_le)) hs hl

def tier : ℚ := 1 + 5 * (1 / 2 ^ 24)
def halfRate : ℚ := Match2769.half + 1 / 2 ^ 24 * (3 / 2 * Match2769.c)
def residual : ℚ := 3 * (1 / 2 ^ 160) + 1 / 2 ^ 366 + 33 / 10 / 2 ^ 130
def bias : ℚ := 1 + 1 / 2 ^ 80

def Window.rateWith (w : Window) (early : ℚ) : ℚ :=
  tier * (w.tapeRate + early) + halfRate + 1 / 2 ^ 171

def Window.slope (w : Window) : ℚ := w.rateWith (w.earlyRate (J7.m2Cap92 w.cap))

/-- Fixed charges are amortized at the lower endpoint of the same window. -/
def Window.Pays (w : Window) (early : ℚ) : Prop :=
  bias * (w.rateWith early + residual / w.lo) + floorQ / w.lo ≤ 1 / 2 ^ 127

def Window.Closes (w : Window) : Prop :=
  bias * (w.slope + residual / w.lo) + floorQ / w.lo ≤ 1 / 2 ^ 127

private theorem close_scalar {w : Window} {early : ℚ} (v : w.Valid) (hc : w.Pays early) {Q : ℕ}
    (hlo : w.lo ≤ Q) :
    bias * (Q * (w.rateWith early) + residual) + floorQ ≤ Q * (1 / 2 ^ 127) := by
  have h0 : (0 : ℚ) < w.lo := by exact_mod_cast v.lo_pos
  have hl : (w.lo : ℚ) ≤ Q := by exact_mod_cast hlo
  have amort (a : ℚ) (ha : 0 ≤ a) : a ≤ Q * (a / w.lo) := by
    rw [mul_div_assoc', le_div_iff₀ h0, mul_comm]; exact mul_le_mul_of_nonneg_right hl ha
  have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg Q)
  calc _ ≤ bias * (Q * (w.rateWith early) + Q * (residual / w.lo)) + Q * (floorQ / w.lo) := by
              gcongr <;> first | exact amort _ (by norm_num [residual, floorQ]) | norm_num [bias]
       _ = Q * (bias * ((w.rateWith early) + residual / w.lo) + floorQ / w.lo) := by ring
       _ ≤ _ := h

private theorem close_joint {w : Window} (v : w.Valid)
    {r : ℚ} (hE : 0 ≤ r) (hc : w.Pays r) {Q : ℕ} (hlo : w.lo ≤ Q)
    {cost : ℝ≥0∞}
    (bound : cost ≤ (1 + 5 * ofQ (1 / 2^24)) * (ofQ (Q * w.tapeRate) + ofQ (Q * r)) +
      3 * ofQ (1 / 2^160)) :
    S2795.Red.BIAS *
      (cost +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366)) + (Q : ℝ≥0∞) * ofQ (1 / 2 ^ 171) + ofQ (33 / 10 / 2 ^ 130)) +
      ofQ floorQ ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  have hT := tapeRate_nonneg v
  have hhalf : 0 ≤ Match2769.half := by decide +kernel
  have hC : 0 ≤ Match2769.c := by decide +kernel
  have hp : (0 : ℚ) ≤ 1 / 2 ^ 24 := by positivity
  have htier : 0 ≤ tier := by unfold tier; positivity
  have hh : 0 ≤ halfRate := by unfold halfRate; positivity
  have hs : 0 ≤ w.rateWith r := by unfold Window.rateWith; positivity
  have hr : 0 ≤ residual := by unfold residual; positivity
  have hb : 0 ≤ bias := by unfold bias; positivity
  have h := ofQ_mono (close_scalar v hc hlo)
  rw [ofQ_add (by positivity) (by norm_num [floorQ]), ofQ_mul hb, ofQ_add (by positivity) hr,
    ofQ_mul (Nat.cast_nonneg Q), ofQ_nat, ofQ_mul (Nat.cast_nonneg Q), ofQ_nat,
    ofQ_pow_inv, ← div_eq_mul_inv] at h
  refine le_trans ?_ h
  have h1 : ofQ (1 : ℚ) = 1 := by simp [ofQ]
  have h2 : ofQ (3 : ℚ) = 3 := by norm_num [ofQ]
  have h5 : ofQ (5 : ℚ) = 5 := by norm_num [ofQ]
  have ht : ofQ tier = 1 + 5 * ofQ (1 / 2 ^ 24) := by
    rw [tier, ofQ_add (by norm_num) (by positivity), ofQ_mul (by norm_num), h1, h5]
  have hbi : S2795.Red.BIAS = ofQ bias := by
    rw [bias, ofQ_add (by norm_num) (by positivity), h1]; rfl
  rw [hbi]
  refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
  refine (add_le_add (add_le_add (add_le_add bound le_rfl) le_rfl) le_rfl).trans_eq ?_
  rw [Window.rateWith, ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) hh, ofQ_mul htier, ofQ_add hT hE, ht,
    halfRate, ofQ_add hhalf (by positivity), ofQ_mul hp,
    residual, ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul (by norm_num : (0 : ℚ) ≤ 3), h2,
    ofQ_mul (Nat.cast_nonneg Q), ofQ_mul (Nat.cast_nonneg Q), ofQ_nat]
  ring

private theorem close_rate {w : Window} (v : w.Valid) (f : w.MaxFacts)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) {r : ℚ} (hE : 0 ≤ r) (hc : w.Pays r)
    {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi)
    {price : ℝ≥0∞} (hea : price ≤ ofQ (Q * r))
    {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params)
    (hF : RowFailLaw σ fails) (hk : ∀ a, ReferenceKey (rowAlive (fails a)) (P a)) :
    S2795.Red.BIAS *
      ((expectedValue σ fun a => tapeCost (P a) w.cap Q) +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * price + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366)) + (Q : ℝ≥0∞) * ofQ (1 / 2 ^ 171) + ofQ (33 / 10 / 2 ^ 130)) +
      ofQ floorQ ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  refine close_joint v hE hc hlo ?_
  have hav := averageTape v f hw hlo hhi σ fails P hF hk
  refine (add_le_add hav (add_le_add (mul_le_mul' le_rfl hea) le_rfl)).trans_eq ?_
  ring

theorem close_window {w : Window} (v : w.Valid) (f : w.MaxFacts)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) (hc : w.Closes)
    {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi)
    {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params)
    (hF : RowFailLaw σ fails) (hk : ∀ a, ReferenceKey (rowAlive (fails a)) (P a)) :
    S2795.Red.BIAS *
      ((expectedValue σ fun a => tapeCost (P a) w.cap Q) +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * J7.earlyStrongCap w.cap Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366)) + (Q : ℝ≥0∞) * ofQ (1 / 2 ^ 171) + ofQ (33 / 10 / 2 ^ 130)) +
      ofQ floorQ ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  close_rate v f hw (earlyRate_nonneg v (J7.m2Cap92_nonneg w.cap)) hc hlo hhi
    (earlyCap_le_rate92 v hlo hhi le_rfl) σ fails P hF hk

/-- The first interval containing the budget supplies the cap. -/
def capOf : List Window → ℕ → ℕ
  | [], _ => 0
  | w :: ws, Q => if w.lo ≤ Q ∧ Q ≤ w.hi then w.cap else capOf ws Q

theorem selected_window (ws : List Window) (Q : ℕ)
    (h : ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi) :
    ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi ∧ capOf ws Q = w.cap := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    by_cases hw : w.lo ≤ Q ∧ Q ≤ w.hi
    · exact ⟨w, List.mem_cons_self, hw.1, hw.2, if_pos hw⟩
    · obtain ⟨u, hu, hQ⟩ := h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hw hQ).elim
      obtain ⟨a, ha, hl, hh, he⟩ := ih ⟨u, hu, hQ⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hl, hh, (if_neg hw).trans he⟩

theorem winBillJ8_of_window_facts (ws : List Window)
    (cover : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 → ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi)
    (rows : ∀ w ∈ ws, w.Valid ∧ w.MaxFacts ∧ 3 * Match2769.c ≤ 5 * w.tapeRate ∧ w.Closes) :
    J8.WinBillJ8 (capOf ws) := by
  apply J8.winBillJ8_of_tape
  intro Q hl hh α σ fails P hF hk
  obtain ⟨w, hw, h1, h2, hc⟩ := selected_window ws Q (cover Q hl hh)
  obtain ⟨v, f, weak, close⟩ := rows w hw
  rw [hc]
  exact close_window v f weak close h1 h2 σ fails P hF hk

section
variable (ws : List Window)
  (cover : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2 ^ 127 → ∃ w ∈ ws, w.lo ≤ Q ∧ Q ≤ w.hi)
  (moments : ∀ w ∈ ws, J7.Moments w.cap)
include cover moments

theorem selected_moments (Q : ℕ) (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) :
    J7.Moments (capOf ws Q) := by
  obtain ⟨w, hw, _, _, h⟩ := selected_window ws Q (cover Q hl hh)
  rw [h]
  exact moments w hw

variable (half : J4.HalfFacts)
  (rows : ∀ w ∈ ws, w.Valid ∧ w.MaxFacts ∧ 3 * Match2769.c ≤ 5 * w.tapeRate ∧ w.Closes)
include half rows

theorem strideWindows : StrideWindows (capOf ws) :=
  J8.strideWindows half (selected_moments ws cover moments)
    (winBillJ8_of_window_facts ws cover rows)

end

/-! ### Frozen G–O intervals

Excess is in trillionths of a unit of 2⁻¹²⁷. The inequalities below
certify the scalar budget only. The coverage hypothesis supplies the
max-form estimates on the actual owner-specific law. -/
private def row (lo hi cap k ticks num exp : ℕ) : Window :=
  ⟨lo, hi, cap, k, 6, ticks / (2^127 * 10^12 : ℚ), num / (2^exp : ℚ)⟩

def rowG := row 761376 2030738984965797987745792 1024 1 51259254097 961548 68
def rowH := row 2030738984965797987745792 1511675092295171436849454605502775296 611382492 11 51671929928 808563 113
def rowI := row 1511675092295171436849454605502775296 5087704784435788823099216813392658432 2056437386 11 52665989212 571740 133
def rowJ := row 5087704784435788823099216813392658432 13199862922560305381728447740929638400 5333738689 12 55022306742 808563 135
def rowK := row 13199862922560305381728447740929638400 30068095720207894337109538406817333248 12148001999 13 60423650089 679917 136
def rowL := row 30068095720207894337109538406817333248 57591347666986463821679986498496102400 23265933138 13 71011577973 679917 137
def rowM := row 57591347666986463821679986498496102400 96860981670382401459859238325906833408 39128479546 14 91442842557 881744 138
def rowN := row 96860981670382401459859238325906833408 136986398570756729320912553317519851520 55336026449 14 122210769317 741455 138
def rowO := row 136986398570756729320912553317519851520 170141183460469231731687303715884105728 71761947897 5 168821259806 679917 138

def windows := [rowG, rowH, rowI, rowJ, rowK, rowL, rowM, rowN, rowO]

theorem windows_cover (Q : ℕ) (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) :
    ∃ w ∈ windows, w.lo ≤ Q ∧ Q ≤ w.hi := by
  by_cases hG : Q ≤ rowG.hi
  · exact ⟨rowG, by simp [windows], hl, hG⟩
  by_cases hH : Q ≤ rowH.hi
  · exact ⟨rowH, by simp [windows], Nat.le_of_not_ge hG, hH⟩
  by_cases hI : Q ≤ rowI.hi
  · exact ⟨rowI, by simp [windows], Nat.le_of_not_ge hH, hI⟩
  by_cases hJ : Q ≤ rowJ.hi
  · exact ⟨rowJ, by simp [windows], Nat.le_of_not_ge hI, hJ⟩
  by_cases hK : Q ≤ rowK.hi
  · exact ⟨rowK, by simp [windows], Nat.le_of_not_ge hJ, hK⟩
  by_cases hL : Q ≤ rowL.hi
  · exact ⟨rowL, by simp [windows], Nat.le_of_not_ge hK, hL⟩
  by_cases hM : Q ≤ rowM.hi
  · exact ⟨rowM, by simp [windows], Nat.le_of_not_ge hL, hM⟩
  by_cases hN : Q ≤ rowN.hi
  · exact ⟨rowN, by simp [windows], Nat.le_of_not_ge hM, hN⟩
  exact ⟨rowO, by simp [windows], Nat.le_of_not_ge hN, hh⟩

structure Scalar (w : Window) : Prop extends w.Valid where
  weak : 3 * Match2769.c ≤ 5 * w.tapeRate
  close : w.Closes

theorem scalarG : Scalar rowG := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarH : Scalar rowH := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarI : Scalar rowI := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarJ : Scalar rowJ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarK : Scalar rowK := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarL : Scalar rowL := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarM : Scalar rowM := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarN : Scalar rowN := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalarO : Scalar rowO := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Closes; decide +kernel) | decide +kernel

theorem scalars (w : Window) (hw : w ∈ windows) : Scalar w := by
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [scalarG, scalarH, scalarI, scalarJ, scalarK, scalarL, scalarM, scalarN, scalarO]

def Coverage : Prop :=
  ∀ w ∈ windows, w.MaxFacts ∧ J7.Moments w.cap

/-! ### Coverage from the owner-specific position law

The direct term and the firewall gap use the same choices at each position.
Their sum is the exact coverage density. Squaring the sum retains the cross
term even when two openings share an owner. -/
namespace Routes
open CodeW (Choice)
open CodeW.Route (covered coveredD)
open CodeW.Cen (lst mC_ofQ qone qzero)
open KeyW.Cen (rr chs histAt_eq law)
open scoped Classical
noncomputable section

def gap (U : ℕ) (H : Set Choice) : ℚ :=
  CodeW.umean Choice fun g => if covered U H g ∧ ¬ coveredD U H g then 1 else 0

def mass (f : ℕ → Set Choice → ℚ) (S : Finset HTPos) (t : List GoodDigest) : ℝ≥0∞ :=
  ∑ p, rr S p * ofQ (f p.U (lst (chs p t)))

def direct := mass CodeW.Route.covDir
def indirect := mass gap

variable {S : Finset HTPos} {P : J4.Params}

private theorem draw (hk : ReferenceKey S P) (hs : 0 < wgt S) (t : List GoodDigest)
    (F : ℕ → Set Choice → Choice → Prop) [∀ U H g, Decidable (F U H g)] :
    (expectedValue P.dist fun g => ind (F g.pos.U (Bind2.signedAt t g.pos) g.ch)) =
      mass (fun U H => CodeW.umean Choice fun c => if F U H c then 1 else 0) S t := by
  refine ((law hk hs).draw fun p c => ind (F p.U (KeyW.Security.histAt t p) c)).trans
    (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (rr S p * ·) ?_
  rw [← histAt_eq]
  refine Eq.trans ?_ (mC_ofQ (fun c => if F p.U (KeyW.Security.histAt t p) c then 1 else 0)
    (fun c => by split_ifs <;> norm_num))
  refine congrArg S2795.Cen.mC ?_
  funext c
  unfold ind
  by_cases h : F p.U (KeyW.Security.histAt t p) c
  · rw [if_pos h, if_pos h, qone]
  · rw [if_neg h, if_neg h, qzero]

theorem cov_split (hk : ReferenceKey S P) (hs : 0 < wgt S) (t : List GoodDigest) :
    cov P covL t = direct S t + indirect S t := by
  refine Eq.trans ?_ (congrArg₂ (· + ·) (draw hk hs t coveredD)
    (draw hk hs t (fun U H g => covered U H g ∧ ¬ coveredD U H g)))
  rw [← expectedValue_add]
  unfold cov
  congr 1
  funext g
  unfold J3.rowCovered
  by_cases hd : coveredD g.pos.U (Bind2.signedAt t g.pos) g.ch
  · rw [ind_of (CodeW.Route.covered_of_direct hd), ind_of hd,
      ind_of_not (fun h => h.2 hd), add_zero]
  · rw [ind_of_not hd, zero_add, and_iff_left hd]

theorem charge_le (hk : ReferenceKey S P) (hs : 0 < wgt S) (t : List GoodDigest) :
    Ycov P covL t ≤ ofQ Match2769.acc * (direct S t + indirect S t) := by
  have he : Ycov P covL t = P.accProb * cov P covL t := by
    unfold Ycov cov Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  rw [he, cov_split hk hs]
  apply mul_le_mul' _ le_rfl
  have h := CodeW.Cen.acc_le (Fintype.card Choice) HMSG_MULT
    ((KeyW.Cen.wgt_le S).trans KeyW.Sheet.sheet_params.1.le)
  rw [KeyW.Sheet.sheet_acc, ← CodeW.card_choice]
  exact hk.acc.le.trans h

def tape (P : J4.Params) (n : ℕ) := sampleList P.dist (ShrincsGolf.LIFETIME + n)

def Strong (w : Window) : Prop :=
  ∀ {S P}, ReferenceKey S P → Match2769.Zm ≤ wgt S →
    (expectedValue (tape P w.cap) fun t => max cE (ofQ Match2769.acc * direct S t)) +
      ofQ Match2769.acc * expectedValue (tape P w.cap) (indirect S) ≤
        ofQ (Match2769.c + w.excess)

def Weak : Prop :=
  ∀ {S P}, ReferenceKey S P → Match2769.Zw ≤ wgt S →
    cE + ofQ Match2769.acc * (expectedValue (tape P rowO.cap) (direct S) +
      expectedValue (tape P rowO.cap) (indirect S)) ≤ ofQ (3 * Match2769.c)

def Second (n weight : ℕ) (bound : ℚ) : Prop :=
  ∀ {S P}, ReferenceKey S P → weight ≤ wgt S →
    (expectedValue (tape P n) fun t => (direct S t + indirect S t) ^ 2) ≤ ofQ bound

theorem strong_max {w : Window} (h : Strong w) (hk : ReferenceKey S P)
    (hs : Match2769.Zm ≤ wgt S) :
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess)) := by
  refine le_trans ?_ (h hk hs)
  rw [← ev_const_mul, ← expectedValue_add]
  refine expectedValue_mono _ fun t => max_le ((le_max_left _ _).trans le_self_add) ?_
  refine (charge_le hk ((by decide : 0 < Match2769.Zm).trans_le hs) t).trans ?_
  rw [mul_add]
  exact add_le_add (le_max_right _ _) le_rfl

theorem weak_max (h : Weak) {n : ℕ} (hn : n ≤ rowO.cap) (hk : ReferenceKey S P)
    (hs : Match2769.Zw ≤ wgt S) :
    MaxFormHyp P covL ShrincsGolf.LIFETIME n cE (ofQ (3 * Match2769.c)) := by
  have hp := (by decide : 0 < Match2769.Zw).trans_le hs
  have len : ShrincsGolf.LIFETIME + rowO.cap = (ShrincsGolf.LIFETIME + n) + (rowO.cap - n) := by omega
  refine le_trans ?_ (h hk hs)
  conv_rhs => rw [← expectedValue_add, ← ev_const_mul, ← ev_const (tape P rowO.cap) cE,
    ← expectedValue_add]
  unfold tape
  rw [len, ← ev_cat P (ShrincsGolf.LIFETIME + n) (rowO.cap - n)]
  refine expectedValue_mono _ fun t => ?_
  rw [← ev_const (sampleList P.dist (rowO.cap - n)) (max cE (Ycov P covL t))]
  refine expectedValue_mono _ fun u => max_le le_self_add (le_trans ?_ le_add_self)
  refine le_trans ?_ (charge_le hk hp (t ++ u))
  unfold Ycov
  refine expectedValue_mono _ fun b => ?_
  split
  · exact J7.cov_mono P covL J3.rowCovered_mono fun _ hy => List.mem_append_left u hy
  · exact le_rfl

theorem Second.moment {a b weight : ℕ} {bound : ℚ} {k : ℝ≥0∞}
    (h : Second b weight bound) (hp : 0 < weight) (hab : a ≤ b)
    (hm : ofQ bound ≤ k * ofQ (J7.m2Cap92 a)) : J7.Moment a weight k := by
  apply J7.moment_of_reference
  intro S P hk hs
  refine (J7.cov2Hyp_mono P covL J3.rowCovered_mono hab ?_).trans hm
  unfold Cov2Hyp
  simp only [cov_split hk (hp.trans_le hs)]
  exact h hk hs

/-- Only one weak-key tape is needed. Its moment must meet five times
the smallest strong bound. G can also use H's strong moment. -/
structure Bounds : Prop where
  strong : ∀ w ∈ windows, Strong w
  weak : Weak
  strongSecond : ∀ w ∈ windows, rowH.cap ≤ w.cap →
    Second w.cap Match2769.Zm (J7.m2Cap92 w.cap)
  weakSecond : Second rowO.cap Match2769.Zw (5 * J7.m2Cap92 rowG.cap)

private theorem caps (w : Window) (hw : w ∈ windows) :
    w.cap ≤ rowO.cap ∧ J7.m2Cap92 rowG.cap ≤ J7.m2Cap92 w.cap ∧
      (w = rowG ∨ rowH.cap ≤ w.cap) := by
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, le_rfl, .inl rfl⟩
  all_goals exact ⟨by decide, by decide +kernel, .inr (by decide)⟩

theorem Bounds.coverage (h : Bounds) : Coverage := by
  intro w hw
  obtain ⟨ho, hm, hg⟩ := caps w hw
  refine ⟨⟨strong_max (h.strong w hw), weak_max h.weak ho⟩, ?_, ?_⟩
  · rcases hg with rfl | hh
    · exact Second.moment (h.strongSecond rowH (by simp [windows]) le_rfl) (by decide)
        (by decide) (by rw [one_mul]; exact le_rfl)
    · exact Second.moment (h.strongSecond w hw hh) (by decide) le_rfl (by rw [one_mul])
  · apply Second.moment h.weakSecond (by decide) ho
    rw [ofQ_mul (by norm_num : (0 : ℚ) ≤ 5), show ofQ 5 = 5 by norm_num [ofQ]]
    exact mul_le_mul' le_rfl (ofQ_mono hm)

/-! ### Charging the two coverage events together

Only direct coverage at loads up to 28 uses clipping. For larger loads,
bound the sum of direct and indirect coverage by the first state of the
firewall recurrence. At lower loads remove the actual direct mean before
rounding. The two states start at one after a route-specific cutoff. -/
namespace Joint
open CodeW.Fire (b0 b1 b2 b c0 c2 f4b)

def unit (z : ℕ) : ℚ := z / 2^200
def up (z : ℚ) : ℕ := min (2^200) ⌈z * 2^200⌉₊

theorem up_le {x z : ℚ} (h : x ≤ z) (h1 : x ≤ 1) : x ≤ unit (up z) := by
  unfold unit up
  rw [Nat.cast_min, ← min_div_div_right (by positivity)]
  refine le_min ?_ (h.trans ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)))
  exact h1.trans_eq (by decide +kernel)

def fresh (q : ℕ) := 14 * (8 * b2 q * (512 * 16 * 128))

structure Bill where
  first : ℕ
  later : ℕ
  due : ℕ

def step (k q : ℕ) (m : ℚ) (s : Bill) : Bill :=
  let d := c2 q (b q) * unit s.later + 77 * f4b q
  let e := d + c0 (4+k) q (b0 q) (b1 q) * unit s.first +
    fresh q * unit s.later + 29 * f4b q
  ⟨up (m + e), up (m + d), up (if q ≤ 28 then e else m + e)⟩

/-- Check the charge at each load in one descending pass. The state
contains only the rounded upper bounds used by the next step. -/
def check (k : ℕ) (mean : ℕ → ℚ) (cost : ℕ → ℕ) : ℕ → Bill → Bool
  | 0, _ => true
  | n+1, s =>
    let t := step k (n+1) (mean (n+1)) s
    Nat.ble t.due (cost (n+1)) && check k mean cost n t

def initial : Bill := ⟨2^200, 2^200, 2^200⟩

/-- At small loads the direct term has already been paid for. -/
def due (q : ℕ) (gap direct : ℚ) := if q ≤ 28 then gap else gap + direct

variable {k : ℕ} {mean x y gap direct : ℕ → ℚ}

/-- The two inequalities are used on the same book and target. No
independence between the indirect and direct events is required. -/
structure Law (k : ℕ) (x y gap direct : ℕ → ℚ) : Prop where
  x_one : ∀ q, x q ≤ 1
  y_one : ∀ q, y q ≤ 1
  nn : ∀ q, 0 ≤ direct q
  cover : ∀ q, gap q + direct q ≤ x q
  first : ∀ q < 104, x q ≤ y q + c0 (4+k) q (b0 q) (b1 q) * x (q+1) +
    fresh q * y (q+1) + 29 * f4b q
  later : ∀ q < 104, y q ≤ direct q + c2 q (b q) * y (q+1) + 77 * f4b q

theorem Law.due_le_one (h : Law k x y gap direct) (q : ℕ) :
    due q (gap q) (direct q) ≤ 1 := by
  refine le_trans ?_ ((h.cover q).trans (h.x_one q))
  unfold due
  split
  · exact le_add_of_nonneg_right (h.nn q)
  · exact le_rfl

theorem Law.step_le (h : Law k x y gap direct) {q : ℕ} (hq : q < 104)
    {m : ℚ} (hm : direct q ≤ m) {s : Bill}
    (hx : x (q+1) ≤ unit s.first) (hy : y (q+1) ≤ unit s.later) :
    let t := step k q m s
    x q ≤ unit t.first ∧ y q ≤ unit t.later ∧ due q (gap q) (direct q) ≤ unit t.due := by
  have tags := CodeW.Fire.prOk hq
  have a := mul_le_mul_of_nonneg_left hx (CodeW.Fire.c0_nonneg tags (4+k))
  have b' := mul_le_mul_of_nonneg_left hy (CodeW.Fire.c2_nonneg tags)
  have c := mul_le_mul_of_nonneg_left hy
    (show 0 ≤ fresh q by have := tags.pos.2.2.1; unfold fresh; positivity)
  have e := h.first q hq
  have f := h.later q hq
  simp only [step]
  refine ⟨up_le ?_ (h.x_one _), up_le ?_ (h.y_one _), up_le ?_ (h.due_le_one q)⟩
  · linarith only [a,b',c,hm,e,f]
  · linarith only [b',hm,f]
  · unfold due
    split <;> linarith only [a,b',c,hm,e,f,h.cover q]

variable {cost : ℕ → ℕ}

private theorem Law.descend (h : Law k x y gap direct) {q n : ℕ} (hn : n < 104)
    (hm : ∀ j, 1 ≤ j → j ≤ n → direct j ≤ mean j)
    {s : Bill} (hx : x (n+1) ≤ unit s.first) (hy : y (n+1) ≤ unit s.later)
    (ok : check k mean cost n s = true) (hq : 1 ≤ q) (hi : q ≤ n) :
    due q (gap q) (direct q) ≤ unit (cost q) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at ok
    obtain ⟨a,b,c⟩ := h.step_le hn (hm _ (by omega) le_rfl) hx hy
    rcases hi.eq_or_lt with rfl | lt
    · refine c.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true ok.1)
    exact ih (by omega) (fun j hj hj' => hm j hj (by omega)) a b ok.2 (by omega)

/-- No mean estimate is needed beyond the last certified load. -/
theorem Law.price_le (h : Law k x y gap direct) {last : ℕ} (hl : last < 104)
    (hm : ∀ j, 1 ≤ j → j ≤ last → direct j ≤ mean j)
    (ok : check k mean cost last initial = true) {q : ℕ} (hq : 1 ≤ q) :
    due q (gap q) (direct q) ≤ unit (if q ≤ last then cost q else 2^200) := by
  have one : unit (2^200) = 1 := by decide +kernel
  split
  · rename_i hi
    exact h.descend hl hm ((h.x_one _).trans_eq one.symm)
      ((h.y_one _).trans_eq one.symm) ok hq hi
  · rw [one]
    exact h.due_le_one q

open CodeW (avgSig umean umean_add umean_nonneg)
open CodeW.Cen (lst_ofFn)
open CodeW.Route (covDir)

/-- The price cutoff bounds an average. On individual tapes retain the
actual list up to load 128 and handle longer lists via overflow. -/
def remainder (U : ℕ) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then due l.length (Routes.gap U (lst l)) (covDir U (lst l)) else 0

private theorem positive (U : ℕ) (H : Set Choice) :
    0 ≤ Routes.gap U H ∧ 0 ≤ covDir U H := by
  constructor <;> apply umean_nonneg <;> intro t <;> split_ifs <;> norm_num

theorem remainder_nn (U : ℕ) (l : List Choice) : 0 ≤ remainder U l := by
  obtain ⟨a,b⟩ := positive U (lst l)
  unfold remainder due
  split_ifs <;> first | exact a | exact add_nonneg a b | exact le_rfl

theorem remainder_mean (U q : ℕ) (hq : q ≤ 128) :
    umean (Fin q → Choice) (fun f => remainder U (List.ofFn f)) =
      due q (avgSig q (Routes.gap U)) (avgSig q (covDir U)) := by
  simp only [remainder, List.length_ofFn, if_pos hq, lst_ofFn, due, avgSig]
  split <;> simp only [umean_add]

theorem remainder_split (U : ℕ) (l : List Choice) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (low : l.length ≤ 28 → covDir U (lst l) = a + b) :
    ofQ (covDir U (lst l)) + ofQ (Routes.gap U (lst l)) ≤
      ofQ a + (ofQ b + (ofQ (remainder U l) + if 129 ≤ l.length then 1 else 0)) := by
  obtain ⟨g,d⟩ := positive U (lst l)
  by_cases small : l.length ≤ 28
  · rw [remainder, if_pos (by omega : l.length ≤ 128), due, if_pos small,
      low small, ofQ_add ha hb, add_assoc]
    gcongr
    exact le_self_add
  refine le_trans ?_ (le_add_self.trans le_add_self)
  rw [add_comm, ← ofQ_add g d]
  by_cases medium : l.length ≤ 128
  · rw [remainder, if_pos medium, due, if_neg small]
    exact le_self_add
  rw [if_pos (by omega : 129 ≤ l.length)]
  refine le_trans ?_ le_add_self
  rw [← qone]
  apply ofQ_mono
  unfold Routes.gap covDir
  rw [← umean_add]
  refine le_trans ?_ (CodeW.umean_const Choice (1 : ℚ)).le
  apply CodeW.umean_mono
  intro t
  split_ifs <;> first | tauto | norm_num

end Joint

end
end Routes

/-- For the installed row the maximum estimates alone suffice. The second
moment numbers still set the scalar allowances in the frozen bill. -/
def MaxCoverage : Prop := ∀ w ∈ windows, w.MaxFacts

theorem max_of_routes (strong : ∀ w ∈ windows, Routes.Strong w)
    (weak : Routes.Weak) : MaxCoverage :=
  fun w hw => ⟨Routes.strong_max (strong w hw), Routes.weak_max weak (Routes.caps w hw).1⟩

private theorem early_floor (w : Window) (hw : w ∈ windows) :
    1 / 2^168 ≤ J7.m2Cap92 w.cap :=
  le_trans (by decide +kernel : 1 / 2^168 ≤ J7.m2Cap92 rowG.cap) (Routes.caps w hw).2.1

theorem Window.MaxFacts.early {w : Window} (h : w.MaxFacts) (hw : w ∈ windows)
    {Q : ℕ} (lo : w.lo ≤ Q) (hi : Q ≤ w.hi) : J7.UniformEarly w.cap Q := by
  have v := scalars w hw
  intro S P hp hs A
  exact J7.uniform_of_linear (v.lo_pos.trans_le lo)
    (hi.trans v.hi_le) (early_floor w hw) h.weak hp hs A

theorem MaxCoverage.winBill (h : MaxCoverage) : J8.WinBillJ8 (capOf windows) := by
  apply winBillJ8_of_window_facts windows windows_cover
  intro w hw
  have v := scalars w hw
  exact ⟨v.toValid, h w hw, v.weak, v.close⟩

private theorem early_at {w : Window} (v : w.Valid) {Q : ℕ} (lo : w.lo ≤ Q) (hi : Q ≤ w.hi)
    (e : S54.Env) (A : S54.Observer) (hs : Match2769.Zw ≤ wgt (rowAlive e.fails))
    (h : MaxFormHyp (S54.coverageParams e.P) covL ShrincsGolf.LIFETIME w.cap cE
      (ofQ (3 * Match2769.c))) :
    S54.earlyMean Q w.cap e A ≤ ofQ (Q * (1 / 2^189)) := by
  have hp := v.lo_pos.trans_le lo
  have ht := J7.earlyTailCap_le_of_w w.cap Q w.k (X := w.hi * saltRate)
    (mul_nonneg (Nat.cast_nonneg _) saltRate_pos.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) saltRate_pos.le) v.tail
  have charge : J7.earlyTailCap w.cap Q + ofQ (Q * (1 / 2^190)) ≤ ofQ (Q * (1 / 2^189)) := by
    refine (add_le_add ht le_rfl).trans ?_
    rw [← ofQ_add (by positivity) (mul_nonneg (Nat.cast_nonneg Q) (by positivity))]
    apply ofQ_mono
    have q : (1 : ℚ) ≤ Q := by exact_mod_cast hp
    refine (add_le_add (le_mul_of_one_le_left (by positivity) q) le_rfl).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by decide +kernel) (Nat.cast_nonneg _)
  exact (J7.earlyKey_le_linear e.key hs A hp (hi.trans v.hi_le) h).trans charge

/-- Average early hits directly on the actual environments. At keys below
the weak cutoff charge probability one just once, independently of the observer. -/
theorem Window.MaxFacts.earlyMean {w : Window} (h : w.MaxFacts) (v : w.Valid)
    {Q : ℕ} (lo : w.lo ≤ Q) (hi : Q ≤ w.hi)
    {α τ : Type} (σ : ProbComp α) (key : α → S54.Env) (tables : ProbComp τ)
    (A : α → τ → S54.Observer) (hf : RowFailLaw σ (S54.Env.fails ∘ key)) :
    (expectedValue σ fun e => expectedValue tables fun t =>
      S54.earlyMean Q w.cap (key e) (A e t)) ≤
      ofQ (Q * (1 / 2^189)) + ofQ (1 / 2^160) := by
  let below := fun e => wgt (rowAlive (key e).fails) < Match2769.Zw
  have ex := (KeyW.Security.alive_tail σ _ hf).2
  change Pr[below | σ] ≤ _ at ex
  rw [probEvent_eq_ev_ind] at ex
  refine le_trans ?_ (add_le_add (ev_const σ _).le ex)
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  by_cases low : below e
  · rw [ind_of low]
    exact (SpikeJ.ev_le_const _ fun _ => SpikeJ.ev_le_const _ fun _ =>
      SpikeJ.ev_le_const _ fun _ => probEvent_le_one).trans le_add_self
  have good := Nat.le_of_not_gt low
  refine le_trans ?_ le_self_add
  exact SpikeJ.ev_le_const _ fun t =>
    early_at v lo hi (key e) (A e t) good (h.weak (key e).key.coverage good)

/-- This version of the window test uses no early second-moment number
or optimizing weight. It also applies to the first interval with H's maximum. -/
theorem Window.MaxFacts.projected {w : Window} (h : w.MaxFacts) (v : w.Valid)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) (hc : w.Pays (1 / 2^189))
    {Q : ℕ} (hl : Q_MIN ≤ Q) (lo : w.lo ≤ Q) (hi : Q ≤ w.hi)
    {α τ : Type} (σ : ProbComp α) (key : α → S54.Env) (tables : ProbComp τ)
    (A : α → τ → S54.Observer) (hf : RowFailLaw σ (S54.Env.fails ∘ key)) (half : J4.HalfFacts) :
    S54.realCost (S54.projectedCost σ key tables A Q w.cap + (J8.Extra.charge Q + J7.tierTail)) ≤
      (Q : ℝ≥0∞) / 2^127 := by
  have he := h.earlyMean v lo hi σ key tables A hf
  have hh := J4.halfCost_mean_le_explicit half σ (S54.Env.fails ∘ key)
    (fun e => S54.coverageParams (key e).P) hf (fun e => (key e).key.digest) Q
  refine le_trans ?_ (close_rate v h hw (by positivity : (0 : ℚ) ≤ 1 / 2^189) hc lo hi
    le_rfl σ (S54.Env.fails ∘ key) (fun e => S54.coverageParams (key e).P) hf
    (fun e => (key e).key.coverage))
  have ht : (1 : ℝ≥0∞) ≤ 1 + 5 * ofQ (1 / 2^24) := le_self_add
  exact S54.realCost_mono (add_le_add (add_le_add (add_le_add le_rfl
    (he.trans (add_le_add (le_mul_of_one_le_left' ht) le_rfl))) (add_le_add hh le_rfl))
    (J7.corrections_le hl))

/-- G keeps its own cap and endpoints. Only the maximum price comes from H. -/
def firstBand : Window := { rowG with excess := rowH.excess }

theorem firstBand_valid : firstBand.Valid ∧ 3 * Match2769.c ≤ 5 * firstBand.tapeRate ∧
    firstBand.Pays (1 / 2^189) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Pays; decide +kernel) | decide +kernel

private theorem max_prefix {P : J4.Params} {a b : ℕ} (hab : a ≤ b) {B : ℝ≥0∞}
    (h : MaxFormHyp P covL ShrincsGolf.LIFETIME b cE B) :
    MaxFormHyp P covL ShrincsGolf.LIFETIME a cE B := by
  refine le_trans ?_ h
  rw [show ShrincsGolf.LIFETIME + b = (ShrincsGolf.LIFETIME + a) + (b - a) by omega,
    ← ev_cat P (ShrincsGolf.LIFETIME + a) (b - a)]
  refine expectedValue_mono _ fun t => ?_
  rw [← ev_const (sampleList P.dist (b - a)) (max cE (Ycov P covL t))]
  refine expectedValue_mono _ fun u => max_le_max le_rfl ?_
  unfold Ycov
  refine expectedValue_mono _ fun x => ?_
  split
  · exact J7.cov_mono P covL J3.rowCovered_mono fun _ hy => List.mem_append_left u hy
  · exact le_rfl

/-! ### Transfer from a tape with all positions usable

For each usable digest the unrestricted distribution assigns at least
69/70 of its conditional mass. For an increasing cost, one unrestricted
draw therefore pays for a usable draw with weight 69 and a skipped draw
with weight 1. Iterate this comparison with a linear lower bound on the
probability of obtaining at least m usable draws out of n. -/
namespace Thin
noncomputable section

private def credit (n m : ℕ) := 69 * n + 70 - 70 * m

private theorem step {D : Type} {P R : ProbComp D}
    (dom : ∀ x, 69 * Pr[= x | P] ≤ 70 * Pr[= x | R])
    (f : D → ℝ≥0∞) (b : ℝ≥0∞) (hb : ∀ x, b ≤ f x) :
    69 * expectedValue P f + b ≤ 70 * expectedValue R f := by
  let g := fun x => f x - b
  have separate (p : ProbComp D) : expectedValue p f = b + expectedValue p g := by
    conv_lhs => rw [show f = fun x => b + g x from funext fun x => (add_tsub_cancel_of_le (hb x)).symm]
    rw [expectedValue_add, ev_const]
  have h : 69 * expectedValue P g ≤ 70 * expectedValue R g := by
    simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun x => by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul' (dom x) le_rfl
  rw [separate P, separate R, mul_add, mul_add, add_right_comm,
    show 69 * b + b = 70 * b by ring]
  exact add_le_add le_rfl h

/-- B bounds the number of draws that can be skipped, plus one. The
positive part in credit allows the induction to continue after a miss. -/
private theorem compare {D : Type} {P R : ProbComp D}
    (dom : ∀ x, 69 * Pr[= x | P] ≤ 70 * Pr[= x | R])
    (B n m : ℕ) (room : n < m + B) (F : List D → ℝ≥0∞)
    (mono : ∀ a b, (∀ x ∈ a, x ∈ b) → F a ≤ F b) :
    (credit n m : ℝ≥0∞) * expectedValue (sampleList P m) F ≤
      (70 * B) * expectedValue (sampleList R n) F := by
  induction n generalizing m F with
  | zero =>
    cases m with
    | zero =>
      have h : credit 0 0 ≤ 70 * B := by unfold credit; omega
      simp only [sampleList, expectedValue_pure]
      exact mul_le_mul' (by exact_mod_cast h) le_rfl
    | succ m => simp [show credit 0 (m+1) = 0 by unfold credit; omega]
  | succ n ih =>
    cases m with
    | zero =>
      have h : credit (n+1) 0 ≤ 70 * B := by unfold credit; omega
      rw [sampleList, expectedValue_pure, ← ev_const (sampleList R (n+1)) (F [])]
      exact mul_le_mul' (by exact_mod_cast h) (expectedValue_mono _ fun l => mono [] l (by simp))
    | succ m =>
      let G := fun x : D => fun l => F (x :: l)
      let E := fun (p : ProbComp D) (k : ℕ) (x : D) => expectedValue (sampleList p k) (G x)
      have next (p : ProbComp D) (k : ℕ) :
          expectedValue (sampleList p (k+1)) F = expectedValue p (E p k) := by
        simp only [sampleList, expectedValue_bind, expectedValue_pure, E, G]
      have hit : (credit n m : ℝ≥0∞) * expectedValue (sampleList P (m+1)) F ≤
          (70 * B) * expectedValue P (E R n) := by
        rw [next, ← ev_const_mul, ← ev_const_mul]
        refine expectedValue_mono _ fun x => ih m (by omega) (G x) ?_
        intro a b h
        apply mono
        intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (h y))
      have miss := ih (m+1) (by omega) F mono
      have mix := step dom (E R n) (expectedValue (sampleList R n) F)
        (fun x => expectedValue_mono _ fun l => mono l (x :: l) (fun _ => List.mem_cons_of_mem _))
      have c : 70 * credit (n+1) (m+1) ≤ 69 * credit n m + credit n (m+1) := by
        unfold credit; omega
      apply (ENNReal.mul_le_mul_iff_right (by norm_num : (70 : ℝ≥0∞) ≠ 0) (by simp)).mp
      rw [← mul_assoc, next R]
      refine (mul_le_mul' (by exact_mod_cast c :
        70 * (credit (n+1) (m+1) : ℝ≥0∞) ≤ 69 * credit n m + credit n (m+1)) le_rfl).trans ?_
      rw [add_mul, mul_assoc]
      refine (add_le_add (mul_le_mul' le_rfl hit) miss).trans ?_
      rw [mul_left_comm (70 : ℝ≥0∞) (70 * B), mul_left_comm (69 : ℝ≥0∞) (70 * B), ← mul_add]
      exact mul_le_mul' le_rfl mix

/-- A reference distribution with every position usable. Its carry and
word choices only construct the digest law. -/
def full : J4.Params :=
  PkJ.decPrm (PkJ.decKey (fun _ => 0) (fun _ => some (0, [])))

theorem key : ReferenceKey Finset.univ full := by
  have h : PkJ.DigestLaw Finset.univ full :=
    PkJ.isKey_decKey (car := fun _ => 0) (W := fun _ => some (0, []))
      (fun _ => by decide) (fun p => by simp [AliveAt])
  exact ⟨fun _ _ => rfl, SaltCore.probOutput_r0Dist, h.acc, h.dist⟩

theorem total : wgt Finset.univ = Match2769.Z := KeyW.Tail.sum_slot

private theorem dominates {S : Finset HTPos} {P : J4.Params}
    (hk : ReferenceKey S P) (hs : Match2769.Zw ≤ wgt S) (x : GoodDigest) :
    69 * Pr[= x | P.dist] ≤ 70 * Pr[= x | full.dist] := by
  have pos := (by decide : 0 < Match2769.Zw).trans_le hs
  rw [hk.dist pos, key.dist (by rw [total]; decide), if_pos (Finset.mem_univ _), total]
  split
  · have a := Nat.mul_pos pos (Fintype.card_pos (α := CodeW.Choice))
    have b := Nat.mul_pos (by decide : 0 < Match2769.Z) (Fintype.card_pos (α := CodeW.Choice))
    rw [← mul_div_assoc, ← mul_div_assoc,
      ENNReal.div_le_iff (Nat.cast_ne_zero.mpr a.ne') (ENNReal.natCast_ne_top _),
      ← ENNReal.mul_div_right_comm,
      ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr b.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    have r := (by decide : 69 * Match2769.Z ≤ 70 * Match2769.Zw).trans (Nat.mul_le_mul_left 70 hs)
    push_cast
    calc _ = ((69 : ℝ≥0∞) * Match2769.Z) * (x.pos.slot * (Fintype.card CodeW.Choice : ℝ≥0∞)) := by ring
         _ ≤ (70 * (wgt S : ℝ≥0∞)) * (x.pos.slot * (Fintype.card CodeW.Choice : ℝ≥0∞)) :=
           mul_le_mul' (by exact_mod_cast r) le_rfl
         _ = _ := by ring
  · rw [mul_zero]
    exact zero_le

private theorem charge {S : Finset HTPos} {P : J4.Params}
    (hk : ReferenceKey S P) (hs : Match2769.Zw ≤ wgt S) (t : List GoodDigest) :
    69 * max cE (Ycov P covL t) ≤ 70 * max cE (Ycov full covL t) := by
  rw [mul_max, mul_max]
  refine max_le_max (mul_le_mul' (by norm_num) le_rfl) ?_
  have e (A : J4.Params) : Ycov A covL t = A.accProb * cov A covL t := by
    unfold Ycov cov Prm.accProb
    rw [expectedValue_def, tsum_fintype, Fintype.sum_bool]
    simp
  rw [e, e, mul_left_comm, mul_left_comm (70 : ℝ≥0∞)]
  apply mul_le_mul'
  · rw [hk.acc, key.acc, total]
    apply ENNReal.div_le_div_right
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right HMSG_MULT
      (Nat.mul_le_mul_right (Fintype.card CodeW.Choice) (KeyW.Cen.wgt_le S)))
  · unfold cov
    simpa only [add_zero] using step (dominates hk hs) (fun g => ind (covL t g)) 0 (fun _ => zero_le)

private theorem transfer {w : Window} {a : ℕ}
    (h : MaxFormHyp full covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess)))
    (pos : 0 < credit (ShrincsGolf.LIFETIME + w.cap) (ShrincsGolf.LIFETIME + a) * 69)
    (paid : (70 * (70 * (w.cap - a + 1)) : ℕ) * (Match2769.c + w.excess) ≤
      (credit (ShrincsGolf.LIFETIME + w.cap) (ShrincsGolf.LIFETIME + a) * 69 : ℕ) * (3 * Match2769.c))
    {S : Finset HTPos} {P : J4.Params} (hk : ReferenceKey S P) (hs : Match2769.Zw ≤ wgt S) :
    MaxFormHyp P covL ShrincsGolf.LIFETIME a cE (ofQ (3 * Match2769.c)) := by
  let n := ShrincsGolf.LIFETIME + w.cap
  let m := ShrincsGolf.LIFETIME + a
  let B := w.cap - a + 1
  let F := fun t => max cE (Ycov full covL t)
  have f : ∀ a b, (∀ x ∈ a, x ∈ b) → F a ≤ F b := by
    intro a b sub
    apply max_le_max le_rfl
    unfold Ycov
    refine expectedValue_mono _ fun x => ?_
    split
    · exact J7.cov_mono full covL J3.rowCovered_mono sub
    · exact le_rfl
  have hc := compare (dominates hk hs) B n m (by dsimp only [B, n, m]; omega) F f
  have pt := expectedValue_mono (sampleList P.dist m) (charge hk hs)
  rw [ev_const_mul, ev_const_mul] at pt
  have H : 0 < credit n m * 69 := pos
  unfold MaxFormHyp
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr H.ne') (ENNReal.natCast_ne_top _)).mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl pt).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul' le_rfl (hc.trans (mul_le_mul' le_rfl h))).trans ?_
  have price : ofQ ((70 * (70 * B) : ℕ) * (Match2769.c + w.excess)) ≤
      ofQ ((credit n m * 69 : ℕ) * (3 * Match2769.c)) := ofQ_mono paid
  rw [ofQ_mul (Nat.cast_nonneg _), ofQ_mul (Nat.cast_nonneg _), ofQ_nat, ofQ_nat] at price
  push_cast at price
  rwa [← mul_assoc]

/-- The O maximum on the unrestricted key also bounds every weak key
through M. The comparison uses the whole tape, with repeats retained. -/
theorem weak_of_full
    (h : MaxFormHyp full covL ShrincsGolf.LIFETIME rowO.cap cE (ofQ (Match2769.c + rowO.excess)))
    {S : Finset HTPos} {P : J4.Params} (hk : ReferenceKey S P) (hs : Match2769.Zw ≤ wgt S) :
    MaxFormHyp P covL ShrincsGolf.LIFETIME rowM.cap cE (ofQ (3 * Match2769.c)) :=
  transfer (w := rowO) (a := rowM.cap) h (by decide +kernel) (by decide +kernel) hk hs

/-- Only one unrestricted M tape is needed for weak keys in G and H. -/
theorem first_two (h : rowH.Strong) (m : rowM.Strong) : rowH.MaxFacts where
  strong := h
  weak hk hs := transfer (w := rowM) (a := rowH.cap)
    (m key (by rw [total]; decide)) (by decide +kernel) (by decide +kernel) hk hs

end
end Thin

theorem firstBand_max (h : rowH.MaxFacts) : firstBand.MaxFacts where
  strong hp hs := max_prefix (by decide : firstBand.cap ≤ rowH.cap) (h.strong hp hs)
  weak hp hs := max_prefix (by decide : firstBand.cap ≤ rowH.cap) (h.weak hp hs)

/-- A maximum estimate for H through O suffices. The early-hit observer
and the actual digest tape still use the cap selected from all nine windows. -/
def LaterMax : Prop := ∀ w ∈ windows, rowH.cap ≤ w.cap → w.MaxFacts

theorem later_of_routes (strong : ∀ w ∈ windows, rowH.cap ≤ w.cap → Routes.Strong w)
    (weak : Routes.Weak) : LaterMax :=
  fun w hw hh => ⟨Routes.strong_max (strong w hw hh), Routes.weak_max weak (Routes.caps w hw).1⟩

/-- At these budgets a single charge for the whole event below the strong
cutoff fits alongside the linear early-hit price. -/
private theorem late_price {Q : ℕ} (hq : 2^120 ≤ Q) :
    ofQ (Q * (1 / 2^189)) + 3 * ofQ (1 / 2^24) ≤ ofQ (Q * (1 / 2^142)) := by
  rw [← show ofQ 3 = 3 by norm_num [ofQ], ← ofQ_mul (by norm_num : (0 : ℚ) ≤ 3),
    ← ofQ_add (by positivity) (by positivity)]
  apply ofQ_mono
  have h : (2 : ℚ)^120 ≤ Q := by exact_mod_cast hq
  rw [add_comm, ← le_sub_iff_add_le, ← mul_sub]
  exact le_trans (by decide +kernel : (3 : ℚ) * (1 / 2^24) ≤
    2^120 * (1 / 2^142 - 1 / 2^189)) (mul_le_mul_of_nonneg_right h (by decide +kernel))

/-- The linear early-hit estimate leaves room for coarser bounds on the
direct coverage mean above load 28. The additions in millionths of
2⁻¹²⁷ are 74 for the first two intervals, 120 for I, 400 for J–K, 1000 for L,
6500 for M, 14000 for N and 20000 for O.
All nine caps, intervals and stride tail tests stay fixed. -/
def Window.relaxed (w : Window) : Window :=
  { w with excess := w.excess +
    (if w.cap ≤ rowH.cap then 74 else if w.cap ≤ rowI.cap then 120
     else if w.cap ≤ rowK.cap then 400 else if w.cap ≤ rowL.cap then 1000
     else if w.cap ≤ rowM.cap then 6500 else if w.cap ≤ rowN.cap then 14000 else 20000) / (10^6 * 2^127) }

theorem Window.Strong.relaxed {w : Window} (h : w.Strong) : w.relaxed.Strong := by
  intro S P hp hs
  refine (h hp hs).trans (ofQ_mono ?_)
  unfold Window.relaxed
  dsimp only
  exact add_le_add le_rfl (le_add_of_nonneg_right (by split_ifs <;> positivity))

private theorem relaxed_prices (w : Window) (hw : w ∈ windows) (later : rowI.cap ≤ w.cap) :
    2^120 ≤ w.lo ∧ w.relaxed.Valid ∧ w.relaxed.Pays (1 / 2^142) ∧
      Match2769.c + w.relaxed.excess ≤ 3 * Match2769.c := by
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ rowI.cap ≤ rowG.cap) later).elim
  · exact ((by decide : ¬ rowI.cap ≤ rowH.cap) later).elim
  all_goals refine ⟨by decide, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Pays; decide +kernel) | decide +kernel

/-- For Q ≥ 2^120 the selected strong maximum alone suffices. Charge at
most two for the tape and one for the early event on every other key. -/
private theorem Window.projected_late {w : Window} (h : w.Strong) (v : w.Valid)
    (pay : w.Pays (1 / 2^142)) (lim : Match2769.c + w.excess ≤ 3 * Match2769.c)
    {Q : ℕ} (hq : 2^120 ≤ Q) (lo : w.lo ≤ Q) (hi : Q ≤ w.hi)
    {α τ : Type} (σ : ProbComp α) (key : α → S54.Env) (tables : ProbComp τ)
    (A : α → τ → S54.Observer) (hf : RowFailLaw σ (S54.Env.fails ∘ key)) (half : J4.HalfFacts) :
    S54.realCost (S54.projectedCost σ key tables A Q w.cap + (J8.Extra.charge Q + J7.tierTail)) ≤
      (Q : ℝ≥0∞) / 2^127 := by
  let P := fun e => S54.coverageParams (key e).P
  let early := fun e => expectedValue tables fun t => S54.earlyMean Q w.cap (key e) (A e t)
  let bad := fun e => wgt (rowAlive (key e).fails) < Match2769.Zm
  have hh := J4.halfCost_mean_le_explicit half σ (S54.Env.fails ∘ key)
    P hf (fun e => (key e).key.digest) Q
  have hl := (by decide : Q_MIN ≤ 2^120).trans hq
  refine le_trans (S54.realCost_mono (add_le_add (add_le_add le_rfl
    (add_le_add hh le_rfl)) (J7.corrections_le hl))) ?_
  refine close_joint v (by positivity : (0 : ℚ) ≤ 1 / 2^142) pay lo ?_
  have hs : Pr[bad | σ] ≤ ofQ (1 / 2^24) := (KeyW.Security.alive_tail σ _ hf).1
  have pt (e) : tapeCost (P e) w.cap Q + early e ≤
      (ofQ (Q * w.tapeRate) + ofQ (Q * (1 / 2^189))) + 3 * ind (bad e) := by
    by_cases low : bad e
    · rw [ind_of low, mul_one]
      have he : early e ≤ 1 := SpikeJ.ev_le_const _ fun _ => SpikeJ.ev_le_const _ fun _ =>
        SpikeJ.ev_le_const _ fun _ => probEvent_le_one
      refine le_trans ?_ le_add_self
      exact (add_le_add (tapeCost_le_two (P e) _ _ (hi.trans v.hi_le)) he).trans (by norm_num)
    have good := Nat.le_of_not_gt low
    have maxP := h (key e).key.coverage good
    refine le_trans (add_le_add (tapeRate_le_window v maxP lo) ?_) le_self_add
    exact SpikeJ.ev_le_const _ fun t => early_at v lo hi (key e) (A e t)
      ((by decide : Match2769.Zw ≤ Match2769.Zm).trans good) (maxP.trans (ofQ_mono lim))
  rw [← expectedValue_add]
  refine (expectedValue_mono σ pt).trans ?_
  rw [expectedValue_add, ev_const, ev_const_mul, ← probEvent_eq_ev_ind, add_assoc]
  have ht : (1 : ℝ≥0∞) ≤ 1 + 5 * ofQ (1 / 2^24) := le_self_add
  exact (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul' le_rfl hs)).trans
    (late_price hq))).trans ((le_mul_of_one_le_left' ht).trans le_self_add)

theorem Window.Strong.projected {w : Window} (h : w.Strong) (hw : w ∈ windows)
    {Q : ℕ} (hq : 2^120 ≤ Q) (lo : w.lo ≤ Q) (hi : Q ≤ w.hi)
    {α τ : Type} (σ : ProbComp α) (key : α → S54.Env) (tables : ProbComp τ)
    (A : α → τ → S54.Observer) (hf : RowFailLaw σ (S54.Env.fails ∘ key)) (half : J4.HalfFacts) :
    S54.realCost (S54.projectedCost σ key tables A Q w.cap + (J8.Extra.charge Q + J7.tierTail)) ≤
      (Q : ℝ≥0∞) / 2^127 := by
  refine Window.projected_late h (scalars w hw).toValid ?_ ?_ hq lo hi σ key tables A hf half
  all_goals
    simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (unfold Window.Pays; decide +kernel) | decide +kernel

/-- Only the strong maximum on H through O remains as a coverage input. -/
def StrongCoverage : Prop := ∀ w ∈ windows, rowH.cap ≤ w.cap → w.Strong

theorem strong_of_routes (h : ∀ w ∈ windows, rowH.cap ≤ w.cap → Routes.Strong w) :
    StrongCoverage :=
  fun w hw hh => Routes.strong_max (h w hw hh)

/-- The caller supplies one direct and indirect price for each later row. -/
theorem strong_of_rows (h : Routes.Strong rowH) (i : Routes.Strong rowI)
    (j : Routes.Strong rowJ) (k : Routes.Strong rowK) (l : Routes.Strong rowL)
    (m : Routes.Strong rowM) (n : Routes.Strong rowN) (o : Routes.Strong rowO) :
    StrongCoverage := by
  refine strong_of_routes ?_
  intro w hw hh
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ rowH.cap ≤ rowG.cap) hh).elim
  exacts [h, i, j, k, l, m, n, o]

theorem StrongCoverage.throughM (h : StrongCoverage) {w : Window} (hw : w ∈ windows)
    (low : rowH.cap ≤ w.cap) (high : w.cap ≤ rowM.cap) : w.MaxFacts where
  strong := h w hw low
  weak hk hs := max_prefix high (Thin.weak_of_full
    (h rowO (by simp [windows]) (by decide) Thin.key (by rw [Thin.total]; decide)) hk hs)

/-- The same eight strong estimates with the relaxed excess allowance. -/
def RelaxedCoverage : Prop := ∀ w ∈ windows, rowH.cap ≤ w.cap → w.relaxed.Strong

theorem relaxed_of_maxima (h : rowH.relaxed.Strong) (i : rowI.relaxed.Strong)
    (j : rowJ.relaxed.Strong) (k : rowK.relaxed.Strong) (l : rowL.relaxed.Strong)
    (m : rowM.relaxed.Strong) (n : rowN.relaxed.Strong) (o : rowO.relaxed.Strong) :
    RelaxedCoverage := by
  intro w hw hh
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ rowH.cap ≤ rowG.cap) hh).elim
  exacts [h, i, j, k, l, m, n, o]

theorem relaxed_of_rows (h : Routes.Strong rowH.relaxed) (i : Routes.Strong rowI.relaxed)
    (j : Routes.Strong rowJ.relaxed) (k : Routes.Strong rowK.relaxed)
    (l : Routes.Strong rowL.relaxed) (m : Routes.Strong rowM.relaxed)
    (n : Routes.Strong rowN.relaxed) (o : Routes.Strong rowO.relaxed) :
    RelaxedCoverage :=
  relaxed_of_maxima (Routes.strong_max h) (Routes.strong_max i) (Routes.strong_max j)
    (Routes.strong_max k) (Routes.strong_max l) (Routes.strong_max m) (Routes.strong_max n)
    (Routes.strong_max o)

/-- The higher starting budget permits one more millionth of 2⁻¹²⁷
for H. The part of G after this threshold uses a prefix of H's tape. -/
def signedBand : Window := { rowH with excess := rowH.excess + 75 / (10^6 * 2^127) }

def signedFirst : Window := { rowG with lo := 2815627, excess := signedBand.excess }

def SignedCoverage : Prop :=
  signedBand.Strong ∧ ∀ w ∈ windows, rowI.cap ≤ w.cap → w.relaxed.Strong

theorem signed_of_maxima (h : signedBand.Strong) (i : rowI.relaxed.Strong)
    (j : rowJ.relaxed.Strong) (k : rowK.relaxed.Strong) (l : rowL.relaxed.Strong)
    (m : rowM.relaxed.Strong) (n : rowN.relaxed.Strong) (o : rowO.relaxed.Strong) :
    SignedCoverage := by
  refine ⟨h, ?_⟩
  intro w hw hh
  simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : ¬ rowI.cap ≤ rowG.cap) hh).elim
  · exact ((by decide : ¬ rowI.cap ≤ rowH.cap) hh).elim
  exacts [i, j, k, l, m, n, o]

theorem RelaxedCoverage.signed (h : RelaxedCoverage) : SignedCoverage := by
  refine ⟨?_, fun w hw hc => h w hw ((by decide : rowH.cap ≤ rowI.cap).trans hc)⟩
  intro S P hp hs
  exact (h rowH (by simp [windows]) le_rfl hp hs).trans (ofQ_mono (by decide +kernel :
    Match2769.c + rowH.relaxed.excess ≤ Match2769.c + signedBand.excess))

private def PaidEarly (w : Window) : Prop :=
  w.Valid ∧ 3 * Match2769.c ≤ 5 * w.tapeRate ∧ w.Pays (1 / 2^189)

private theorem paid_early (w : Window)
    (hw : w = firstBand.relaxed ∨ w = rowH.relaxed ∨ w = signedFirst ∨ w = signedBand) :
    PaidEarly w := by
  rcases hw with rfl | rfl | rfl | rfl <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals first | (unfold Window.Pays; decide +kernel) | decide +kernel

/-- Only G's lower limit and the common price for G and H vary.
Both tapes use the original cap selected from the nine windows. -/
private theorem projected_from (start : ℕ) (price : ℚ)
    (g : PaidEarly { rowG with lo := start, excess := price })
    (v : PaidEarly { rowH with excess := price })
    (strong : Window.Strong { rowH with excess := price })
    (h : ∀ w ∈ windows, rowI.cap ≤ w.cap → w.relaxed.Strong)
    (half : J4.HalfFacts) (adv : Adversary Sizes69) (D : Finset Query) (Q : ℕ)
    (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) (hs : start ≤ Q) :
    S54.realCost (S54.projectedCost (S54.contexts adv D) S54.Context.key
      (S2795.Budgets.tableDraw D) (S54.observe adv D) Q (capOf windows Q) +
      (J8.Extra.charge Q + J7.tierTail)) ≤ (Q : ℝ≥0∞) / 2^127 := by
  obtain ⟨w, hw, lo, hi, hc⟩ := selected_window windows Q (windows_cover Q hl hh)
  rw [hc]
  by_cases later : rowI.cap ≤ w.cap
  · obtain ⟨large,valid,pay,lim⟩ := relaxed_prices w hw later
    exact Window.projected_late (h w hw later) valid pay lim (large.trans lo) lo hi
      _ _ _ (S54.observe adv D) (S54.failures adv D) half
  have pair : Window.MaxFacts { rowH with excess := price } :=
    ⟨strong, fun hk ht => Thin.transfer (w := rowM.relaxed) (a := rowH.cap)
      (h rowM (by simp [windows]) (by decide) Thin.key (by rw [Thin.total]; decide))
      (by decide +kernel) (by decide +kernel) hk ht⟩
  have small : w = rowG ∨ w = rowH := by
    simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    all_goals exact (later (by decide)).elim
  rcases small with rfl | rfl
  · have prefixFacts : Window.MaxFacts { rowG with lo := start, excess := price } :=
      ⟨fun hp ht => max_prefix (by decide : rowG.cap ≤ rowH.cap) (pair.strong hp ht),
       fun hp ht => max_prefix (by decide : rowG.cap ≤ rowH.cap) (pair.weak hp ht)⟩
    exact prefixFacts.projected g.1 g.2.1 g.2.2 hl hs hi
      _ _ _ (S54.observe adv D) (S54.failures adv D) half
  exact pair.projected v.1 v.2.1 v.2.2 hl lo hi
    _ _ _ (S54.observe adv D) (S54.failures adv D) half

theorem SignedCoverage.projected (h : SignedCoverage) (half : J4.HalfFacts)
    (adv : Adversary Sizes69) (D : Finset Query) (Q : ℕ) (hl : signedFirst.lo ≤ Q)
    (hh : Q ≤ 2^127) :
    S54.realCost (S54.projectedCost (S54.contexts adv D) S54.Context.key
      (S2795.Budgets.tableDraw D) (S54.observe adv D) Q (capOf windows Q) +
      (J8.Extra.charge Q + J7.tierTail)) ≤ (Q : ℝ≥0∞) / 2^127 :=
  projected_from signedFirst.lo signedBand.excess
    (paid_early signedFirst (by simp)) (paid_early signedBand (by simp))
    h.1 h.2 half adv D Q ((by decide : Q_MIN ≤ signedFirst.lo).trans hl) hh hl

theorem RelaxedCoverage.windows_bound (h : RelaxedCoverage) (half : J4.HalfFacts) :
    StrideWindows (capOf windows) :=
  fun adv D Q hl hh => projected_from Q_MIN rowH.relaxed.excess
    (paid_early firstBand.relaxed (by simp)) (paid_early rowH.relaxed (by simp))
    (h rowH (by simp [windows]) le_rfl)
    (fun w hw hc => h w hw ((by decide : rowH.cap ≤ rowI.cap).trans hc)) half adv D Q hl hh hl

theorem StrongCoverage.windows_bound (h : StrongCoverage) (half : J4.HalfFacts) :
    StrideWindows (capOf windows) :=
  RelaxedCoverage.windows_bound (fun w hw hc => Window.Strong.relaxed (h w hw hc)) half

theorem LaterMax.windows_bound (h : LaterMax) (half : J4.HalfFacts) :
    StrideWindows (capOf windows) :=
  StrongCoverage.windows_bound (fun w hw hh => (h w hw hh).strong) half

theorem MaxCoverage.windows_bound (h : MaxCoverage) (half : J4.HalfFacts) :
    StrideWindows (capOf windows) :=
  LaterMax.windows_bound (fun w hw _ => h w hw) half

/-- Compatibility with the one-moment interface. -/
structure CompactCoverage : Prop where
  maxima : ∀ w ∈ windows, w.MaxFacts
  second : J7.Moment rowH.cap Match2769.Zw 4

theorem compact_of_routes (strong : ∀ w ∈ windows, Routes.Strong w)
    (weak : Routes.Weak)
    (second : Routes.Second rowH.cap Match2769.Zw (516 / 100 / 2^168)) :
    CompactCoverage := by
  refine ⟨max_of_routes strong weak, ?_⟩
  apply Routes.Second.moment second (by decide) le_rfl
  rw [show (516 / 100 / 2^168 : ℚ) = 4 * J7.m2Cap92 rowH.cap by decide +kernel,
    ofQ_mul (by norm_num : (0 : ℚ) ≤ 4), show ofQ 4 = 4 by norm_num [ofQ]]

theorem CompactCoverage.early (h : CompactCoverage) {w : Window} (hw : w ∈ windows)
    {Q : ℕ} (lo : w.lo ≤ Q) (hi : Q ≤ w.hi) : J7.UniformEarly w.cap Q :=
  (h.maxima w hw).early hw lo hi

theorem CompactCoverage.windows_bound (h : CompactCoverage) (half : J4.HalfFacts) :
    StrideWindows (capOf windows) :=
  MaxCoverage.windows_bound h.maxima half

section
variable (coverage : Coverage)
include coverage

theorem winBill_of_windows : J8.WinBillJ8 (capOf windows) :=
  MaxCoverage.winBill (fun w hw => (coverage w hw).1)

variable (half : J4.HalfFacts)
include half

theorem windows_bound : StrideWindows (capOf windows) :=
  J8.strideWindows half
    (selected_moments windows windows_cover (fun w hw => (coverage w hw).2))
    (winBill_of_windows coverage)

end
end ShrincsGolfCandidate.J9.Stride91

/-! The half and root estimates use the full tape. The first two windows
can share the maximum estimates for the second window. Each window from
I onward needs only its own strong maximum. -/
namespace ShrincsGolfCandidate.J9
open S2769.Red S2795.Transfer

open ShrincsGolf OracleComp OracleComp.EvalDist
open S2769.Security (Q_MIN Q_KEYGEN)
open scoped ENNReal

/-- With the adversary cut off at its first signature request the replay
has no disclosed seeds, regardless of the total query budget. -/
theorem security_noSign (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram (J6.noSignAdv adv)] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  by_cases h : Q < Q_KEYGEN
  · rw [security_below_keygen _ Q h]
    exact bot_le
  have hs := J6.strike_noSign_of_replay openAns J8.R1.openView guess_laws adv Q
    (pair_replay (J6.noSignAdv adv) Q).noSign
  exact (PkJ.reduction _ Q).trans ((add_le_add
    (mul_le_mul' le_rfl (add_le_add hs le_rfl)) le_rfl).trans (J6.noSign_arith_le (le_of_not_gt h)))

/-- No successful signature fits below this budget. A failed request
can still affect the adversary's choice of subsequent queries. -/
theorem security_before_signature (adv : Adversary Sizes69) (Q : ℕ) (hq : Q < 2815627) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  refine (J6.experiment_le_refuse idealProgram adv Q ?_).trans (security_noSign _ Q)
  intro h sk msg ok
  exact hq.trans_le (Nat.add_le_add (J6.Paid.keygen (h := h) sk) (J6.Paid.signed sk msg ok))

theorem security_outside_windows (adv : Adversary Sizes69) (Q : ℕ)
    (h : Q < Q_MIN ∨ 2^127 ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  rcases h with lo | hi
  · exact small_bound adv Q lo
  · refine probEvent_le_one.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hi

open OracleSpec Bgs4.Ext2899.R97

private theorem close_at {w : Stride91.Window} (hw : w ∈ Stride91.windows)
    (f : w.MaxFacts) {Q : ℕ} (lo : w.lo ≤ Q) (hi : Q ≤ w.hi)
    {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params)
    (hf : PkJ.RowFailLaw σ fails) (hk : ∀ a, S54.ReferenceKey (PkJ.rowAlive (fails a)) (P a)) :
    J7.windowCost w.cap Q (expectedValue σ fun a => J4.tapeMean Q w.cap (P a)) ≤
      (Q : ℝ≥0∞) / 2^127 := by
  have v := Stride91.scalars w hw
  exact Stride91.close_window v.toValid f v.weak v.close lo hi σ fails P hf hk

private theorem at_window {w : Stride91.Window} (hw : w ∈ Stride91.windows)
    (f : w.MaxFacts) (adv : Adversary Sizes69) (Q : ℕ)
    (bound : J7.Moments w.cap ∨ J7.UniformEarly w.cap Q)
    (lo : w.lo ≤ Q) (hi : Q ≤ w.hi) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  by_cases h : Q < Q_MIN
  · exact security_outside_windows adv Q (.inl h)
  have v := Stride91.scalars w hw
  have hl := le_of_not_gt h
  have hh := hi.trans v.hi_le
  obtain ⟨D,hD⟩ := sim.large adv Q hl hh
  have hf := S54.failures adv D
  refine (hD w.cap).trans ((J8.projectedCost_le_of_early (S54.contexts adv D)
    S54.Context.key (S2795.Budgets.tableDraw D) (S54.observe adv D)
    hf hl hh J4.halfFacts bound).trans ?_)
  exact close_at hw f lo hi (S54.contexts adv D) (S54.Env.fails ∘ S54.Context.key)
    (fun e => S54.coverageParams e.key.P) hf (fun e => e.key.key.coverage)

/-- A single certified row suffices throughout its closed interval,
including a boundary shared with another row. -/
theorem security_at_window_of_max {w : Stride91.Window} (hw : w ∈ Stride91.windows)
    (f : w.MaxFacts) (adv : Adversary Sizes69) (Q : ℕ)
    (lo : w.lo ≤ Q) (hi : Q ≤ w.hi) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 :=
  at_window hw f adv Q (.inr (f.early hw lo hi)) lo hi

/-- Each of I through O can be verified independently. The same proof
applies on the part of H at or above 2^120 calls. -/
theorem security_at_window_of_strong {w : Stride91.Window} (hw : w ∈ Stride91.windows)
    (h : w.Strong) (adv : Adversary Sizes69) (Q : ℕ) (hq : 2^120 ≤ Q)
    (lo : w.lo ≤ Q) (hi : Q ≤ w.hi) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  obtain ⟨D,hD⟩ := sim.large adv Q ((by decide : Q_MIN ≤ 2^120).trans hq)
    (hi.trans (Stride91.scalars w hw).hi_le)
  exact (hD w.cap).trans (Stride91.Window.Strong.projected h hw hq lo hi _ _ _
    (S54.observe adv D) (S54.failures adv D) J4.halfFacts)

theorem security_at_window {w : Stride91.Window} (hw : w ∈ Stride91.windows)
    (f : w.MaxFacts) (m : J7.Moments w.cap) (adv : Adversary Sizes69) (Q : ℕ)
    (lo : w.lo ≤ Q) (hi : Q ≤ w.hi) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 :=
  at_window hw f adv Q (.inl m) lo hi

/-- The H estimate also covers the entire first budget interval. -/
theorem security_first_band (h : Stride91.rowH.MaxFacts) (adv : Adversary Sizes69)
    (Q : ℕ) (lo : Q_MIN ≤ Q) (hi : Q ≤ Stride91.rowG.hi) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  obtain ⟨v,a,b⟩ := Stride91.firstBand_valid
  obtain ⟨D,hD⟩ := sim.large adv Q lo (hi.trans v.hi_le)
  exact (hD Stride91.rowG.cap).trans ((Stride91.firstBand_max h).projected v a b lo lo hi
    _ _ _ (S54.observe adv D) (S54.failures adv D) J4.halfFacts)

/-- A partial price table with H and M already covers every budget
up to and including H's upper endpoint. -/
theorem security_through_H (h : Stride91.rowH.Strong) (m : Stride91.rowM.Strong)
    (adv : Adversary Sizes69) (Q : ℕ) (hi : Q ≤ Stride91.rowH.hi) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      (Q : ℝ≥0∞) / 2^127 := by
  by_cases small : Q < Q_MIN
  · exact security_outside_windows adv Q (.inl small)
  have pair := Stride91.Thin.first_two h m
  rcases le_or_gt Q Stride91.rowG.hi with low | high
  · exact security_first_band pair adv Q (le_of_not_gt small) low
  exact security_at_window_of_max (by simp [Stride91.windows]) pair adv Q high.le hi

section
variable (coverage : Stride91.SignedCoverage)
include coverage

/-- Below the cost of the first signature, answer every signing request
locally. From that cutoff onward use the nine original caps. -/
theorem ideal_secure_j9_of_signed : IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases small : Q < Stride91.signedFirst.lo
  · exact security_before_signature adv Q small
  by_cases big : 2^127 ≤ Q
  · exact security_outside_windows adv Q (.inr big)
  have lo := le_of_not_gt small
  have hi := le_of_not_ge big
  obtain ⟨D,hD⟩ := sim.large adv Q ((by decide : Q_MIN ≤ Stride91.signedFirst.lo).trans lo) hi
  exact (hD _).trans (coverage.projected J4.halfFacts adv D Q lo hi)

end

section
variable (coverage : Stride91.RelaxedCoverage)
include coverage

/-- This price allowance also permits rounding high loads up to a
smaller set of certified endpoints. -/
theorem ideal_secure_j9_of_relaxed : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed coverage.signed

end

section
variable (coverage : Stride91.StrongCoverage)
include coverage

/-- Only the strong maximum for each of H through O is required. -/
theorem ideal_secure_j9_of_strong : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_relaxed (fun w hw hc => Stride91.Window.Strong.relaxed (coverage w hw hc))

end

section
variable (coverage : Stride91.LaterMax)
include coverage

theorem ideal_secure_j9_of_later : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_of_windows (coverage.windows_bound J4.halfFacts)

end

section
variable (coverage : Stride91.MaxCoverage)
include coverage

theorem ideal_secure_j9_of_max : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_of_windows (coverage.windows_bound J4.halfFacts)

end

section
variable (coverage : Stride91.CompactCoverage)
include coverage

theorem ideal_secure_j9_of_compact : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_of_windows (coverage.windows_bound J4.halfFacts)

end

section
variable (coverage : Stride91.Coverage)
include coverage

theorem strideWindows : StrideWindows (Stride91.capOf Stride91.windows) :=
  Stride91.windows_bound coverage J4.halfFacts

theorem ideal_secure_j9_of_coverage : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_of_windows (strideWindows coverage)

end
end ShrincsGolfCandidate.J9

/-! Use the unused part of each heavy budget to reduce the diagonal
second moment of the light contribution in the coverage bound. -/
namespace ShrincsGolfCandidate.J9.Adjust
open Pair54 Pair54.Clip Pair54.Marginal Pair54.Window CodeW
noncomputable section
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512
variable {ι : Type} [Fintype ι] {x w : ι → ℚ}

structure Allocation (w x : ι → ℚ) (t h l : ℚ) : Prop where
  exists_light : ∃ y : ι → ℚ, (∀ i, 0 ≤ y i ∧ y i ≤ min (x i) t) ∧
    avg w (fun i => x i - y i) ≤ h ∧ avg w (Marginal.sq y) ≤ l

/-- For clipped values y = min(x,t), we have y*(x-y) = t*(x-y).
Sum the squares of (s-A)*x - s*y, where A is the mean of x-y.
This gives a quadratic contraction even if the weights sum to less than one. -/
theorem contraction {s t : ℚ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (ht : 0 ≤ t) (hs : 0 < s) (hm : avg w x ≤ s) :
    let A := avg w (hi t x)
    let V := avg w (lo t x)
    V ≤ t*(s-A) ∧ s^2*V ≤ (s-A)^2*avg w (Marginal.sq x) := by
  intro A V
  have a0 : 0 ≤ A := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sub_nonneg.mpr (min_le_left _ _))
  have b : V ≤ t*(s-A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right hm A) ht)
    simp only [avg,A,V,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold lo hi
    rw [← mul_sub,sub_sub_cancel,mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (min_le_right _ _) (le_min (hx i) ht)) (hw i)
  refine ⟨b,?_⟩
  have e : 0 ≤ (s-A)^2*avg w (Marginal.sq x) - s^2*V -
      2*s*((s-A)*t*avg w (hi t x) - A*V) := by
    simp only [V,avg,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    refine le_trans (mul_nonneg (hw i) (sq_nonneg ((s-A)*x i-s*min (x i) t))) (le_of_eq ?_)
    unfold lo hi Marginal.sq
    rcases le_total (x i) t with le|le
    · rw [min_eq_left le]; ring
    · rw [min_eq_right le]; ring
  change 0 ≤ _ - _ - 2*s*((s-A)*t*A - A*V) at e
  linarith only [e,mul_le_mul_of_nonneg_left b (mul_nonneg hs.le a0)]

/-- If clipping at t spent only A of the heavy budget h, retain the
proportion (s-h)/(s-A) of the clipped value. Its mean square contracts
by the square of this factor. The light value stays below the original cap. -/
private theorem shrink {s u h l t : ℚ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (ht : 0 ≤ t) (hs : 0 < s)
    (hm : avg w x ≤ s) (hv : avg w (Marginal.sq x) ≤ u)
    (hh : avg w (hi t x) ≤ h) (hd : avg w (lo t x) ≤ l) :
    Allocation w x t h (min l (min (t*(s-h)) (u*(s-h)^2/s^2))) ∨ s ≤ h := by
  rcases le_or_gt s h with big | hlt
  · exact .inr big
  left
  let A := avg w (hi t x)
  let V := avg w (lo t x)
  have v0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have ⟨b,c⟩ := contraction hw hx ht hs hm
  have pos : 0 < s-A := sub_pos.mpr (hh.trans_lt hlt)
  let r := (s-h)/(s-A)
  have r0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hlt.le) pos.le
  have r1 : r ≤ 1 := (div_le_one pos).mpr (sub_le_sub_left hh _)
  have eq : r*(s-A) = s-h := div_mul_cancel₀ _ pos.ne'
  refine ⟨fun i => r*min (x i) t,fun i =>
    ⟨mul_nonneg r0 (le_min (hx i) ht),mul_le_of_le_one_left (le_min (hx i) ht) r1⟩,?_,?_⟩
  · have e : avg w (fun i => x i - r * min (x i) t) = (1-r)*avg w x + r*A := by
      simp only [avg,A,hi,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith only [eq,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr r1)]
  · have e : avg w (Marginal.sq fun i => r * min (x i) t) = r^2 * V := by
      simp only [V,avg,Marginal.sq,lo,mul_pow,Finset.mul_sum,mul_left_comm (r^2)]
    rw [e]
    have hr : r^2 ≤ r := by nlinarith
    refine le_min ((mul_le_mul_of_nonneg_right (hr.trans r1) v0).trans
      ((one_mul V).le.trans hd)) (le_min ?_ ?_)
    · refine (mul_le_mul_of_nonneg_right hr v0).trans ?_
      rw [← eq, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left b r0
    · rw [le_div_iff₀ (by positivity),← eq]
      calc
        _ = r^2 * (s^2 * V) := by ring
        _ ≤ r^2 * ((s-A)^2 * u) := mul_le_mul_of_nonneg_left
          (c.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) (sq_nonneg _)
        _ = _ := by ring

/-- Interleave fractional classes using their pointwise weighted mean.
Its square costs at most the mixture of the two second moments. -/
private theorem mix {u v y z : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v) {b : ℚ}
    (hy : 0 ≤ y ∧ y ≤ b) (hz : 0 ≤ z ∧ z ≤ b) :
    ∃ r : ℚ, (0 ≤ r ∧ r ≤ b) ∧ (u+v)*r = u*y + v*z ∧
      (u+v)*r^2 ≤ u*y^2 + v*z^2 := by
  rcases (add_nonneg hu hv).eq_or_lt with h|h
  · have a : u = 0 := by linarith
    have d : v = 0 := by linarith
    exact ⟨y,hy,by simp [a,d],by simp [a,d]⟩
  let r := (u*y+v*z)/(u+v)
  have e : (u+v)*r = u*y+v*z := mul_div_cancel₀ _ h.ne'
  refine ⟨r,⟨div_nonneg (add_nonneg (mul_nonneg hu hy.1) (mul_nonneg hv hz.1)) h.le,
    (div_le_iff₀ h).mpr ?_⟩,e,?_⟩
  · rw [mul_comm b,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy.2 hu) (mul_le_mul_of_nonneg_left hz.2 hv)
  · linarith only [mul_nonneg hu (sq_nonneg (y-r)),mul_nonneg hv (sq_nonneg (z-r)),
      congrArg (· * r) e]

private theorem join {u : ι → ℚ} {t a b c d : ℚ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ w i - u i)
    (hu' : Allocation u x t a b) (hv' : Allocation (fun i => w i - u i) x t c d) :
    Allocation w x t (a+c) (b+d) := by
  obtain ⟨⟨y,hy,h1,h2⟩⟩ := hu'
  obtain ⟨⟨z,hz,h3,h4⟩⟩ := hv'
  choose r hr e f using fun i => mix (hu i) (hv i) (hy i) (hz i)
  refine ⟨r,hr,?_,?_⟩
  · refine le_trans (le_of_eq ?_) (add_le_add h1 h3)
    unfold avg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linarith only [e i]
  · refine le_trans ?_ (add_le_add h2 h4)
    unfold avg
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa only [add_sub_cancel,add_sub_cancel_left,
      add_sub_cancel_right,Marginal.sq] using f i

private theorem trim {a b s u H L : ℕ} (ht : 0 ≤ (a:ℚ)/b) (pos : 0 < s) (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hm : avg w x ≤ s) (hv : avg w (Marginal.sq x) ≤ u)
    (e : avg w (hi (a/b) x) ≤ H ∧ avg w (lo (a/b) x) ≤ L) :
    Allocation w x (a/b) H (min L (min (up (a*(s-H)) b) (up (u*(s-H)^2) (s^2))) : ℕ) := by
  rcases le_or_gt s H with big | small
  · refine ⟨fun _ => 0,fun i => ⟨le_rfl,le_min (hx i) ht⟩,?_,?_⟩
    · simpa only [sub_zero] using hm.trans (Nat.cast_le.mpr big)
    · simp [avg,Marginal.sq]
  · have hlt : (H : ℚ) < s := by exact_mod_cast small
    obtain ⟨⟨y,p,m,l⟩⟩ := (shrink hw hx ht (by exact_mod_cast pos) hm hv e.1 e.2).resolve_right
      (not_le.mpr hlt)
    refine ⟨y,p,m,l.trans ?_⟩
    change _ ≤ (↑(min L (min (up (a*(s-H)) b) (up (u*(s-H)^2) (s^2)))) : ℚ)
    rw [Nat.cast_min,Nat.cast_min,div_mul_eq_mul_div]
    refine min_le_min le_rfl (min_le_min ?_ ?_)
    · simpa only [Nat.cast_mul,Nat.cast_sub small.le] using (up_bounds (a*(s-H)) b hb).1
    · have e := (up_bounds (u*(s-H)^2) (s^2) (pow_pos pos 2)).1
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub small.le,Nat.cast_pow] at e
      exact e

/-- With upper first and second moments s and u, spend at most H of
the mean on heavy paths. Round the new bounds t(s-H) and u(s-H)²/s²
upward. Natural subtraction discards the whole bin when H ≥ s. -/
def squareLimits (a b p m v r : ℕ) :=
  let H := min (min (up (b*(v+err)) (4*a)) (m+err)) (up (b*(m+err)+r-a*p) (2*b))
  let L := min (min (v+err) (up (p*a*a) (b*b))) (up ((m+err)*a) b)
  (H,min L (min (up (a*(m+err-H)) b) (up ((v+err)*(m+err-H)^2) ((m+err)^2))))

private theorem unpack {a b p m v r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (h : fits x w p m v) (hp : 0 < p)
    (hr : r*r ≥ p*(b*b*(v+err)+a*a*p-2*a*b*m)) :
    Allocation w x (a/b) (squareLimits a b p m v r).1 (squareLimits a b p m v r).2 := by
  have E : 0 < err := by decide
  exact trim (by positivity : 0 ≤ (a:ℚ)/b) (Nat.add_pos_right m E) hb h.1 hx
    h.2.2.2.1 h.2.2.2.2.2 (one ha hb hx h hp hr)

def squareTerms (a b r : ℕ) :=
  squareLimits a b (r % 2^200 + err) ((r >>> 200) % 2^200) ((r >>> 400) % 2^200) (r >>> 600)
def squareTerm (a b r : ℕ) := (squareTerms a b r).2

private theorem cell {a b r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i)
    (h : fits x w (r % 2^200 + err) ((r >>> 200) % 2^200) ((r >>> 400) % 2^200))
    (ok : (step a b r ⟨true,0,0,0⟩).ok = true) :
    Allocation w x (a/b) (squareTerms a b r).1 (squareTerm a b r) := by
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact unpack (r := r >>> 600) ha hb hx h (Nat.add_pos_right _ (by decide : 0 < err)) ok.1.2

def squareBudget (a b : ℕ) (rows : List ℕ) := (rows.map (squareTerm a b)).sum

/-- A bin can return up to a quarter of its remaining light mean
when its diagonal allowance reaches n/70 of the cap times that mean. -/
def roomAt (n a b s H L : ℕ) :=
  if n*a*(s-H) ≤ 70*b*L then s-H else 0

private theorem reinvest (n : ℕ) {a b s H L : ℕ} (hb : 0 < b)
    (hm : avg w x ≤ s) (h : Allocation w x (a/b) H L)
    {r : ℚ} (r0 : 0 ≤ r) (r1 : r ≤ 1/4) :
    Allocation w x (a/b) (H + r*roomAt n a b s H L)
      (L - (n:ℚ)/40*(a/b)*(r*roomAt n a b s H L)) := by
  unfold roomAt
  split
  next ok =>
    rcases le_or_gt s H with big|small
    · simpa only [Nat.sub_eq_zero_of_le big,Nat.cast_zero,mul_zero,add_zero,sub_zero] using h
    obtain ⟨⟨y,p,m,l⟩⟩ := h
    have low : 0 ≤ 1-r := by linarith
    have b0 : (0:ℚ) < b := by exact_mod_cast hb
    have enough : n*((a:ℚ)/b)*(s-H) ≤ 70*L := by
      have e : (n:ℚ)*a*(s-H) ≤ 70*b*L := by
        rw [← Nat.cast_sub small.le]
        exact_mod_cast ok
      field_simp
      linarith only [e]
    rw [Nat.cast_sub small.le]
    refine ⟨fun i => (1-r)*y i,fun i =>
      ⟨mul_nonneg low (p i).1,(mul_le_of_le_one_left (p i).1 (by linarith)).trans (p i).2⟩,?_,?_⟩
    · have e : avg w (fun i => x i - (1-r)*y i) =
          r*avg w x + (1-r)*avg w (fun i => x i - y i) := by
        simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      linarith only [mul_le_mul_of_nonneg_left hm r0,mul_le_mul_of_nonneg_left m low]
    · have e : avg w (Marginal.sq fun i => (1-r)*y i) = (1-r)^2 * avg w (Marginal.sq y) := by
        simp only [avg,Marginal.sq,mul_pow,Finset.mul_sum,mul_left_comm ((1-r)^2)]
      rw [e]
      refine (mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left enough r0,
        mul_le_mul_of_nonneg_left r1 (mul_nonneg r0 (Nat.cast_nonneg (α := ℚ) L))]
  next => simpa only [Nat.cast_zero,mul_zero,add_zero,sub_zero] using h

def capacityAt (n a b : ℕ) (rows : List ℕ) :=
  (rows.map fun r => roomAt n a b (((r >>> 200) % 2^200)+err)
    (squareTerms a b r).1 (squareTerm a b r)).sum

private theorem tail {n : ℕ} (hn : n ≤ 70) {t : ℚ} (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i) :
    avg w (lo t x) + (n:ℚ)/40*t*avg w (hi t x) ≤ avg w (Marginal.sq x) := by
  simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm _ (w i),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  unfold lo hi Marginal.sq
  rcases le_total (x i) t with le|le
  · rw [min_eq_left le,sub_self,mul_zero,add_zero]
  · rw [min_eq_right le]
    have cap : (n:ℚ) / 40 ≤ 2 := by
      have : (n:ℚ) ≤ 70 := by exact_mod_cast hn
      linarith
    linarith only [sq_nonneg (x i-t),
      mul_le_mul_of_nonneg_right cap (mul_nonneg ht (sub_nonneg.mpr le))]

private theorem reserve {n : ℕ} (hn : n ≤ 70) {a b : ℕ} {rs : List ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, 0 ≤ x i) (bins : Bins x rs w) (ok : (tot a b rs).ok = true) :
    (∀ i, 0 ≤ w i) ∧ ∃ A : ℚ, 0 ≤ A ∧
      4*a*A ≤ b*(avg w (Marginal.sq x) - (tot a b rs).v) ∧
      ∀ r : ℚ, 0 ≤ r → r ≤ 1/4 → Allocation w x (a/b)
        ((tot a b rs).h + A + r*capacityAt n a b rs)
        (squareBudget a b rs + (avg w (Marginal.sq x) - (tot a b rs).v)
          - (n:ℚ)/40*(a/b)*(A + r*capacityAt n a b rs)) := by
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  induction rs generalizing w with
  | nil =>
    rw [Bins] at bins
    have e := basic bins hx (by exact_mod_cast ha : (0:ℚ) < a) B
    have ht : 0 ≤ (a:ℚ)/b := by positivity
    simp only [tot,squareBudget,capacityAt,List.map_nil,List.sum_nil,List.foldr_nil,Nat.cast_zero,
      sub_zero,zero_add,mul_zero,add_zero]
    refine ⟨bins,avg w (hi (a/b) x),Finset.sum_nonneg fun i _ =>
      mul_nonneg (bins i) (sub_nonneg.mpr (min_le_left _ _)),e.2.1,fun _ _ _ =>
      ⟨fun i => min (x i) (a/b),fun i => ⟨le_min (hx i) ht,le_rfl⟩,le_rfl,
        le_sub_iff_add_le.mpr (tail hn ht bins)⟩⟩
  | cons r rs ih =>
    rw [Bins] at bins
    obtain ⟨u,h,rest⟩ := bins
    have split : (step a b r ⟨true,0,0,0⟩).ok = true ∧ (tot a b rs).ok = true := by
      simpa only [tot,List.foldr_cons,step,Bool.and_true,Bool.and_eq_true] using ok
    obtain ⟨hv,A,a0,bound,hy⟩ := ih rest split.2
    have hw (i) := h.1 i
    refine ⟨fun i => (hw i).trans (sub_nonneg.mp (hv i)), A, a0, ?_, ?_⟩
    · rw [avg_sub] at bound
      simp only [tot] at bound
      simp only [tot,List.foldr_cons,step,Nat.cast_add]
      linarith only [bound,mul_le_mul_of_nonneg_left h.2.2.2.2.1 B.le]
    intro z z0 z1
    have p := reinvest n hb h.2.2.2.1 (cell ha hb hx h split.1) z0 z1
    obtain ⟨⟨y,m,e,f⟩⟩ := join hw hv p (hy z z0 z1)
    rw [avg_sub] at f
    refine ⟨y,m,e.trans ?_,f.trans ?_⟩
    all_goals
      simp only [squareTerms,squareLimits,tot,List.foldr_cons,step,squareBudget,capacityAt,
        List.map_cons,List.sum_cons,Nat.cast_add]
    · exact le_of_eq (by ring)
    · linarith! only [h.2.2.2.2.1]

private theorem choose_rate {a b C G A F : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 ≤ A) (hm : 4*a*A ≤ b*G) (hf : F ≤ G) (hcap : b*F ≤ a*C) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1/4 ∧ 4*a*(A+r*C) ≤ b*G ∧ b*F ≤ 4*a*(A+r*C) := by
  by_cases h : b*F ≤ 4*a*A
  · exact ⟨0,le_rfl,by norm_num,by simpa using hm,by simpa using h⟩
  have cp : 0 < 4*a*C := by linarith only [hcap,h,mul_nonneg ha.le h0]
  have e := div_mul_cancel₀ (b*F-4*a*A) cp.ne'
  refine ⟨(b*F-4*a*A)/(4*a*C),div_nonneg (by linarith) cp.le,
    (div_le_iff₀ cp).mpr (by linarith only [hcap,mul_nonneg ha.le h0]),?_,?_⟩
  · linarith only [e,mul_le_mul_of_nonneg_left hf hb.le]
  · linarith only [e]

/-- At threshold n/70 the fraction r transferred to heavy paths saves
at least (7/4)·(n/70)·r times the capped mean on the diagonal. -/
def savingAt (n a b : ℕ) (rows : List ℕ) (g : ℕ) :=
  n * min g (a*capacityAt n a b rows * 2^36 / b) / 160

theorem savingAt_le {n : ℕ} (hn : n ≤ 70) (a b : ℕ) (rows : List ℕ) (g : ℕ) :
    savingAt n a b rows g ≤ g := by
  unfold savingAt
  have e := Nat.mul_le_mul (hn.trans (by decide : 70 ≤ 160))
    (min_le_left g (a*capacityAt n a b rows * 2^36 / b))
  omega

private theorem scale (n : ℕ) {a b g : ℕ} {rs : List ℕ} {A : ℚ}
    (ha : 0 < (a:ℚ)) (hb : 0 < (b:ℚ)) (h0 : 0 ≤ A)
    (hm : 4*a*A ≤ b*((g:ℚ)/2^36)) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1/4 ∧ 4*a*(A+r*capacityAt n a b rs) ≤ b*((g:ℚ)/2^36) ∧
      (savingAt n a b rs g:ℚ)/2^36 ≤ (n:ℚ)/40*(a/b)*(A+r*capacityAt n a b rs) := by
  let c := capacityAt n a b rs
  let v := min g (a*c*2^36 / b)
  have f : (v:ℚ)/2^36 ≤ (g:ℚ)/2^36 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
  have cap : (b:ℚ)*((v:ℚ)/2^36) ≤ a*c := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.mul_le_mul_right b (min_le_right g (a*c*2^36 / b))).trans
      (Nat.div_mul_le_self _ _)
  have cost : (savingAt n a b rs g:ℚ)*160 ≤ n*v := by
    exact_mod_cast Nat.div_mul_le_self (n*v) 160
  obtain ⟨r,z,t,bd,k⟩ := choose_rate ha hb h0 hm f cap
  refine ⟨r,z,t,bd,?_⟩
  change _ ≤ (n:ℚ)/40*((a:ℚ)/b)*(A+r*c)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℚ) n),
    mul_le_mul_of_nonneg_left cost hb.le]

open Loss (units)

/-- Keep the published heavy bound while obtaining a new diagonal.
The cap on every light value preserves all off-diagonal deductions. -/
theorem allocate_at {n : ℕ} (hn : n ≤ 70) {a b h l : ℕ} {s : Source}
    (hc : clip a b s.sec s.mean h l s.bins = true) (hx : ∀ i, 0 ≤ x i)
    (f : Marginal.Inputs x s) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i ∧ y i ≤ min (x i) (a/b)) ∧
      umean ι (fun i => x i - y i) ≤ units 200 s.mean ∧
      umean ι (fun i => x i - y i) ≤ units 196 (tot a b s.bins).h +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) * b / (4*a) ∧
      umean ι (Marginal.sq y) ≤ units 196 (squareBudget a b s.bins) +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) -
        units 232 (savingAt n a b s.bins (s.sec - (tot a b s.bins).v * 2^36)) := by
  obtain ⟨hm,hv,bins⟩ := f
  simp only [clip,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ok,ha⟩,hb⟩,hs⟩,_⟩,_⟩ := hc
  obtain ⟨_,A,a0,m,all⟩ := reserve hn ha hb hx bins ok
  have ap : (0 : ℚ) < a := by exact_mod_cast ha
  have bp : (0 : ℚ) < b := by exact_mod_cast hb
  change (tot a b s.bins).v * 2^36 ≤ s.sec at hs
  let g := s.sec - (tot a b s.bins).v * 2^36
  have e : avg (uniform ι) (Marginal.sq x) - (tot a b s.bins).v ≤ (g:ℚ)/2^36 := by
    unfold units at hv
    unfold g
    rw [uniform_eq,Nat.cast_sub hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [hv]
  obtain ⟨r,z,t,bd,k⟩ := scale n (rs := s.bins) ap bp a0 (m.trans (mul_le_mul_of_nonneg_left e bp.le))
  obtain ⟨⟨y,p,h',l'⟩⟩ := all r z t
  refine ⟨y,p,(umean_mono fun i => sub_le_self _ (p i).1).trans hm,?_⟩
  rw [uniform_eq] at h' l'
  unfold g at bd k e
  unfold units
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [bd,mul_le_mul_of_nonneg_left h' ap.le]
  · linarith only [l',e,k]


/-- Original 6/7 threshold for the two-book calculation. -/
abbrev room := roomAt 60
abbrev capacity := capacityAt 60
abbrev saving := savingAt 60

theorem saving_le (a b : ℕ) (rows : List ℕ) (g : ℕ) : saving a b rows g ≤ g :=
  savingAt_le (by decide : 60 ≤ 70) a b rows g

theorem allocate_reserve {a b h l : ℕ} {s : Source}
    (hc : clip a b s.sec s.mean h l s.bins = true) (hx : ∀ i, 0 ≤ x i)
    (f : Marginal.Inputs x s) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i ∧ y i ≤ min (x i) (a/b)) ∧
      umean ι (fun i => x i - y i) ≤ units 200 s.mean ∧
      umean ι (fun i => x i - y i) ≤ units 196 (tot a b s.bins).h +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) * b / (4*a) ∧
      umean ι (Marginal.sq y) ≤ units 196 (squareBudget a b s.bins) +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) -
        units 232 (saving a b s.bins (s.sec - (tot a b s.bins).v * 2^36)) :=
  allocate_at (by decide : 60 ≤ 70) hc hx f

theorem allocate_square {a b h l : ℕ} {s : Source}
    (hc : clip a b s.sec s.mean h l s.bins = true) (hx : ∀ i, 0 ≤ x i)
    (f : Marginal.Inputs x s) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i ∧ y i ≤ min (x i) (a/b)) ∧
      umean ι (fun i => x i - y i) ≤ units 200 s.mean ∧
      umean ι (fun i => x i - y i) ≤ units 196 (tot a b s.bins).h +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) * b / (4*a) ∧
      umean ι (Marginal.sq y) ≤ units 196 (squareBudget a b s.bins) +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) := by
  obtain ⟨y,p,m,hv,l'⟩ := allocate_reserve hc hx f
  refine ⟨y,p,m,hv,l'.trans (sub_le_self _ ?_)⟩
  unfold units
  positivity

/- Preserve the original linear allowance for existing table checks. -/
def limits (a b p m v r : ℕ) :=
  let H := min (min (up (b*(v+err)) (4*a)) (m+err)) (up (b*(m+err)+r-a*p) (2*b))
  let L := min (min (v+err) (up (p*a*a) (b*b))) (up ((m+err)*a) b)
  (H,min L (min (up (a*(m+err-H)) b) (up ((v+err)*(m+err-H)) (m+err))))

def terms (a b r : ℕ) :=
  limits a b (r % 2^200 + err) ((r >>> 200) % 2^200) ((r >>> 400) % 2^200) (r >>> 600)
def reduced (a b r : ℕ) := (terms a b r).2

def budget (a b : ℕ) (rows : List ℕ) := (rows.map (reduced a b)).sum

private theorem up_square_le (v d s : ℕ) (hd : d ≤ s) (hs : 0 < s) :
    up (v*d^2) (s^2) ≤ up (v*d) s := by
  have b := (up_bounds (v*d) s hs).1
  have z : v*d ≤ up (v*d) s * s := by
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hs : (0:ℚ) < s)).mp b
  have a : v*d^2 ≤ up (v*d) s * s^2 := by
    simp only [pow_two,← mul_assoc]
    exact Nat.mul_le_mul z hd
  unfold up at *
  apply (Nat.div_le_iff_le_mul (by positivity)).mpr
  omega

theorem squareBudget_le (a b : ℕ) (rows : List ℕ) :
    squareBudget a b rows ≤ budget a b rows := by
  induction rows with
  | nil => simp only [squareBudget,budget,List.map_nil,le_refl]
  | cons r rs ih =>
    simp only [squareBudget,budget,List.map_cons,List.sum_cons]
    refine Nat.add_le_add (min_le_min le_rfl (min_le_min le_rfl ?_)) ih
    exact up_square_le _ _ _ (Nat.sub_le _ _) (Nat.add_pos_right _ (by decide : 0 < err))

theorem allocate {a b h l : ℕ} {s : Source}
    (hc : clip a b s.sec s.mean h l s.bins = true) (hx : ∀ i, 0 ≤ x i)
    (f : Marginal.Inputs x s) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i ∧ y i ≤ min (x i) (a/b)) ∧
      umean ι (fun i => x i - y i) ≤ units 200 s.mean ∧
      umean ι (fun i => x i - y i) ≤ units 196 (tot a b s.bins).h +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) * b / (4*a) ∧
      umean ι (Marginal.sq y) ≤ units 196 (budget a b s.bins) +
        units 232 (s.sec - (tot a b s.bins).v * 2^36) := by
  obtain ⟨y,p,m,hv,l'⟩ := allocate_square hc hx f
  refine ⟨y,p,m,hv,l'.trans (add_le_add ?_ le_rfl)⟩
  unfold units
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (squareBudget_le _ _ _)) (by positivity)

/-- Pool the product and mass numerators over precisely the classes
with positive credit. Both sums use the same test. -/
def pool (a b : ℕ) (rows : List ℕ) : ℕ × ℕ :=
  rows.foldr (fun r v =>
    let m := r % 2^264
    let p := r >>> 264
    if p*(a*a) < m*(b*b) then (m+v.1,p+v.2) else v) (0,0)

theorem pool_credit (a b : ℕ) (rows : List ℕ) (hb : 0 < b) :
    Loss.total a b rows = units 256 (pool a b rows).1 -
      ((a:ℚ)/b)^2 * units 256 (pool a b rows).2 := by
  induction rows with
  | nil => simp [pool,Loss.total,units]
  | cons r rs ih =>
    change Loss.credit a b r + Loss.total a b rs = _
    rw [ih]
    let m := r % 2^264
    let p := r >>> 264
    have test : 0 < units 256 m - ((a:ℚ)/b)^2 * units 256 p ↔ p*(a*a) < m*(b*b) := by
      have B : (0:ℚ) < b := by exact_mod_cast hb
      rw [sub_pos]
      unfold units
      field_simp
      rw [pow_two,pow_two]
      exact_mod_cast (show a*a*p < b*b*m ↔ p*(a*a) < m*(b*b) by rw [mul_comm (a*a),mul_comm (b*b)])
    change max 0 (units 256 m - ((a:ℚ)/b)^2 * units 256 p) + _ = _
    unfold pool
    rw [List.foldr_cons]
    by_cases h : p*(a*a) < m*(b*b)
    · rw [max_eq_right (test.mpr h).le,if_pos h]
      simp only [units,Nat.cast_add]
      ring
    · rw [max_eq_left (le_of_not_gt (mt test.mp h)),if_neg h,zero_add]

/-- A single product integral P and mass B can certify the whole list.
The bound on L can use fractional restrictions of the path pairs. -/
theorem pool_le {a b : ℕ} {rows : List ℕ} (hb : 0 < b) {P B L : ℚ}
    (prod : units 256 (pool a b rows).1 ≤ P)
    (mass : B ≤ units 256 (pool a b rows).2)
    (cost : P - ((a:ℚ)/b)^2 * B ≤ L) :
    Loss.total a b rows ≤ L := by
  rw [pool_credit a b rows hb]
  exact (sub_le_sub prod (mul_le_mul_of_nonneg_left mass (sq_nonneg _))).trans cost

end
end ShrincsGolfCandidate.J9.Adjust

/-! Compare the high-load tails on the two books. A uniform extra choice
can supply the first two rounds of a U16 target on the U32 book.
From round two on the owners and the books already agree. -/
namespace ShrincsGolfCandidate.J9.Prefix
open CodeW
noncomputable section
set_option maxHeartbeats 450000

private theorem owners (c : Choice) (r : ℕ) (hr : 2 ≤ r) :
    owner 32 c r = owner 16 c r := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [owner,show 0 < 15 by decide,show 1 < 15 by decide,dif_pos,child,
      show 2 ^ roundL 0 = 16 by rfl,show 2 ^ roundL 1 = 16 by rfl]
    omega
  | succ r _ ih =>
    conv_lhs => rw [owner]
    conv_rhs => rw [owner]
    rw [ih]

private abbrev Head := Fin 64 × Fin 16 × Fin 16 × Fin 512 × Fin 512

private def head (t : Choice) : Head := (t.u,t.lf 0,t.lf 1,t.wd 0,t.wd 1)

private theorem lift {S T : Set Choice} {t a : Choice} (st : S ⊆ T)
    (ha : a ∈ T) (e : head a = head t) (h : Route.coveredD 16 S t) :
    Route.coveredD 32 T t := by
  have u : a.u = t.u := congrArg (fun z : Head => z.1) e
  have l0 : a.lf ⟨0,by decide⟩ = t.lf ⟨0,by decide⟩ := congrArg (fun z : Head => z.2.1) e
  have l1 : a.lf ⟨1,by decide⟩ = t.lf ⟨1,by decide⟩ := congrArg (fun z : Head => z.2.2.1) e
  have w0 : a.wd ⟨0,by decide⟩ = t.wd ⟨0,by decide⟩ := congrArg (fun z : Head => z.2.2.2.1) e
  have w1 : a.wd ⟨1,by decide⟩ = t.wd ⟨1,by decide⟩ := congrArg (fun z : Head => z.2.2.2.2) e
  have firstTwo (r : ℕ) (hr : r < 2) : owner 32 a r = owner 32 t r ∧
      a.leaf r = t.leaf r ∧ a.digitsAt 32 r = t.digitsAt 32 r := by
    interval_cases r <;>
      simp only [Choice.leaf, Choice.digitsAt, owner, show 0 < 15 by decide,
        show 1 < 15 by decide,dif_pos,u,l0,l1,w0,w1,and_self]
  have proj (r : ℕ) (hr : 2 ≤ r) :
      opened 16 S r (owner 16 t r) → opened 32 T r (owner 32 t r) := by
    rintro ⟨b,hb,p⟩
    exact ⟨b,st hb,by rwa [owners _ _ hr,owners _ _ hr]⟩
  refine ⟨fun r hr => ?_,fun d hd => ?_⟩
  · rcases lt_or_ge r 2 with small|large
    · obtain ⟨p,l,w⟩ := firstTwo r small
      exact ⟨fun d _ => .inl ⟨a,ha,p,by simp [Route.meets,l,agr,Choice.digitAt,w]⟩,
        .inl ⟨a,ha,p⟩⟩
    refine ⟨fun d hd => ?_,(h.1 r hr).2.imp (proj _ large) (proj _ (by omega))⟩
    rcases (h.1 r hr).1 d hd with ⟨b,hb,p,m⟩ | rest
    · refine .inl ⟨b,st hb,by rwa [owners _ r large,owners _ r large],?_⟩
      simpa only [Route.meets,Choice.digitAt,Choice.digitsAt,digitsAt,wordsAt,
        if_neg (show r ≠ 1 by omega)] using m
    refine .inr fun x hx g k => ?_
    obtain ⟨b,hb,p⟩ := rest x hx g k
    exact ⟨b,st hb,by rwa [owners _ _ (by omega),owners _ _ large]⟩
  · obtain ⟨b,hb,p,m⟩ := h.2 d hd
    exact ⟨b,st hb,by rwa [owners _ 14 (by decide),owners _ 14 (by decide)],m⟩

private def rotate (z : Head) : Equiv.Perm Choice :=
  choiceEquiv.trans ((Equiv.prodCongr (Equiv.addRight z.1)
    (Equiv.prodCongr (Equiv.piCongrRight (fun i : Fin 15 =>
      Equiv.addRight (show Fin (2 ^ roundL i) from
        if h : i = 0 then h ▸ z.2.1 else if h : i = 1 then h ▸ z.2.2.1 else 0)))
      (Equiv.piCongrRight (fun i : Fin 15 =>
      Equiv.addRight (show Fin (roundN i) from
        if h : i = 0 then h ▸ z.2.2.2.1 else if h : i = 1 then h ▸ z.2.2.2.2 else 0))))).trans
    choiceEquiv.symm)

private theorem rotate_head (a t : Choice) :
    head (rotate (head t - head a) a) = head t := by
  change (a.u + (t.u - a.u),a.lf 0 + (t.lf 0 - a.lf 0),a.lf 1 + (t.lf 1 - a.lf 1),
    a.wd 0 + (t.wd 0 - a.wd 0),a.wd 1 + (t.wd 1 - a.wd 1)) = _
  simp only [add_sub_cancel]; rfl

private theorem one_le {A : Type} [Fintype A] (g : A → ℚ) (z : A)
    (nn : ∀ i, 0 ≤ g i) (h : g z = 1) : 1 ≤ ∑ i, g i :=
  h.ge.trans (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ z))

private theorem hit (t : Choice) (f : Choice → ℚ) (hf : ∀ a, 0 ≤ f a)
    (he : ∀ a, head a = head t → f a = 1) :
    1 ≤ 2^32 * umean Choice f := by
  have each (a : Choice) : 1 ≤ ∑ z : Head, f (rotate z a) := by
    exact one_le (fun z => f (rotate z a)) (head t - head a) (fun _ => hf _) (he _ (rotate_head a t))
  have b := umean_mono (A := Choice) (f := fun _ => 1) (g := fun a => ∑ z : Head, f (rotate z a)) each
  rw [umean_const,umean_sum] at b
  simp only [umean_equiv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b
  rw [show Fintype.card Head = 2^32 by simp only [Head,Fintype.card_prod,Fintype.card_fin]; decide] at b
  push_cast at b
  exact b

open scoped Classical in
private def hitInd (t : Choice) (n : ℕ) (H : Fin n → Choice) : ℚ :=
  if ∃ i, head (H i) = head t then 1 else 0

private theorem multiple (t : Choice) (n : ℕ) (hn : n ≤ 2^32) :
    (n:ℚ) / 2^33 ≤ umean _ (hitInd t n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_div]
    exact umean_nonneg fun _ => by unfold hitInd; split <;> norm_num
  | succ n ih =>
    let added := fun (H : Fin n → Choice) (a : Choice) =>
      hitInd t (n+1) (Fin.consEquiv (fun _ => Choice) (a,H))
    have step (H : Fin n → Choice) : 1 + (2^32-1)*hitInd t n H ≤
        2^32 * umean Choice (added H) := by
      by_cases good : ∃ i, head (H i) = head t
      · have val : added H = fun _ => 1 := by
          funext a
          obtain ⟨i,hi⟩ := good
          apply if_pos
          exact ⟨i.succ,by simpa only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_succ] using hi⟩
        rw [val,umean_const,hitInd,if_pos good]
        norm_num
      rw [hitInd,if_neg good,mul_zero,add_zero]
      refine hit t _ (fun a => by unfold added hitInd; split <;> norm_num) (fun a h => ?_)
      apply if_pos
      exact ⟨0,by simpa only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero] using h⟩
    have e := umean_mono step
    rw [umean_add,umean_const,umean_mul_left,umean_mul_left] at e
    rw [← umean_equiv (Fin.consEquiv (fun _ => Choice)),umean_prod,Fire.umean_comm]
    have lim : (n:ℚ) ≤ 2^32 := by exact_mod_cast (show n ≤ 2^32 by omega)
    rw [Nat.cast_succ]
    change _ ≤ umean _ (fun H => umean Choice (added H))
    linarith only [e,lim,ih (by omega)]

/-- Append independent uniform choices. A single matching prefix is
enough, with no restriction on the other choices or on repeated draws. -/
theorem direct_mean (q n : ℕ) (hn : n ≤ 2^32) :
    ((n:ℚ) / 2^33) * avgSig q (Route.covDir 16) ≤ avgSig (q+n) (Route.covDir 32) := by
  classical
  unfold avgSig
  rw [← umean_equiv (Fin.appendEquiv q n),umean_prod,← umean_mul_left]
  refine umean_mono fun H => ?_
  unfold Route.covDir
  rw [Fire.umean_comm,← umean_mul_left]
  refine umean_mono fun t => ?_
  split
  next h =>
    rw [mul_one]
    refine (multiple t n hn).trans (umean_mono fun G => ?_)
    unfold hitInd
    split
    next good =>
      obtain ⟨i,e⟩ := good
      refine (if_pos (lift ?_ ?_ e h)).ge
      · rintro _ ⟨j,rfl⟩
        exact ⟨Fin.castAdd n j,by simp [Fin.appendEquiv]⟩
      · exact ⟨Fin.natAdd q i,by simp [Fin.appendEquiv]⟩
    split <;> norm_num
  rw [mul_zero]
  exact umean_nonneg fun _ => by split <;> norm_num

theorem sixteen (q : ℕ) :
    avgSig q (Route.covDir 16) ≤ 2^29 * avgSig (q+16) (Route.covDir 32) := by
  have h := direct_mean q 16 (by decide)
  norm_num at h
  linarith only [h]

end
end ShrincsGolfCandidate.J9.Prefix
