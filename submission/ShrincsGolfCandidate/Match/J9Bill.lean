import ShrincsGolfCandidate.Match.J9Window
import ShrincsGolfCandidate.Match.J7Sec

/-! Inlined from `ShrincsGolfCandidate.Match.J8Sec` (entry-count cut, TOP-C). -/
section
/-! Discharge the four budget intervals with the same survival floor.
The G–O rows require only a key law and the cap for that budget. -/
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769 S2769.Scheme S2769.Red
open S2795.Transfer
open S2769.Security (cE covL Q_MIN FailLaw IsKey alive ofQ)
open J7 (Env Simulation windowCost)
open scoped ENNReal

def WinBillJ8 (capOf : ℕ → ℕ) : Prop :=
  ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2^127 → ∀ σ : ProbComp Env, FailLaw σ Env.fails →
    windowCost (capOf Q) Q (expectedValue σ fun e => J4.tapeMean Q (capOf Q) e.P) ≤
      (Q : ℝ≥0∞) / 2^127

theorem winBillJ8_of_tape (capOf : ℕ → ℕ)
    (h : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2^127 →
      ∀ {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params),
        FailLaw σ fails → (∀ a, IsKey (alive (fails a)) (P a)) →
        windowCost (capOf Q) Q (expectedValue σ fun a =>
          expectedValue (sampleList (P a).dist (ShrincsGolf.LIFETIME + capOf Q)) fun t =>
            PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE (Ycov (P a) covL t) - PkE.nS)) ^ Q)) ≤
          (Q : ℝ≥0∞) / 2^127) :
    WinBillJ8 capOf :=
  fun Q hl hh σ hF => h Q hl hh σ Env.fails Env.P hF Env.key

section
variable (sim : Simulation)
include sim

theorem ideal_secure_j8 (capOf : ℕ → ℕ) (hW : WinBillJ8 capOf) :
    IdealSecure (sizes := Sizes69) idealProgram := by
  refine J6.ideal_secure_j6_of_windows openAns R1.openView sim.guesses sim.small sim.reduction ?_
  intro adv Q hl hh
  obtain ⟨σ,hF,h⟩ := J7.window_bound sim adv Q (capOf Q) hl hh
  exact h.trans (hW Q hl hh σ hF)

end
end ShrincsGolfCandidate.J8
end


namespace ShrincsGolfCandidate.J9

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769 S2769.Scheme S2769.Red
open S2769.SaltCore (Salt)
open S2769.Security (FailLaw IsKey alive)
open S2769.Security (cE covL Q_MIN ofQ ofQ_add ofQ_mul ofQ_nat ofQ_mono)
open scoped ENNReal

set_option exponentiation.threshold 512

structure Window.MaxFacts (w : Window) : Prop where
  strong : ∀ {S P}, S2769.Security.IsKey S P → KeyW.Sheet.Zm ≤ KeyW.wgt S →
    MaxFormHyp P covL ShrincsGolf.LIFETIME w.cap cE (ofQ (Match2769.c + w.excess))
  weak : ∀ {S P}, S2769.Security.IsKey S P → KeyW.Sheet.Zw ≤ KeyW.wgt S →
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
    (hF : FailLaw σ fails) (hk : ∀ a, IsKey (alive (fails a)) (P a)) :
    (expectedValue σ fun a => tapeCost (P a) w.cap Q) ≤
      (1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (Q * w.tapeRate) + 2 * ofQ (1 / 2 ^ 160) := by
  obtain ⟨hs, hl⟩ := KeyW.Security.alive_tail σ fails hF
  exact KeyW.Security.twoTier_avg σ (fun x => tapeCost (P x) w.cap Q)
    (fun x => KeyW.wgt (alive (fails x)))
    (fun x h => tapeRate_le_window v (f.strong (hk x) h) hlo)
    (fun x h => weak_winJ8 (f.weak (hk x) h) hw Q)
    (fun x => tapeCost_le_two (P x) _ _ (hhi.trans v.hi_le)) hs hl

def tier : ℚ := 1 + 5 * (1 / 2 ^ 24)
def halfRate : ℚ := Match2769.half + 1 / 2 ^ 24 * (3 / 2 * Match2769.c)
def residual : ℚ := 3 * (1 / 2 ^ 160) + 1 / 2 ^ 366 + 33 / 10 / 2 ^ 130
def bias : ℚ := 1 + 1 / 2 ^ 80

def Window.slope (w : Window) : ℚ :=
  tier * (w.tapeRate + w.earlyRate (J7.m2Cap92 w.cap)) + halfRate + 1 / 2 ^ 178

/-- Fixed charges are amortized at the lower endpoint of the same window. -/
def Window.Closes (w : Window) : Prop :=
  bias * (w.slope + residual / w.lo) + floorQ / w.lo ≤ 1 / 2 ^ 127

/-- All obligations for a row reduce to rational comparisons and natural endpoint checks. -/
structure Window.Numeric (w : Window) (B : ℚ) : Prop extends w.Valid where
  max_bound : B + CodeW.Sheet.fire ≤ Match2769.c + w.excess
  weak_bound : 3 * Match2769.c ≤ 5 * w.tapeRate
  closing : bias * (w.slope + residual / w.lo) + floorQ / w.lo ≤ 1 / 2 ^ 127

private theorem close_scalar {w : Window} (v : w.Valid) (hc : w.Closes) {Q : ℕ}
    (hlo : w.lo ≤ Q) :
    bias * (Q * w.slope + residual) + floorQ ≤ Q * (1 / 2 ^ 127) := by
  have h0 : (0 : ℚ) < w.lo := by exact_mod_cast v.lo_pos
  have hl : (w.lo : ℚ) ≤ Q := by exact_mod_cast hlo
  have amort (a : ℚ) (ha : 0 ≤ a) : a ≤ Q * (a / w.lo) := by
    rw [mul_div_assoc', le_div_iff₀ h0, mul_comm]; exact mul_le_mul_of_nonneg_right hl ha
  have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg Q)
  calc _ ≤ bias * (Q * w.slope + Q * (residual / w.lo)) + Q * (floorQ / w.lo) := by
              gcongr <;> first | exact amort _ (by norm_num [residual, floorQ]) | norm_num [bias]
       _ = Q * (bias * (w.slope + residual / w.lo) + floorQ / w.lo) := by ring
       _ ≤ _ := h

theorem close_window {w : Window} (v : w.Valid) (f : w.MaxFacts)
    (hw : 3 * Match2769.c ≤ 5 * w.tapeRate) (hc : w.Closes)
    {Q : ℕ} (hlo : w.lo ≤ Q) (hhi : Q ≤ w.hi)
    {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params)
    (hF : FailLaw σ fails) (hk : ∀ a, IsKey (alive (fails a)) (P a)) :
    S2795.Red.BIAS *
      ((expectedValue σ fun a => tapeCost (P a) w.cap Q) +
        ((1 + 5 * ofQ (1 / 2 ^ 24)) * J7.earlyStrongCap w.cap Q + ofQ (1 / 2 ^ 160)) +
        ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
          ofQ (1 / 2 ^ 366)) + (Q : ℝ≥0∞) * ofQ (1 / 2 ^ 178) + ofQ (33 / 10 / 2 ^ 130)) +
      ofQ floorQ ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  have hT := tapeRate_nonneg v
  have hE := earlyRate_nonneg v (J7.m2Cap92_nonneg w.cap)
  have hhalf : 0 ≤ Match2769.half := S2769.Security.numbers.2.1
  have hC : 0 ≤ Match2769.c := KeyW.Security.charges_c.1
  have hp : (0 : ℚ) ≤ 1 / 2 ^ 24 := by positivity
  have htier : 0 ≤ tier := by unfold tier; positivity
  have hh : 0 ≤ halfRate := by unfold halfRate; positivity
  have hs : 0 ≤ w.slope := by unfold Window.slope; positivity
  have hr : 0 ≤ residual := by unfold residual; positivity
  have hb : 0 ≤ bias := by unfold bias; positivity
  have hav := averageTape v f hw hlo hhi σ fails P hF hk
  have hea := earlyCap_le_rate92 v hlo hhi (le_refl _)
  have h := ofQ_mono (close_scalar v hc hlo)
  rw [ofQ_add (by positivity) (by norm_num [floorQ]), ofQ_mul hb, ofQ_add (by positivity) hr,
    ofQ_mul (Nat.cast_nonneg Q), ofQ_nat, ofQ_mul (Nat.cast_nonneg Q), ofQ_nat,
    KeyW.Security.ofQ_pow_inv, ← div_eq_mul_inv] at h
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
  refine (add_le_add (add_le_add (add_le_add (add_le_add hav
    (add_le_add (mul_le_mul' le_rfl hea) le_rfl)) le_rfl) le_rfl) le_rfl).trans_eq ?_
  rw [Window.slope, ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) hh, ofQ_mul htier, ofQ_add hT hE, ht,
    halfRate, ofQ_add hhalf (by positivity), ofQ_mul hp,
    residual, ofQ_add (by positivity) (by positivity), ofQ_add (by positivity) (by positivity),
    ofQ_mul (by norm_num : (0 : ℚ) ≤ 3), h2,
    ofQ_mul (Nat.cast_nonneg Q), ofQ_mul (Nat.cast_nonneg Q), ofQ_nat]
  ring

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

end ShrincsGolfCandidate.J9
