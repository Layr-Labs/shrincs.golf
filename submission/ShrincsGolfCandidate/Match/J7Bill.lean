import ShrincsGolfCandidate.Match.J7Early
import ShrincsGolfCandidate.Match.J4Cert

/-!
# Task J7, Deliverable 1: Cap-parameterized survival bill (`J7Bill.lean`)

Proves `real_survival_bill_cap`, replacing the fixed global cap `EARLY_CAPM` in
`J4.real_survival_bill` with an arbitrary `cap : ℕ` everywhere (the tape mean and
`earlyStrongCap cap Q`), along with:
- `conditional_survival_bill_cap` (same cap generalization of `J4.conditional_survival_bill`),
- `real_survival_bill_cap_earlyCapM_le` (the RHS at `cap = EARLY_CAPM` is `≤` the RHS of
  `J4.real_survival_bill`),
- `mean_tape_eq_noAdv` and `mean_survival_eq_tape` (showing the tape mean in
  `real_survival_bill_cap` is independent of `adv`).
-/

namespace ShrincsGolfCandidate.J7

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 Bgs4.Ext2899.EarlyTail S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr)
open PkJ (PEnv dK decPrm penv)
open S2769.Security (cE covL ofQ)
open J3 (Bound CheckEvent Draws tapes mean outputChecks outputHazard struck_split)
open J4 (PricedRates basePrice repFloor repFloor_ne_top repFloor_add_survivalHazard
  survivalHazard survivalHazard_ne_top real_tablePriced priced_survival_core mean_add_const
  halfBadCharge halfBadCharge_ne_top halfBad_surcharge_le_penv halfCost_mean_le_explicit
  guessOrRepeat_le_bill guessOrRepeat_le_split gBill earlyStrong)
open scoped ENNReal

/-- **Deliverable 1 (`real_survival_bill_cap`)**: the J4/J5 zero-double-counting survival bill
for an arbitrary early cap `cap : ℕ` and any budget `Q ≤ 2 ^ 127`. -/
theorem real_survival_bill_cap (adv : Adversary Sizes69) (Q cap : ℕ) (hQ : Q ≤ 2 ^ 127) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv cap fun w raw z =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * mRep +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
        ofQ (1 / 2 ^ 366)) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core outputChecks (by simp [outputChecks]) basePrice adv Q
    cap repFloor survivalHazard repFloor_ne_top
    (fun w raw z _ => survivalHazard_ne_top w raw z.base z.early)
    (fun w raw z _ => real_tablePriced w raw (by rw [repFloor_add_survivalHazard]; exact le_max_left _ _))
    (fun w raw z _ => by rw [repFloor_add_survivalHazard]; exact le_max_right _ _)
  have hmean : (mean adv cap fun w raw z =>
        repFloor * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) =
      (mean adv cap fun w raw z =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * mRep := by
    rw [← mean_add_const]
    unfold mean; congr 1; funext w; congr 1; funext raw; congr 1; funext z
    unfold repFloor; ring
  rw [hmean] at hcore
  have hsplit : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          (x.2.2.checks.map fun ch => basePrice x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    have h0 : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        Pr[fun x => outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
        Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
      refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
      rcases hx with hs | hh
      · exact ((struck_split _ _ _).1 hs).imp_left Or.inl
      · exact .inl (.inr hh)
    refine h0.trans ((add_le_add le_rfl (guessOrRepeat_le_split adv Q)).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  exact hsplit.trans (add_le_add
    (hcore.trans (add_le_add le_rfl (earlyMean_le_cap adv Q cap hQ D (fun e => e.A adv))))
    ((halfBad_surcharge_le_penv hQ hD).trans (add_le_add (halfCost_mean_le_explicit adv Q D) le_rfl)))

/-- Cap-parameterized conditional survival bill (generalizing `J4.conditional_survival_bill`
to any `cap : ℕ`). -/
theorem conditional_survival_bill_cap (adv : Adversary Sizes69) (Q cap : ℕ) (hQ : Q ≤ 2 ^ 127)
    (gs rp : ℝ≥0∞) (pr : Plant → Query → ℝ≥0∞) (h : Bound)
    (cert : PricedRates adv cap gs rp pr h) :
    Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      (mean adv cap fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * rp +
      ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap cap Q + ofQ (1 / 2 ^ 160)) +
      ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
        ofQ (1 / 2 ^ 366)) := by
  classical
  obtain ⟨D, hD, hcore⟩ := priced_survival_core outputChecks (by simp [outputChecks]) pr adv Q
    cap (gs + rp) h (ENNReal.add_ne_top.2 ⟨cert.gs_ne_top, cert.rp_ne_top⟩)
    cert.h_ne_top cert.table_priced cert.hq_tag
  have hmean : (mean adv cap fun w raw z =>
        (gs + rp) * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) =
      (mean adv cap fun w raw z => gs * (Q : ℝ≥0∞) + (1 - (1 - h w raw z.base z.early) ^ Q)) +
      (Q : ℝ≥0∞) * rp := by
    rw [← mean_add_const]
    unfold mean; congr 1; funext w; congr 1; funext raw; congr 1; funext z
    ring
  rw [hmean] at hcore
  have hguess : Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    let sc : Plant → List GoodDigest → Query → ℝ≥0∞ := fun w sd q => pr w q + halfBadCharge sd
    have hb := guessOrRepeat_le_bill sc
      (fun sd sw w0 w _ q hs => by dsimp only [sc]; rw [cert.pr_seen sd sw w0 w q hs])
      (fun sd sw w0 q hk hc => cert.pr_guess sd sw w0 q hk hc)
      (fun w sd q => ENNReal.add_ne_top.2 ⟨cert.pr_ne_top w q, halfBadCharge_ne_top sd⟩)
      adv Q
    refine hb.trans (le_of_eq ?_)
    rw [← expectedValue_add]
    congr 1; funext x
    unfold gBill
    dsimp only [sc]
    induction x.2.2.checks with
    | nil => simp
    | cons ch l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsplit : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x =>
        ind (outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
          (x.2.2.checks.map fun ch => pr x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
    have h0 : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤
        Pr[fun x => outputChecks x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
        Pr[fun x => J3.guessOrRepeat x.1 x.2.2.checks | detExp Q adv] := by
      refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_or_le _ _ _)
      rcases hx with hs | hh
      · exact ((struck_split _ _ _).1 hs).imp_left Or.inl
      · exact .inl (.inr hh)
    refine h0.trans ((add_le_add le_rfl hguess).trans (le_of_eq ?_))
    rw [probEvent_eq_ev_ind, ← add_assoc, ← expectedValue_add]
  exact hsplit.trans (add_le_add
    (hcore.trans (add_le_add le_rfl (earlyMean_le_cap adv Q cap hQ D (fun e => e.A adv))))
    ((halfBad_surcharge_le_penv hQ hD).trans (add_le_add (halfCost_mean_le_explicit adv Q D) le_rfl)))

/-- At `cap = EARLY_CAPM`, the RHS of `real_survival_bill_cap` is at most the RHS of
`J4.real_survival_bill`. -/
theorem real_survival_bill_cap_earlyCapM_le (adv : Adversary Sizes69) (Q : ℕ) (hQ : Q ≤ 2 ^ 127) :
    (mean adv EARLY_CAPM fun w raw z =>
      fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
    (Q : ℝ≥0∞) * mRep +
    ((1 + 5 * ofQ (1 / 2 ^ 24)) * earlyStrongCap EARLY_CAPM Q + ofQ (1 / 2 ^ 160)) +
    ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
      ofQ (1 / 2 ^ 366)) ≤
    (mean adv EARLY_CAPM fun w raw z =>
      fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) +
    (Q : ℝ≥0∞) * mRep +
    ((1 + 5 * ofQ (1 / 2 ^ 24)) * ofQ (earlyStrong Q) + ofQ (1 / 2 ^ 160)) +
    ((Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2 ^ 24) * ofQ (3 / 2 * Match2769.c)) +
      ofQ (1 / 2 ^ 366)) :=
  add_le_add (add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl (earlyStrongCap_earlyCapM_le Q hQ)) le_rfl)) le_rfl

/-- Any tape-only `J3.mean` drops the adversary-dependent coin tape `TS (cb (prog adv w))` and
equals the direct expectation over `Plant`, `CtrTab`, and `sampleList (LIFETIME + cap)`. -/
theorem mean_tape_eq_noAdv (adv : Adversary Sizes69) (cap : ℕ)
    (F : Plant → CtrTab → List GoodDigest → ℝ≥0∞) :
    (mean adv cap fun w raw z => F w raw (z.base ++ z.early)) =
      expectedValue ($ᵗ Plant) fun w =>
        expectedValue ($ᵗ CtrTab) fun raw =>
          expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + cap)) (F w raw) := by
  unfold mean tapes
  simp only [expectedValue_bind, expectedValue_pure]
  congr 1; funext w; congr 1; funext raw
  have hcat : expectedValue (sampleList (decPrm (dK w raw)).dist ShrincsGolf.LIFETIME) (fun b =>
      expectedValue (sampleList (decPrm (dK w raw)).dist cap) (fun er => F w raw (b ++ er))) =
      expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + cap)) (F w raw) :=
    ev_cat (decPrm (dK w raw)) ShrincsGolf.LIFETIME cap (F w raw)
  simp only [hcat, ev_const]

/-- The survival tape mean in `real_survival_bill_cap` is independent of `adv` and equals the
direct expectation over `($ᵗ Plant)`, `($ᵗ CtrTab)`, and `sampleList (LIFETIME + cap)`. -/
theorem mean_survival_eq_tape (adv : Adversary Sizes69) (Q cap : ℕ) :
    (mean adv cap fun w raw z =>
        fr 1 (2 ^ 256) * (Q : ℝ≥0∞) + (1 - (1 - survivalHazard w raw z.base z.early) ^ Q)) =
      expectedValue ($ᵗ Plant) fun w =>
        expectedValue ($ᵗ CtrTab) fun raw =>
          expectedValue (sampleList (decPrm (dK w raw)).dist (ShrincsGolf.LIFETIME + cap)) fun t =>
            fr 1 (2 ^ 256) * (Q : ℝ≥0∞) +
              (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - repFloor)) ^ Q) :=
  mean_tape_eq_noAdv adv cap fun w raw t =>
    fr 1 (2 ^ 256) * (Q : ℝ≥0∞) +
      (1 - (1 - (max cE (Ycov (decPrm (dK w raw)) covL t) - repFloor)) ^ Q)

end ShrincsGolfCandidate.J7
