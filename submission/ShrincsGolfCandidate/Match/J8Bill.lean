import ShrincsGolfCandidate.Match.J7Bill

/-! The three contributions use different measures. Average the survival
term on the digest tapes, the early and half terms on the key distribution,
and the first-guess exceptions on the original detached execution. -/
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Budgets (extend tableDraw)
open S2769.Security (cE covL ofQ)
open J4 (nS_le_cE one_sub_pow_le_mul tapeMean earlyMean detGameY markedCost)
open J7 (Env Projection Projects accounted priced earlyStrongCap)
open Shared (Opening billed expWith)
open scoped ENNReal
noncomputable section

def earlyBill (cap Q : ℕ) :=
  (1 + 5 * ofQ (1 / 2^24)) * earlyStrongCap cap Q + ofQ (1 / 2^160)

def halfBill (Q : ℕ) :=
  (Q : ℝ≥0∞) * (ofQ Match2769.half + ofQ (1 / 2^24) * ofQ (3 / 2 * Match2769.c)) + ofQ (1 / 2^366)

def strike (x : Plant × CtrTab × DetSt) :=
  ((Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨ Red.SynHit x.1 x.2.2.checks) ∨
    HWin x.1 x.2.1 x.2.2

section
variable {ans : Opening} {adv : Adversary Sizes69} {Q : ℕ} {tail : ℝ≥0∞}

theorem split_bill (view : R1.ViewLaws ans) (guesses : GuessLaws) (replay : Extra.Replay ans adv Q tail) :
    Pr[strike | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) accounted + (Extra.charge Q + tail) := by
  have h0 : Pr[strike | expWith ans Q adv] ≤
      Pr[fun x => billed x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2 | expWith ans Q adv] +
      Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] := by
    refine (probEvent_mono fun x _ h => ?_).trans (probEvent_or_le _ _ _)
    rcases h with hs|hh
    · by_cases hb : billed x.1 x.2.1 x.2.2.checks
      · exact .inl (.inl hb)
      exact .inr ⟨((Shared.extracted _ _ _).mp hs).resolve_left hb,hb⟩
    · exact .inl (.inr hh)
  refine h0.trans ((add_le_add le_rfl (guessChecks_le_split_R1 view guesses replay)).trans ?_)
  rw [probEvent_eq_ev_ind]
  unfold accounted
  simp only [expectedValue_add, add_assoc, le_refl]

theorem priced_survival_core_j8_R1 {D : Finset Query} {σ : ProbComp Env}
    (hQ : Q ≤ 2^127) (h : Projection ans adv Q D σ) (cap : ℕ)
    (valid : ∀ e : Env, J3.Fresh ∅ (priced ans adv e) ∧ J3.Inside D (priced ans adv e)) :
    expectedValue (expWith ans Q adv) accounted ≤
      expectedValue σ (fun e => tapeMean Q cap e.P) + earlyBill cap Q + halfBill Q := by
  refine (J7.projected_mean hQ h).trans (add_le_add ?_
    (add_le_add (J4.halfCost_mean_le_explicit σ Env.fails Env.P h.failures Env.key Q) le_rfl))
  refine (expectedValue_mono σ fun e => J4.table_mean ans adv e.w e.raw e.fib e.tp e.P
    e.key e.skip D Q cap (valid e).1 (valid e).2).trans ?_
  rw [expectedValue_add]
  refine add_le_add le_rfl ?_
  rw [S2795.Red.Gen.ev_swap]
  exact (expectedValue_mono _ fun t => J7.earlyMean_le_cap σ Env.fails Env.P h.failures Env.key
    Q cap hQ (fun e => J3.toAdv (extend D ∅ t) (priced ans adv e))).trans (ev_const _ _).le

/-- Only the tape mean depends on the projected key distribution. In
particular no maximum over tapes is applied to the replay probabilities. -/
theorem real_survival_bill_j8_cap (view : R1.ViewLaws ans) (guesses : GuessLaws)
    (replay : Extra.Replay ans adv Q tail) (proj : Projects ans adv Q) (hQ : Q ≤ 2^127) (cap : ℕ) :
    ∃ σ : ProbComp Env, S2769.Security.FailLaw σ Env.fails ∧
      Pr[strike | expWith ans Q adv] ≤
        expectedValue σ (fun e => tapeMean Q cap e.P) + earlyBill cap Q + halfBill Q +
          (Extra.charge Q + tail) := by
  obtain ⟨D,hD,hv⟩ := J3.exists_player_domain ans adv Q
  obtain ⟨σ,h⟩ := proj D hD
  refine ⟨σ,h.failures,(split_bill view guesses replay).trans
    (add_le_add (priced_survival_core_j8_R1 hQ h cap ?_) le_rfl)⟩
  intro e
  exact hv e.w e.raw e.fib e.tp (J3.checkFlag e.w e.raw (billed e.w e.raw)) (priceR1 e.w)

end

/-- Pointwise comparison against the additive bill on every tape and every `Q`. -/
theorem j8_term_le_additive (Y : ℝ≥0∞) (Q : ℕ) :
    PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q) ≤ (Q : ℝ≥0∞) * max cE Y := by
  calc PkE.nS * (Q : ℝ≥0∞) + (1 - (1 - (max cE Y - PkE.nS)) ^ Q)
      ≤ PkE.nS * (Q : ℝ≥0∞) + (Q : ℝ≥0∞) * (max cE Y - PkE.nS) :=
        add_le_add le_rfl (one_sub_pow_le_mul _ Q)
    _ = (Q : ℝ≥0∞) * (PkE.nS + (max cE Y - PkE.nS)) := by ring
    _ = (Q : ℝ≥0∞) * max cE Y := by rw [add_tsub_cancel_of_le (nS_le_cE.trans (le_max_left _ _))]

end
end ShrincsGolfCandidate.J8
