import ShrincsGolfCandidate.Match.J8Bill
import ShrincsGolfCandidate.Match.J6Sec

/-! Bound the extra cost by a single rate that can be used in every
signing window, including the two tails outside the strong-key estimate. -/
namespace ShrincsGolfCandidate.J7
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Red
open S2769.Security (Q_MIN Q_KEYGEN ofQ ofQ_nat ofQ_mono ofQ_add ofQ_mul)
open S2795.Red (BIAS)
open S2795.Transfer
open scoped ENNReal

noncomputable def tierTail : ℝ≥0∞ := ofQ (1 / 2^160) + ofQ (1 / 2^367)

theorem corrections_le {Q : ℕ} (h : Q_MIN ≤ Q) :
    J8.Extra.charge Q + tierTail ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^178) := by
  let r : ℚ := 1 / 2^178 - 1 / 2^180
  have hr : 0 ≤ r := by decide +kernel
  have hQ : 0 ≤ (Q : ℚ) := by positivity
  have ha : (1 / 2^160 + 1 / 2^367 : ℚ) ≤ Q_MIN * r := by decide +kernel
  have hb := ofQ_mono (ha.trans (mul_le_mul_of_nonneg_right
    (show (Q_MIN : ℚ) ≤ Q by exact_mod_cast h) hr))
  rw [ofQ_add (by decide +kernel) (by decide +kernel),ofQ_mul hQ,ofQ_nat] at hb
  refine (add_le_add (J6.extra_le ((by decide : Q_KEYGEN ≤ Q_MIN).trans h)) hb).trans ?_
  rw [← mul_add,← ofQ_add (by decide +kernel) hr,show (1 / 2^180 : ℚ) + r = 1 / 2^178 by decide +kernel]

/-- Obligations of the detached game, with no numerical window premise. -/
structure Simulation : Prop where
  guesses : J8.GuessLaws
  reduction : J6.RealBound openAns
  small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    J8.Extra.Replay openAns (J6.noSignAdv adv) Q 0
  replay : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    J8.Extra.Replay openAns adv Q tierTail
  projects : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    Projects openAns adv Q

/-- All charges are inside the real-game multiplicative bias except the
signer's unconditional failure bound. -/
noncomputable def windowCost (cap Q : ℕ) (mean : ℝ≥0∞) :=
  BIAS * (mean + J8.earlyBill cap Q + J8.halfBill Q +
    (Q : ℝ≥0∞) * ofQ (1 / 2^178) + ofQ (33 / 10 / 2^130)) + ofQ (1 / 2^128)

section
variable (sim : Simulation)
include sim

theorem window_bound (adv : Adversary Sizes69) (Q cap : ℕ) (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) :
    ∃ σ : ProbComp Env, S2769.Security.FailLaw σ Env.fails ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        windowCost cap Q (expectedValue σ (fun e => J4.tapeMean Q cap e.P)) := by
  obtain ⟨σ,hF,h⟩ := J8.real_survival_bill_j8_cap J8.R1.openView sim.guesses
    (sim.replay adv Q hl hh) (sim.projects adv Q hl hh) hh cap
  refine ⟨σ,hF,(sim.reduction adv Q).trans ?_⟩
  exact add_le_add (mul_le_mul' le_rfl (add_le_add
    (h.trans (add_le_add le_rfl (corrections_le hl))) le_rfl)) le_rfl

end
end ShrincsGolfCandidate.J7
