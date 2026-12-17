import ShrincsGolfCandidate.Match.J7Sec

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
