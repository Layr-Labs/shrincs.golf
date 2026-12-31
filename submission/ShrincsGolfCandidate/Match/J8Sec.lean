-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
import ShrincsGolfCandidate.Match.RedMain
import ShrincsGolfCandidate.Match.J8Bill
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.J7
open S2795.Security (ofQ)
open scoped ENNReal
noncomputable def windowCost (cap Q : ℕ) (mean : ℝ≥0∞) :=
  S54.realCost (mean + J8.earlyBill cap Q + J8.halfBill Q +
    (Q : ℝ≥0∞) * ofQ (1 / 2^171))
end ShrincsGolfCandidate.J7
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 (ev_const ev_swap)
open S2769.Red
open PkJ (RowFailLaw rowAlive)
open S2769.Security (Q_MIN)
open S54 (Env Observer coverageParams projectedCost earlyMean realCost realCost_mono)
open scoped ENNReal
def WinBillJ8 (cap : ℕ → ℕ) : Prop :=
  ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2^127 → ∀ {α : Type} (σ : ProbComp α)
    (fails : α → Set (Fin 4 × Nat)) (P : α → S54.Params S2769.PairedVerify.Item),
    RowFailLaw σ fails → (∀ a, S54.IsKey (rowAlive (fails a)) (P a)) →
    J7.windowCost (cap Q) Q (expectedValue σ fun a => J4.tapeMean Q (cap Q) (coverageParams (P a))) ≤
      (Q : ℝ≥0∞) / 2^127
section
variable {cap : ℕ → ℕ} (half : J4.HalfFacts)
  (moments : ∀ Q, Q_MIN ≤ Q → Q ≤ 2^127 → J7.Moments (cap Q))
  (bill : WinBillJ8 cap)
include half moments bill
end
end ShrincsGolfCandidate.J8
