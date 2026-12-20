-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.RedMain
import ShrincsGolfCandidate.Match.J8Bill

/-! The table supplies a bound on the digest tape. The early-hit observer
may depend on both the environment and the independent external hash table. -/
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
open S2769 (GoodDigest)
open S2769.Red
open PkJ (RowFailLaw rowAlive)
open S2769.Security (Q_MIN)
open S54 (Env Observer coverageParams projectedCost earlyMean realCost realCost_mono)
open scoped ENNReal

/-- Only the digest law and failure law are needed to bound the tape mean. -/
def WinBillJ8 (cap : ℕ → ℕ) : Prop :=
  ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2^127 → ∀ {α : Type} (σ : ProbComp α)
    (fails : α → Set (Fin 4 × Nat)) (P : α → S54.Params GoodDigest),
    RowFailLaw σ fails → (∀ a, S54.IsKey (rowAlive (fails a)) (P a)) →
    J7.windowCost (cap Q) Q (expectedValue σ fun a => J4.tapeMean Q (cap Q) (coverageParams (P a))) ≤
      (Q : ℝ≥0∞) / 2^127

theorem winBillJ8_of_tape (cap : ℕ → ℕ)
    (h : ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2^127 →
      ∀ {α : Type} (σ : ProbComp α) (fails : α → Set (Fin 4 × Nat)) (P : α → J4.Params),
        RowFailLaw σ fails → (∀ a, S54.ReferenceKey (rowAlive (fails a)) (P a)) →
        J7.windowCost (cap Q) Q (expectedValue σ fun a => J4.tapeMean Q (cap Q) (P a)) ≤
          (Q : ℝ≥0∞) / 2^127) :
    WinBillJ8 cap :=
  fun Q hl hh _ σ fails P hf hp => h Q hl hh σ fails (coverageParams ∘ P) hf
    (fun a => (hp a).coverage)

section
variable {cap : ℕ → ℕ} (half : J4.HalfFacts)
  (moments : ∀ Q, Q_MIN ≤ Q → Q ≤ 2^127 → J7.Moments (cap Q))
  (bill : WinBillJ8 cap)
include half moments bill

end
end ShrincsGolfCandidate.J8
