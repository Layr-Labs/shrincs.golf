-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedMain
import ShrincsGolfCandidate.Match.J8Bill
set_option debug.skipKernelTC true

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
open S2769.Red
open PkJ (RowFailLaw rowAlive)
open S2769.Security (Q_MIN)
open S54 (Env Observer coverageParams projectedCost earlyMean realCost realCost_mono)
open scoped ENNReal

/-- Only the digest law and failure law are needed to bound the tape mean. -/
def WinBillJ8 (cap : ℕ → ℕ) : Prop :=
  ∀ Q : ℕ, Q_MIN ≤ Q → Q ≤ 2^127 → ∀ {α : Type} (σ : ProbComp α)
    (fails : α → Set (Fin 4 × Nat)) (P : α → S54.Params S2769.PairedVerify.Item),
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

/-- The projection at one budget uses only the moment at the selected cap. -/
theorem projectedCost_le_of_early {α τ : Type} (σ : ProbComp α) (key : α → Env) (tables : ProbComp τ)
    (A : α → τ → Observer) (hF : RowFailLaw σ (Env.fails ∘ key))
    {Q N : ℕ} (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) (half : J4.HalfFacts)
    (bound : J7.Moments N ∨ J7.UniformEarly N Q) :
    realCost (projectedCost σ key tables A Q N + (Extra.charge Q + J7.tierTail)) ≤
      J7.windowCost N Q (expectedValue σ fun e => J4.tapeMean Q N (coverageParams (key e).P)) := by
  have he : (expectedValue σ fun e => expectedValue tables fun t =>
      earlyMean Q N (key e) (A e t)) ≤ earlyBill N Q := by
    rw [ev_swap]
    refine le_trans ?_ (ev_const tables (earlyBill N Q)).le
    exact expectedValue_mono _ fun t =>
      J7.earlyMean_le_of σ (Env.fails ∘ key) (Env.P ∘ key) hF
        (fun e => (key e).key) Q hh (fun e => A e t) bound
  have hc := J4.halfCost_mean_le_explicit half σ (Env.fails ∘ key)
    (fun e => coverageParams (key e).P) hF (fun e => (key e).key.digest) Q
  exact realCost_mono (add_le_add
    (add_le_add (add_le_add le_rfl he) (add_le_add hc le_rfl)) (J7.corrections_le hl))

theorem projectedCost_le_window {α τ : Type} (σ : ProbComp α) (key : α → Env) (tables : ProbComp τ)
    (A : α → τ → Observer) (hF : RowFailLaw σ (Env.fails ∘ key))
    {Q N : ℕ} (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) (half : J4.HalfFacts) (moments : J7.Moments N) :
    realCost (projectedCost σ key tables A Q N + (Extra.charge Q + J7.tierTail)) ≤
      J7.windowCost N Q (expectedValue σ fun e => J4.tapeMean Q N (coverageParams (key e).P)) :=
  projectedCost_le_of_early σ key tables A hF hl hh half (.inl moments)

section
variable {cap : ℕ → ℕ} (half : J4.HalfFacts)
  (moments : ∀ Q, Q_MIN ≤ Q → Q ≤ 2^127 → J7.Moments (cap Q))
  (bill : WinBillJ8 cap)
include half moments bill

theorem projectedCost_le {α τ : Type} (σ : ProbComp α) (key : α → Env) (tables : ProbComp τ)
    (A : α → τ → Observer) (hF : RowFailLaw σ (Env.fails ∘ key))
    {Q : ℕ} (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) :
    realCost (projectedCost σ key tables A Q (cap Q) + (Extra.charge Q + J7.tierTail)) ≤
      (Q : ℝ≥0∞) / 2^127 :=
  (projectedCost_le_window σ key tables A hF hl hh half (moments Q hl hh)).trans
    (bill Q hl hh σ (Env.fails ∘ key) (Env.P ∘ key) hF (fun e => (key e).key))

theorem strideWindows : StrideWindows cap :=
  fun adv D _ hl hh => projectedCost_le half moments bill _ _ _ (S54.observe adv D)
    (S54.failures adv D) hl hh

theorem ideal_secure_j8 : S2795.Transfer.IdealSecure (sizes := Sizes69) pairedProgram :=
  ideal_secure_of_windows (strideWindows half moments bill)

end
end ShrincsGolfCandidate.J8
