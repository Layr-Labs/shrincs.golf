-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkReplay
import ShrincsGolfCandidate.S54.Replay
set_option debug.skipKernelTC true

/-! The comparison exchanges canonical, unexamined HT leaf cells with
the detached table. The physical replay bound charges the first unbilled
guess of a hidden pair or unpublished F top in both budget ranges. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN)
open ShrincsGolfCandidate.S2795.Transfer

open S2795.Budgets (tableDraw)
open S54 (Context contexts observe projectedCost realCost realCost_mono)
open scoped ENNReal

/-- The large-budget proof uses one context distribution for all caps. -/
structure StrideSimulation : Prop where
  small : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    J8.Extra.Replay openAns (J6.noSignAdv adv) Q 0
  large : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    ∃ D : Finset Query, ∀ cap : ℕ,
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] ≤
        realCost (projectedCost (contexts adv D) Context.key (tableDraw D) (observe adv D) Q cap +
          (J8.Extra.charge Q + J7.tierTail))

section
variable
  (smallPairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    PairReplay (J6.noSignAdv adv) Q)
  (largePairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    PairReplay adv Q)

include smallPairs largePairs

theorem simulation_of_replay : StrideSimulation where
  small adv Q lo hi := (smallPairs adv Q lo hi).noSign
  large adv Q lo hi := by
    obtain ⟨D,h⟩ := S54.project_of_replay adv Q hi (largePairs adv Q lo hi)
    exact ⟨D,fun cap => (PkJ.reduction adv Q).trans (realCost_mono (h cap))⟩

end

/-- The same physical replay works with and without signing queries. -/
theorem pair_replay (adv : Adversary Sizes69) (Q : Nat) : PairReplay adv Q :=
  Gate38.Joint.Deal.Upper.of_replay adv Q Gate38.Joint.Deal.replay_law

theorem sim : StrideSimulation :=
  simulation_of_replay (fun adv Q _ _ => pair_replay (J6.noSignAdv adv) Q)
    (fun adv Q _ _ => pair_replay adv Q)

/-- Below two key generations the unsigned replay suffices. -/
theorem small_bound (adv : Adversary Sizes69) (Q : Nat) (hq : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment pairedProgram adv] ≤ (Q : ℝ≥0∞) / 2^127 := by
  by_cases h : Q_KEYGEN ≤ Q
  · exact J6.security_below_two_keygen openAns J8.R1.openView guess_laws
      sim.small PkJ.reduction adv Q h hq
  · rw [security_below_keygen adv Q (lt_of_not_ge h)]
    exact bot_le

/-- Numerical obligation on the stride window table, specialized to the
actual failure distribution and observer of the detached reduction. -/
def StrideWindows (cap : ℕ → ℕ) : Prop :=
  ∀ (adv : Adversary Sizes69) (D : Finset Query) (Q : ℕ), Q_MIN ≤ Q → Q ≤ 2^127 →
    realCost (projectedCost (contexts adv D) Context.key (tableDraw D) (observe adv D) Q (cap Q) +
      (J8.Extra.charge Q + J7.tierTail)) ≤ (Q : ℝ≥0∞) / 2^127

theorem ideal_secure_of_stride (simulation : StrideSimulation) {cap : ℕ → ℕ}
    (windows : StrideWindows cap) : IdealSecure (sizes := Sizes69) pairedProgram := by
  refine J6.ideal_secure_j6_of_windows openAns J8.R1.openView guess_laws simulation.small PkJ.reduction ?_
  intro adv Q lo hi
  obtain ⟨D,h⟩ := simulation.large adv Q lo hi
  exact (h _).trans (windows adv D Q lo hi)

section
variable {cap : ℕ → ℕ} (windows : StrideWindows cap)
include windows

theorem ideal_secure_of_windows : IdealSecure (sizes := Sizes69) pairedProgram :=
  ideal_secure_of_stride sim windows

end
end ShrincsGolfCandidate.S2769.Red
