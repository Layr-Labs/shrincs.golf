import ShrincsGolfCandidate.S2795.RedDetRun
import ShrincsGolfCandidate.S2795.Infra

/-! # Active detached-game helpers -/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer

def within (Q : Nat) (r : Bool × Nat) : ProbComp Bool := pure (decide (r.1 = true ∧ r.2 ≤ Q))

theorem within_prob (Q : Nat) (m : ProbComp (Bool × Nat)) : Pr[= true | m >>= within Q] = Pr[fun r => r.1 = true ∧ r.2 ≤ Q | m] := by
  rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  by_cases hx : x.1 = true ∧ x.2 ≤ Q <;> simp [within, hx]

theorem exists_cover {ι : Type} [Finite ι] (f : ι → Finset Query) : ∃ D, ∀ i, f i ⊆ D := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨Finset.univ.biUnion f, fun i => Finset.subset_biUnion_of_mem f (Finset.mem_univ i)⟩

theorem sim_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) : simulateQ (fixed h) (liftM p : OracleComp World α) = pure (evalWithAnswerFn h p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftM_bind]
    exact (sim_hash h q _).trans (ih (h q))

end ShrincsGolfCandidate.S2795.Red
