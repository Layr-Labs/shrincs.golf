import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Completeness

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.ProbabilityBridge
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871.Spec ShrincsGolfCandidate.F5_2871.Completeness
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The eager finite table spans precisely the one- to six-block admitted requests. -/
abbrev Bounded := ∀ p : Program, ∀ i : Input submission.sizes p,
  AllQueriesBounded (submission.run p i)

theorem honest_bounded 
    (hbnd : Bounded) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.honest sk msg) := by
  unfold Submission.honest
  apply allQueriesBounded_bind (hbnd .keygen sk)
  intro kg
  split
  · apply allQueriesBounded_bind (hbnd .sign (sk, msg))
    intro sg
    split
    · apply allQueriesBounded_bind (hbnd .verify _)
      intro vr
      exact allQueriesBounded_pure _
    · exact allQueriesBounded_pure _
  · exact allQueriesBounded_pure _

theorem every_message_bounded 
    (hbnd : Bounded) (sk : SecretKey) :
    AllQueriesBounded (submission.everyMessageSucceeds sk) := by
  have loop (messages : List Message) (ok : Bool) :
      AllQueriesBounded (forIn messages ok fun msg yes => do
        let result ← submission.honest sk msg
        pure (ForInStep.yield (yes && result.success))) := by
    induction messages generalizing ok with
    | nil => exact allQueriesBounded_pure _
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      exact allQueriesBounded_bind (honest_bounded hbnd sk msg) (fun _ => ih _)
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList true

theorem all_messages_success 
    (sk : SecretKey) (h : Hash)
    (honest : ∀ msg, (evalWithAnswerFn h (submission.honest sk msg)).success = true) :
    evalWithAnswerFn h (submission.everyMessageSucceeds sk) = true := by
  have loop (messages : List Message) :
      evalWithAnswerFn h (forIn messages true fun msg ok => do
        let result ← submission.honest sk msg
        pure (ForInStep.yield (ok && result.success))) = true := by
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-- Use a single random hash table for every message of a key. -/
theorem completeness_of_event (bounded : Bounded) (bad : Hash → SecretKey → Prop)
    (prob : ∀ sk, Pr[fun f => bad (extend ∅ f) sk | drawTable] ≤ FAILURE)
    (honest : ∀ h sk, ¬bad h sk → ∀ m, (evalWithAnswerFn h (submission.honest sk m)).success=true) :
    submission.Completeness := by
  intro sk
  let run:=submission.everyMessageSucceeds sk
  let check:=fun f : FinHash => evalWithAnswerFn (extend ∅ f) run
  have law : 𝒮[withRandomOracle run] = 𝒮[check <$> drawTable] := by
    rw [withRandomOracle,map_eq_bind_pure_comp]
    exact eager run (every_message_bounded bounded sk) ∅
  change 1-FAILURE ≤ Pr[= true | withRandomOracle run]
  rw [←probEvent_eq_eq_probOutput,event_eq_of_law law,probEvent_map]
  apply probEvent_one_sub_le_of_compl_le drawTable_no_failure
  refine (probEvent_mono (q:=fun f=>bad (extend ∅ f) sk) ?_).trans (prob sk)
  intro f _ fail
  by_contra good
  exact fail (all_messages_success sk _ (honest _ sk good))

theorem expectation_of_honest (bounded : Bounded) (sk : SecretKey) (msg : Message)
    (value : HonestResult → ENNReal) :
    expectedValue (withRandomOracle (submission.honest sk msg)) value =
      expectedValue drawTable (fun f => value (evalWithAnswerFn (extend ∅ f) (submission.honest sk msg))) := by
  rw [withRandomOracle,expectation_eq_of_law (eager _ (honest_bounded bounded sk msg) ∅),expectation_bind]
  simp only [expectation_pure]

noncomputable def weight (budget blocks : Nat) : ENNReal := (2 : ENNReal)^((COMPRESSION_TAIL_PARAMETER : ℝ)*(blocks : ℝ)/budget)

theorem budgets_of_moments (bounded : Bounded)
    (bound : ∀ (sk : SecretKey) (p : Program) (budget : Nat), p.budget=some budget → ∀ msg,
      expectedValue drawTable (fun f=>weight budget ((evalWithAnswerFn (extend ∅ f) (submission.honest sk msg)).compressions p)) ≤ (2:ENNReal)^COMPRESSION_TAIL_PARAMETER) : submission.CompressionBudgets := by
  intro sk p budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro msg
  rw [expectation_of_honest bounded]
  exact bound sk p budget hb msg

#print axioms completeness_of_event
#print axioms budgets_of_moments
end ShrincsGolfCandidate.Caps2833.ProbabilityBridge
