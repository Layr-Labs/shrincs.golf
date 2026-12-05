import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicBudgets
import ShrincsGolfCandidate.Bgs4.CarryCorrectness
import ShrincsGolfCandidate.Bgs4.CarryCompletenessTransport

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PublicCompleteness
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook Budgets
open PublicImages (submission)
open ShrincsGolfCandidate.Bgs4.CarryPublicScheme (publicProgram)
open scoped ENNReal BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
attribute [local irreducible] Budgets.footprint Budgets.tableDraw Budgets.extend
  CarryScheme.signIdeal Scheme.keygenIdeal

theorem evalWithAnswerFn_honest_success_of_sign (href : PublicBudgets.OutputRefines)
    (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (publicProgram .sign (sk, msg))).isSome) :
    (evalWithAnswerFn h (submission.honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h (submission.run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk) := href h .keygen sk
  rcases evalWithAnswerFn_keygenIdeal_exists h sk with ⟨pk, hpk⟩
  have hsg : (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      evalWithAnswerFn h (publicProgram .sign (sk, msg)) := href h .sign (sk, msg)
  cases hsig : evalWithAnswerFn h (publicProgram .sign (sk, msg)) with
  | none => simp [hsig] at hsign
  | some sig =>
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hpk, hsg, hsig, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h (submission.run .verify (msg, pk, sig))).output.isSome = true
    rw [href h .verify (msg, pk, sig)]
    change (evalWithAnswerFn h (publicProgram .verify (msg, pk, sig))).isSome = true
    rw [CarryCorrectness.public_honest_correct h sk msg pk sig hpk hsig]
    rfl

theorem evalWithAnswerFn_everyMessageSucceeds_of_good (href : PublicBudgets.OutputRefines) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (publicProgram .sign (sk, msg))).isSome) :
    evalWithAnswerFn h (submission.everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h (submission.honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg (hgood msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← submission.honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList



theorem completeness (href : PublicBudgets.OutputRefines) : submission.Completeness := by
  classical
  intro sk
  have hsum : Pr[= true | withRandomOracle (submission.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle (submission.everyMessageSucceeds sk))
      (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle (submission.everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  suffices hfailBound : Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] ≤ FAILURE by
    exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hfailBound)
  let Dbase := footprint (submission.everyMessageSucceeds sk) ∪ CarryGame.CapTransport.oldSigns sk
  let D := CarryCompleteness.Dc sk Dbase
  have hfoot : footprint (submission.everyMessageSucceeds sk) ⊆ D :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hold : CarryGame.CapTransport.oldSigns sk ⊆ D :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have heager : 𝒮[withRandomOracle (submission.everyMessageSucceeds sk)] =
      𝒮[(fun g : D → BitVec 256 => evalWithAnswerFn (Budgets.extend D ∅ g)
        (submission.everyMessageSucceeds sk)) <$> Budgets.tableDraw D] := by
    simpa only [withRandomOracle,map_eq_bind_pure_comp,Function.comp_def] using
      hashEager (submission.everyMessageSucceeds sk) D hfoot ∅
  rw [← probEvent_eq_eq_probOutput,← probEvent_evalSPMF,heager,probEvent_evalSPMF,probEvent_map]
  have hmono : Pr[fun g : D → BitVec 256 =>
        evalWithAnswerFn (Budgets.extend D ∅ g) (submission.everyMessageSucceeds sk) = false | Budgets.tableDraw D] ≤
      Pr[fun g : D → BitVec 256 => ∃ msg,
        evalWithAnswerFn (Budgets.extend D ∅ g) (CarryScheme.signIdeal (sk,msg)) = none | Budgets.tableDraw D] := by
    apply probEvent_mono
    intro g hg hb
    by_contra hno
    push_neg at hno
    have hall : ∀ msg, (evalWithAnswerFn (Budgets.extend D ∅ g) (publicProgram .sign (sk,msg))).isSome := by
      intro msg
      rw [CarryPublicScheme.eval_public_sign]
      change ((evalWithAnswerFn (Budgets.extend D ∅ g) (CarryScheme.signIdeal (sk,msg))).map CarryPublicWire.compact).isSome = true
      simpa only [Option.isSome_map,Option.isSome_iff_ne_none] using hno msg
    have ht := evalWithAnswerFn_everyMessageSucceeds_of_good href (Budgets.extend D ∅ g) sk hall
    rw [ht] at hb
    cases hb
  apply hmono.trans
  have hf := CarryCompleteness.prob_exists_carry_none sk Dbase hold
  have he (g : D → BitVec 256) : Budgets.extend D ∅ g = Security.FiniteTable.extend D ∅ g := by
    unfold Budgets.extend Security.FiniteTable.extend
    rfl
  simp_rw [he]
  simpa only [Security.FiniteTable.tableDraw,Budgets.tableDraw,
    Security.FiniteTable.tableSampler,Budgets.tableSampler,D] using hf

end ShrincsGolfCandidate.Bgs4.CarryMachine.PublicCompleteness
