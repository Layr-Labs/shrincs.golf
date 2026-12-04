import ShrincsGolfCandidate.BigRung.SmallCompleteness
import ShrincsGolfCandidate.BigRung.GroupedBounds
import ShrincsGolfCandidate.BigRung.GroupedMachine
import ShrincsGolfCandidate.BigRung.GroupedHonest
import ShrincsGolfCandidate.BigRung.GroupedIdealSecurity
import ShrincsGolfCandidate.BigRung.Skeleton.Integration

namespace ShrincsGolfCandidate.BigRung.GroupedCertificate
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Skeleton hiding submission
open GroupedSpec (programs)

set_option backward.isDefEq.respectTransparency false

private theorem keygenBlocks (facts : ∀ p, ProgramFacts p) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions ≤ KEYGEN_BLOCKS := by
  rw [run_compressions submission h .keygen sk, (facts .keygen).trace h sk]
  exact Spec.spec_counts.keygen h sk

private theorem signBlocks (facts : ∀ p, ProgramFacts p) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk,msg))).compressions ≤
    SIGN_FIXED_BLOCKS + signTries h sk msg := by
  rw [run_compressions submission h .sign (sk,msg), (facts .sign).trace h (sk,msg)]
  change traceBlocks (queryTrace h ((fun y => y.bind (fun w => some (GroupedWire.pack w))) <$>
    Skeleton.Spec.program .sign (sk,msg))) ≤ _
  rw [queryTrace_map]
  exact Spec.spec_counts.sign h sk msg

private theorem verifyBlocks (facts : ∀ p, ProgramFacts p) (h : Hash) (x : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify x)).compressions ≤ 2710 := by
  rw [run_compressions submission h .verify x, (facts .verify).trace h x, Spec.traceBlocks_queryTrace]
  exact GroupedSpec.blocks_verify h x.1 x.2.1 x.2.2

theorem completeness (facts : ∀ p, ProgramFacts p) : submission.Completeness := by
  intro sk
  obtain ⟨D, hE, hD⟩ := table_model (submission.everyMessageSucceeds sk) oneBlockQueries
  rw [hD.probOutput_eq]
  refine le_trans (one_sub_le_probEvent_sampleTable
    (p := fun g => ∀ s, SmallCompleteness.Succeeds (tableHash D g) sk s) ?_) (probEvent_mono ?_)
  · refine le_trans (probEvent_mono ?_) (SmallCompleteness.failure sk D hE)
    intro g _ hg
    exact not_forall.mp hg
  · intro g _ hg
    apply everyMessageSucceeds_eq_true
    intro msg
    obtain ⟨pk, sig, hk, hs, hv⟩ := GroupedSpec.correct_given_searches (tableHash D g) sk hg msg
    exact honest_success submission _ sk msg pk sig
      (((facts .keygen).output _ sk).trans hk) (((facts .sign).output _ (sk, msg)).trans hs)
      (((facts .verify).output _ (msg, pk, sig)).trans hv)

private theorem moment : SignMomentBound :=
  signMomentBound_of (Prob.triesMoment_of layerMessageLocal rateFacts) Num.budget_numeric

theorem compressionBudgets (facts : ∀ p, ProgramFacts p) : submission.CompressionBudgets := by
  intro sk program budget hb
  rw [expectedValue_bind]
  apply expectedValue_le_of_le
  intro msg
  obtain ⟨D, hE, hD⟩ := table_model (submission.honest sk msg) oneBlockQueries
  rw [hD.expectedValue_eq]
  cases program with
  | keygen =>
      simp only [Program.budget, Option.some.injEq] at hb
      subst hb
      apply expectedValue_le_of_le
      intro g
      rw [honest_keygen_compressions]
      exact moment_of_bound _ _ _ (by decide) ((keygenBlocks facts _ sk).trans (by decide))
  | sign =>
      simp only [Program.budget, Option.some.injEq] at hb
      subst hb
      refine le_trans (expectedValue_mono _ fun g => ?_) (moment sk msg D hE)
      exact moment_mono _ _ ((honest_sign_compressions_le submission _ sk msg).trans (signBlocks facts _ sk msg))
  | verify => simp [Program.budget] at hb

theorem certificate_of_traces (facts : ∀ p, ProgramFacts p) (cycles : submission.VerificationCycles 661400) :
    Certificate submission 661400 where
  admission := Image.groupedAdmission
  completeness := completeness facts
  compressionBudgets := compressionBudgets facts
  verificationCycles := cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := by
    intro h x
    exact (Nat.mul_le_mul_left _ (verifyBlocks facts h x)).trans (by decide)
  security := security_transfer submission programs GroupedSpec.secure (fun h p => (facts p).output h) (by
    intro h p x
    change callCount h (programs p x) ≤ callCount h (RunResult.output <$> submission.run p x)
    rw [callCount_eq_length h (programs p x),callCount_eq_length h (RunResult.output <$> submission.run p x),queryTrace_map]
    exact (congrArg List.length ((facts p).trace h x)).ge)
  termination := fun h p => (facts p).termination h

end ShrincsGolfCandidate.BigRung.GroupedCertificate
