import ShrincsGolfCandidate.Wct5.GroupedComplete
import ShrincsGolfCandidate.Wct5.GroupedIdeal
import ShrincsGolfCandidate.Wct5.GroupedBudget
import ShrincsGolfCandidate.Wct5.GroupedFastBridge
import ShrincsGolfCandidate.Wct5.Machine.Images

namespace ShrincsGolfCandidate.Wct5.GroupedMachineCertificate
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedWire GroupedScheme GroupedFast GroupedIdeal Security.FiniteTable Machine.Images

set_option backward.isDefEq.respectTransparency false

/-- Assembly for the exact published machine images. Each input states a local machine law
    or a functional bridge whose independent proof is supplied in Certificate. -/
theorem assemble
    (honest : ∀ h sk msg pk w, evalWithAnswerFn h (keygenIdeal sk) = some pk →
      evalWithAnswerFn h (signIdeal (sk,msg)) = some w →
      evalWithAnswerFn h (expand msg pk (pack w)) = some w)
    (fast : ∀ h msg pk s, evalWithAnswerFn h (verifyFast (msg,pk,s)) =
      (evalWithAnswerFn h (expand msg pk s)).map (fun _ => ()))
    (kgOut : ∀ (h : Hash) sk, (evalWithAnswerFn h (submission.run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk))
    (sgOut : ∀ (h : Hash) input, (evalWithAnswerFn h (submission.run .sign input)).output =
      (evalWithAnswerFn h (signIdeal input)).map pack)
    (vrOut : ∀ (h : Hash) input, (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (verifyFast input))
    (kgCalls : ∀ (h : Hash) sk, calls h (keygenIdeal sk) ≤ calls h (submission.run .keygen sk))
    (sgCalls : ∀ (h : Hash) input, calls h (signIdeal input) ≤ calls h (submission.run .sign input))
    (vrCalls : ∀ (h : Hash) input, calls h (verifyFast input) ≤ calls h (submission.run .verify input))
    (kgBlocks : ∀ (h : Hash) sk, (evalWithAnswerFn h (submission.run .keygen sk)).compressions =
      compBlocks h (keygenIdeal sk))
    (sgBlocks : ∀ (h : Hash) input, (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (signIdeal input))
    (vrBlocks : ∀ (h : Hash) input, (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (verifyFast input))
    (kgTerm : ∀ (h : Hash) sk, (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT)
    (sgTerm : ∀ (h : Hash) input, (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT)
    (vrCycles : submission.VerificationCycles 689800) :
    Certificate submission 689800 := by
  have outputs : ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
      (evalWithAnswerFn h (submission.run p input)).output = evalWithAnswerFn h (programs p input) := by
    intro h p input
    cases p with
    | keygen => exact kgOut h input
    | sign =>
      rcases input with ⟨sk,msg⟩
      rw [eval_sign,sgOut]
    | verify =>
      rcases input with ⟨msg,pk,s⟩
      rw [eval_verify,vrOut,fast]
  have raw : ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
      calls h (programs p input) ≤ calls h (submission.run p input) := by
    intro h p input
    cases p with
    | keygen => exact kgCalls h input
    | sign =>
      rcases input with ⟨sk,msg⟩
      rw [calls_sign]
      exact sgCalls h _
    | verify =>
      rcases input with ⟨msg,pk,s⟩
      rw [calls_verify,← calls_fast]
      exact vrCalls h _
  refine ⟨admission,completeness_of_refinement submission.layout submission.image honest outputs,
    ?_,vrCycles,by decide,?_,security_of_ideal ideal_secure outputs raw,?_⟩
  · apply Budgets.compressionBudgets_of_run_counts submission
    · intro h sk
      rw [kgOut,keygenIdeal,evalWithAnswerFn_bind]
      rcases evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) with ⟨r,a,s⟩
      rfl
    · exact fun h sk => (kgBlocks h sk).trans (compBlocks_keygenIdeal h sk)
    · exact fun h sk msg => sgBlocks h (sk,msg)
  · rintro h ⟨msg,pk,s⟩
    rw [vrBlocks,blocks_fast]
    exact (Nat.mul_le_mul_left _ (GroupedBudget.expand_blocks h msg pk s)).trans (by decide)
  · intro h p input
    cases p with
    | keygen => exact kgTerm h input
    | sign => exact sgTerm h input
    | verify => exact (vrCycles h input).trans_lt (by decide)

end ShrincsGolfCandidate.Wct5.GroupedMachineCertificate
