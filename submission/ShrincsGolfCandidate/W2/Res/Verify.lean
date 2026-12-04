import ShrincsGolfCandidate.W2.Ref.VerifyTop

/-!
# Wave 2A Verifier Resource & Refinement Certificates

Plug-and-play top-level theorems for `W2/Cert.lean`, parametric in any `Submission`
mounting `W2.Prog.verifyImage` under `W2.Spec.W2_SIZES` and `W2.Asm.W2_LAYOUT`:
* `verify_image_valid` (`406` instructions = `1,624 B`, `data = []`)
* `verify_refines` (`RefinesVerify`)
* `verify_compression_limit` (`Submission.VerificationCompressionLimit`, universal `≤ 3,201`)
* `verify_cycles_tight` (`Submission.VerificationCycles 508712`)
* `verify_cycles` (`Submission.VerificationCycles VERIFY_MAX_CYCLES`, `845,600`)
* `verify_termination` (`cycles < CYCLE_LIMIT` for all oracles and arbitrary `.verify` inputs)
-/

namespace ShrincsGolfCandidate.W2.Res
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog
open ShrincsGolfCandidate.W2.Ref

theorem verify_image_valid (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    (submission.image .verify).Valid submission.sizes submission.layout := by
  rw [hs, hl, hi]
  exact verifyImage_valid

theorem verify_refines (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    RefinesVerify submission hs :=
  refinesVerify_of_verifyImage submission hs hl hi

theorem verify_compression_limit (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCompressionLimit :=
  verificationCompressionLimit_of_refines (verify_refines submission hs hl hi)

theorem verify_cycles_tight (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCycles VERIFY_CYCLE_CEIL :=
  verifyCycles_of_verifyImage submission hs hl hi

theorem verify_cycles (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCycles VERIFY_MAX_CYCLES := fun H input =>
  Nat.le_trans (verify_cycles_tight submission hs hl hi H input) verify_cycle_ceil_le

theorem verify_termination (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    ∀ (hash : Hash) (input : Input submission.sizes .verify),
      (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT := fun H input =>
  Nat.lt_of_le_of_lt (verify_cycles_tight submission hs hl hi H input) verify_cycle_ceil_lt_limit

end ShrincsGolfCandidate.W2.Res
