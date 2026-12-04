import ShrincsGolfCandidate.W3.Ref.VerifyTop

/-!
# Wave 3 (`S = 3,939 B`, `B2`) Verifier Resource & Refinement Certificates

Plug-and-play top-level theorems for `W3/Cert.lean`, parametric in any `Submission`
mounting `W3.Prog.verifyImage` under `W3.Spec.W3_SIZES` and `W3.Asm.W3_LAYOUT`:
* `verify_image_valid` (`510` instructions = `2,040 B`, `data = []`)
* `verify_refines` (`RefinesVerify`)
* `verify_compression_limit` (`Submission.VerificationCompressionLimit`, universal `≤ 3,200`)
* `verify_cycles_tight` (`Submission.VerificationCycles 477817`)
* `verify_cycles` (`Submission.VerificationCycles VERIFY_MAX_CYCLES`, `787,800`)
* `verify_termination` (`cycles < CYCLE_LIMIT` for all oracles and arbitrary `.verify` inputs)
-/

namespace ShrincsGolfCandidate.W3.Res
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog
open ShrincsGolfCandidate.W3.Ref

theorem verify_image_valid (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    (submission.image .verify).Valid submission.sizes submission.layout := by
  rw [hs, hl, hi]
  exact verifyImage_valid

theorem verify_refines (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    RefinesVerify submission hs :=
  refinesVerify_of_verifyImage submission hs hl hi

theorem verify_compression_limit (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCompressionLimit :=
  verificationCompressionLimit_of_refines (verify_refines submission hs hl hi)

theorem verify_cycles_tight (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCycles VERIFY_CYCLE_CEIL :=
  verifyCycles_of_verifyImage submission hs hl hi

theorem verify_cycles (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCycles VERIFY_MAX_CYCLES := fun H input =>
  Nat.le_trans (verify_cycles_tight submission hs hl hi H input) verify_cycle_ceil_le

theorem verify_termination (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    ∀ (hash : Hash) (input : Input submission.sizes .verify),
      (evalWithAnswerFn hash (submission.run .verify input)).cycles < CYCLE_LIMIT := fun H input =>
  Nat.lt_of_le_of_lt (verify_cycles_tight submission hs hl hi H input) verify_cycle_ceil_lt_limit

end ShrincsGolfCandidate.W3.Res
