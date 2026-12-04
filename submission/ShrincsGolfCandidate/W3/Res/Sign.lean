import ShrincsGolfCandidate.W3.Prog.Images
import ShrincsGolfCandidate.W3.Ref.SignTop

/-!
# Wave 3 Sign Resource & Refinement Certificates

Plug-and-play top-level theorems for `W3/Res/PreCert.lean`, wrapping `W3.Ref.SignTop`
into both parametric and `W3_SUBMISSION`-specialized certificates:
* `sign_image_valid` (`727` insns = `2,908 B`, `data = []`)
* `sign_refines` (`RefinesSign`)
* `sign_termination` (`cycles < CYCLE_LIMIT` for all oracles and inputs)
* `W3_sign_refines`, `W3_sign_termination` specialized to `W3_SUBMISSION`
-/

namespace ShrincsGolfCandidate.W3.Res
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog
open ShrincsGolfCandidate.W3.Ref

theorem sign_image_valid (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .sign = Sign.signImage) :
    (submission.image .sign).Valid submission.sizes submission.layout := by
  rw [hs, hl, hi]
  exact Sign.signImage_valid

theorem sign_refines (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .sign = Sign.signImage) :
    RefinesSign submission hs :=
  SignTop.sign_refines submission hs hl hi

theorem sign_termination (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .sign = Sign.signImage) :
    ∀ (hash : Hash) (input : Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  SignTop.sign_cycles_lt submission hs hl hi

theorem W3_sign_refines : RefinesSign W3_SUBMISSION rfl :=
  sign_refines W3_SUBMISSION rfl rfl rfl

theorem W3_sign_termination :
    ∀ (hash : Hash) (input : Input W3_SUBMISSION.sizes .sign),
      (evalWithAnswerFn hash (W3_SUBMISSION.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination W3_SUBMISSION rfl rfl rfl

end ShrincsGolfCandidate.W3.Res
