import ShrincsGolfCandidate.W2.Prog.Images
import ShrincsGolfCandidate.W2.Ref.SignTop

/-!
# Wave 2 Sign Resource & Refinement Certificates

Plug-and-play top-level theorems for `W2/Res/PreCert.lean`, wrapping `W2.Ref.SignTop`
into both parametric and `W2_SUBMISSION`-specialized certificates:
* `sign_image_valid` (`627` insns = `2,508 B`, `data = []`)
* `sign_refines` (`RefinesSign`)
* `sign_termination` (`cycles < CYCLE_LIMIT` for all oracles, secret keys, and messages)
* `W2_sign_refines`, `W2_sign_termination` specialized to `W2_SUBMISSION`
-/

namespace ShrincsGolfCandidate.W2.Res
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog
open ShrincsGolfCandidate.W2.Ref

theorem sign_image_valid (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .sign = Sign.signImage) :
    (submission.image .sign).Valid submission.sizes submission.layout := by
  rw [hs, hl, hi]
  exact Sign.signImage_valid

theorem sign_refines (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .sign = Sign.signImage) :
    RefinesSign submission hs :=
  SignTop.sign_refines submission hs hl hi

theorem sign_termination (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .sign = Sign.signImage) :
    ∀ (hash : Hash) (input : Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  SignTop.sign_cycles_lt submission hs hl hi

theorem W2_sign_refines : RefinesSign W2_SUBMISSION rfl :=
  sign_refines W2_SUBMISSION rfl rfl rfl

theorem W2_sign_termination :
    ∀ (hash : Hash) (input : Input W2_SUBMISSION.sizes .sign),
      (evalWithAnswerFn hash (W2_SUBMISSION.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination W2_SUBMISSION rfl rfl rfl

end ShrincsGolfCandidate.W2.Res

#print axioms ShrincsGolfCandidate.W2.Res.W2_sign_refines
#print axioms ShrincsGolfCandidate.W2.Res.W2_sign_termination
