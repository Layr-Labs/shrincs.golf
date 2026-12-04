import ShrincsGolfCandidate.W3.Prog.Images
import ShrincsGolfCandidate.W3.Ref.KeygenTop

/-!
# Wave 3 Keygen Resource & Refinement Certificates

Plug-and-play top-level theorems for `W3/Res/PreCert.lean`, wrapping `W3.Ref.KeygenTop`
into both parametric and `W3_SUBMISSION`-specialized certificates:
* `keygen_image_valid` (`168` insns = `672 B`, `data = []`)
* `keygen_refines` (`RefinesKeygen`)
* `keygen_termination` (`cycles < CYCLE_LIMIT` for all oracles and secret keys)
* `W3_keygen_refines`, `W3_keygen_termination` specialized to `W3_SUBMISSION`
-/

namespace ShrincsGolfCandidate.W3.Res
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog
open ShrincsGolfCandidate.W3.Ref

theorem keygen_image_valid (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .keygen = Keygen.keygenImage) :
    (submission.image .keygen).Valid submission.sizes submission.layout := by
  rw [hs, hl, hi]
  exact Keygen.keygenImage_valid

theorem keygen_refines (submission : Submission)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .keygen = Keygen.keygenImage) :
    RefinesKeygen submission :=
  KeygenTop.keygen_refines submission hl hi

theorem keygen_termination (submission : Submission)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .keygen = Keygen.keygenImage) :
    ∀ (hash : Hash) (input : Input submission.sizes .keygen),
      (evalWithAnswerFn hash (submission.run .keygen input)).cycles < CYCLE_LIMIT :=
  KeygenTop.keygen_cycles_lt submission hl hi

theorem W3_keygen_refines : RefinesKeygen W3_SUBMISSION :=
  keygen_refines W3_SUBMISSION rfl rfl

theorem W3_keygen_termination :
    ∀ (hash : Hash) (input : Input W3_SUBMISSION.sizes .keygen),
      (evalWithAnswerFn hash (W3_SUBMISSION.run .keygen input)).cycles < CYCLE_LIMIT :=
  keygen_termination W3_SUBMISSION rfl rfl

end ShrincsGolfCandidate.W3.Res
