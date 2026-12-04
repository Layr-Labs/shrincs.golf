import ShrincsGolfCandidate.W2.Prog.Images
import ShrincsGolfCandidate.W2.Ref.KeygenTop

/-!
# Wave 2 Keygen Resource & Refinement Certificates

Plug-and-play top-level theorems for `W2/Cert.lean`, wrapping `W2.Ref.KeygenTop`
into both parametric and `W2_SUBMISSION`-specialized certificates:
* `keygen_image_valid` (`164` insns = `656 B`, `data = []`)
* `keygen_refines` (`RefinesKeygen`)
* `keygen_termination` (`cycles < CYCLE_LIMIT` for all oracles and secret keys)
* `W2_keygen_refines`, `W2_keygen_termination` specialized to `W2_SUBMISSION`
-/

namespace ShrincsGolfCandidate.W2.Res
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog
open ShrincsGolfCandidate.W2.Ref

theorem keygen_image_valid (submission : Submission)
    (hs : submission.sizes = Spec.W2_SIZES)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .keygen = Keygen.keygenImage) :
    (submission.image .keygen).Valid submission.sizes submission.layout := by
  rw [hs, hl, hi]
  exact Keygen.keygenImage_valid

theorem keygen_refines (submission : Submission)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .keygen = Keygen.keygenImage) :
    RefinesKeygen submission :=
  KeygenTop.keygen_refines submission hl hi

theorem keygen_termination (submission : Submission)
    (hl : submission.layout = W2_LAYOUT)
    (hi : submission.image .keygen = Keygen.keygenImage) :
    ∀ (hash : Hash) (input : Input submission.sizes .keygen),
      (evalWithAnswerFn hash (submission.run .keygen input)).cycles < CYCLE_LIMIT :=
  KeygenTop.keygen_cycles_lt submission hl hi

theorem W2_keygen_refines : RefinesKeygen W2_SUBMISSION :=
  keygen_refines W2_SUBMISSION rfl rfl

theorem W2_keygen_termination :
    ∀ (hash : Hash) (input : Input W2_SUBMISSION.sizes .keygen),
      (evalWithAnswerFn hash (W2_SUBMISSION.run .keygen input)).cycles < CYCLE_LIMIT :=
  keygen_termination W2_SUBMISSION rfl rfl

end ShrincsGolfCandidate.W2.Res
