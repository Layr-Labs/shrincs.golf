import ShrincsGolfCandidate.W3.Prog.Keygen
import ShrincsGolfCandidate.W3.Prog.Sign
import ShrincsGolfCandidate.W3.Prog.Verify
import ShrincsGolfCandidate.W3.Spec.Params

/-!
# Wave 3 Assembled Submission (`B2`, `S = 3,939 B`, `A = 5,620 B`)

Assembles the three clean-room Wave 3 RV64IM program images into `W3_SUBMISSION`:
* `.keygen` : `Keygen.keygenImage` (`168` insns = `672 B`, `data = []`)
* `.sign`   : `Sign.signImage` (`727` insns = `2,908 B`, `data = []`)
* `.verify` : `verifyImage` (`510` insns = `2,040 B`, `data = []`)
* Total algorithm bytes `A = 672 + 2,908 + 2,040 = 5,620 B`
* Signature size `S = 3,939 B`, `layout = W3_LAYOUT` (`{0, 32, 64, 128}`)
-/

namespace ShrincsGolfCandidate.W3.Prog
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec

/-- Clean-room Wave 3 `Submission` (`B2`, `S = 3,939 B`, `A = 5,620 B`). -/
def W3_SUBMISSION : Submission where
  sizes  := Spec.W3_SIZES
  layout := W3_LAYOUT
  image
    | .keygen => Keygen.keygenImage
    | .sign   => Sign.signImage
    | .verify => verifyImage

theorem W3_signature_bytes : W3_SUBMISSION.sizes.signature = 3939 := rfl

theorem W3_layout_offsets :
    W3_SUBMISSION.layout =
      { message := 0, secretKey := 32, publicKey := 64, signature := 128 } := rfl

theorem W3_algorithm_bytes :
    (W3_SUBMISSION.image .keygen).byteSize +
    (W3_SUBMISSION.image .sign).byteSize +
    (W3_SUBMISSION.image .verify).byteSize = 5620 := by
  have hk : (W3_SUBMISSION.image .keygen).byteSize = 672 := Keygen.keygenImage_byteSize
  have hs : (W3_SUBMISSION.image .sign).byteSize = 2908 := Sign.signImage_byteSize
  have hv : (W3_SUBMISSION.image .verify).byteSize = 2040 := verifyImage_byteSize
  rw [hk, hs, hv]

/-- All three mounted Wave 3 images satisfy `Image.Valid`. -/
theorem images_valid :
    ∀ program : Program,
      (W3_SUBMISSION.image program).Valid W3_SUBMISSION.sizes W3_SUBMISSION.layout := by
  intro program
  cases program with
  | keygen => exact Keygen.keygenImage_valid
  | sign   => exact Sign.signImage_valid
  | verify => exact verifyImage_valid

/-- Full `Submission.Admission` certificate for `W3_SUBMISSION`. -/
theorem W3_admission : W3_SUBMISSION.Admission :=
  ⟨w3_sizes_valid, images_valid⟩

end ShrincsGolfCandidate.W3.Prog
