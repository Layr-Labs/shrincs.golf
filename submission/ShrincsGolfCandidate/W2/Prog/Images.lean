import ShrincsGolfCandidate.W2.Prog.Keygen
import ShrincsGolfCandidate.W2.Prog.Sign
import ShrincsGolfCandidate.W2.Prog.Verify
import ShrincsGolfCandidate.W2.Spec.Params

/-!
# Wave 3 Assembled Submission (`S = 3,987 B`, `A = 4,976 B`)

Assembles the three clean-room Wave 3 RV64IM program images into `W2_SUBMISSION`:
* `.keygen` : `Keygen.keygenImage` (`168` insns = `672 B`, `data = []`)
* `.sign`   : `Sign.signImage` (`630` insns = `2,520 B`, `data = []`)
* `.verify` : `verifyImage` (`446` insns = `1,784 B`, `data = []`)
* Total algorithm bytes `A = 672 + 2,520 + 1,784 = 4,976 B`
* Signature size `S = 3,987 B`, `layout = W2_LAYOUT` (`{0, 32, 64, 128}`)
-/

namespace ShrincsGolfCandidate.W2.Prog
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec

/-- Exact byte size of `verifyImage` (`446` insns × 4 B = `1,784 B`). -/
theorem verifyImage_byteSize : verifyImage.byteSize = 1784 := by
  simp [Image.byteSize, verifyImage, verifyCode_length]

/-- Clean-room Wave 3 `Submission` (`S = 3,987 B`, `A = 4,976 B`). -/
def W2_SUBMISSION : Submission where
  sizes  := Spec.W2_SIZES
  layout := W2_LAYOUT
  image
    | .keygen => Keygen.keygenImage
    | .sign   => Sign.signImage
    | .verify => verifyImage

theorem W2_signature_bytes : W2_SUBMISSION.sizes.signature = 3987 := rfl

theorem W2_layout_offsets :
    W2_SUBMISSION.layout =
      { message := 0, secretKey := 32, publicKey := 64, signature := 128 } := rfl

theorem W2_algorithm_bytes :
    (W2_SUBMISSION.image .keygen).byteSize +
    (W2_SUBMISSION.image .sign).byteSize +
    (W2_SUBMISSION.image .verify).byteSize = 4976 := by
  have hk : (W2_SUBMISSION.image .keygen).byteSize = 672 := Keygen.keygenImage_byteSize
  have hs : (W2_SUBMISSION.image .sign).byteSize = 2520 := Sign.signImage_byteSize
  have hv : (W2_SUBMISSION.image .verify).byteSize = 1784 := verifyImage_byteSize
  rw [hk, hs, hv]

/-- All three mounted Wave 3 images satisfy `Image.Valid`. -/
theorem images_valid :
    ∀ program : Program,
      (W2_SUBMISSION.image program).Valid W2_SUBMISSION.sizes W2_SUBMISSION.layout := by
  intro program
  cases program with
  | keygen => exact Keygen.keygenImage_valid
  | sign   => exact Sign.signImage_valid
  | verify => exact verifyImage_valid

/-- Full `Submission.Admission` certificate for `W2_SUBMISSION`. -/
theorem W2_admission : W2_SUBMISSION.Admission :=
  ⟨w2_sizes_valid, images_valid⟩

end ShrincsGolfCandidate.W2.Prog
