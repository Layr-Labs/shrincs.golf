import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2812 B`)

- `keygenImage`: 442 instructions (1768 B), `data = []` (0 B). (Proof object; submitted keygen is
  the 133-instruction `532 B` program in `SmallKeygen/`.)
- `verifyImage`: 1638 instructions (6552 B) + 712 B packed data (`lebBytes`) = 7264 B.
- `signImage`:   2408 instructions (9632 B) + 712 B packed data (`lebBytes`) = 10344 B.
- `dataBase` for `verifyImage` and `signImage`: `0xfffd30` (rebuilt at start-up to `0xfff700` by `Rodec.lean`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
def verifyImage : Image := ⟨verifyCode, lebBytes⟩
def signImage   : Image := ⟨signCode, lebBytes⟩

def m167Images : Program → Image
  | .keygen => keygenImage
  | .sign   => signImage
  | .verify => verifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, m167Images⟩

theorem signature_bytes : submission.sizes.signature = 2812 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 1768 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 7264 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 10344 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19376 := by
  have h1 : (submission.image .keygen).byteSize = 1768 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 10344 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7264 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffd30 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffd30 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
