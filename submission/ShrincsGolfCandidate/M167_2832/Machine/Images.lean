import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2823 B`)

- `keygenImage`: 442 instructions (1768 B), `data = []` (0 B).
- `verifyImage`: 1650 instructions (6600 B) + 731 B packed RODATA (7331 B).
- `signImage`:   2420 instructions (9680 B) + 731 B packed RODATA (10411 B).
- `dataBase` for `verifyImage` and `signImage`: `0xfffd20` (unpacked in-place to `0xfff5c0`).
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

theorem signature_bytes : submission.sizes.signature = 2823 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 1768 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 7331 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 10411 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19510 := by
  have h1 : (submission.image .keygen).byteSize = 1768 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 10411 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7331 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffd20 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffd20 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
