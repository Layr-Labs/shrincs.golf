import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2812 B`, `A = 21172 B`)

- `keygenImage`: 442 instructions (1768 B), `data = []` (0 B).
- `verifyImage`: 1606 instructions (6424 B) + 2296 B RODATA (8720 B).
- `signImage`:   2409 instructions (9636 B) + 1048 B data stream (10684 B), decoded by `rodec` (`Rodec.lean`).
- `dataBase`: `0xfff700` for `verifyImage`, `0xfffbe0` for `signImage`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
def verifyImage : Image := ⟨verifyCode, rodataBytes⟩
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
theorem verify_byteSize : verifyImage.byteSize = 8720 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 10684 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 21172 := by
  have h1 : (submission.image .keygen).byteSize = 1768 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 10684 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 8720 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfff700 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffbe0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
