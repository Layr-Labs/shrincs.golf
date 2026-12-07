import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2824 B`, `A = 19568 B`, `R = 95`, `HI_A = 134`, `HI_1 = 141`)

Auto-generated with zero PC-layout shift on `b058d4ce` (PIS-2 + Skip Rule B + `B_7884_E10`):
- `keygenImage`: 442 instructions (1768 B), `data = []` (0 B).
- `verifyImage`: 1580 instructions (6320 B) + 1040 B RODATA (7360 B).
- `signImage`:   2350 instructions (9400 B) + 1040 B RODATA (10440 B).
- `dataBase` for `verifyImage` and `signImage`: `0xfffbf0`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
def verifyImage : Image := ⟨verifyCode, rodataBytes⟩
def signImage   : Image := ⟨signCode, rodataBytes⟩

def m167Images : Program → Image
  | .keygen => keygenImage
  | .sign   => signImage
  | .verify => verifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, m167Images⟩

theorem signature_bytes : submission.sizes.signature = 2824 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 1768 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 7360 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 10440 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19568 := by
  have h1 : (submission.image .keygen).byteSize = 1768 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 10440 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7360 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffbf0 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffbf0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
