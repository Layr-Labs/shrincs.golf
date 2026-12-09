import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`CHAMP_A`, `S = 2802 B`; `A = 27556 B`)

- `keygenImage`: 557 instructions (2228 B), `data = []` (0 B).
- `verifyImage`: 2099 instructions (8396 B) + 2680 B data (384 B C=2 MITM checkpoints + 2296 B RODATA) = 11076 B.
- `signImage`:   2893 instructions (11572 B) + 2680 B data = 14252 B.
- `dataBase`: `0xfff580` (`ckptBytes` at `0xfff580..0xfff6ff`, `rodataBytes` at `0xfff700..0xfffff7`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
def verifyImage : Image := ⟨verifyCode, imgDataBytes⟩
def signImage   : Image := ⟨signCode, imgDataBytes⟩

def m167Images : Program → Image
  | .keygen => keygenImage
  | .sign   => signImage
  | .verify => verifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, m167Images⟩

theorem signature_bytes : submission.sizes.signature = 2802 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 2228 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 11076 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 14252 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 27556 := by
  have h1 : (submission.image .keygen).byteSize = 2228 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 14252 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 11076 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfff580 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfff580 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
