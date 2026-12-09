import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`CHAMP_A`, `S = 2802 B`; `A = 22454 B`)

- `keygenImage`: 557 instructions (2228 B), `data = []` (0 B).
- `verifyImage`: 1893 instructions (7572 B) + 999 B data `lebBytes` = 8571 B.
- `signImage`:   2664 instructions (10656 B) + 999 B data `lebBytes` = 11655 B.
- `dataBase`: `0xfffc10`. The start-up decoder `rodec` (`Rodec.lean`, the last 29 words of each image)
  expands `lebBytes` into `ckptBytes` at `0xfff580..0xfff6ff` and `rodataBytes` at `0xfff700..0xfffff7`.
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

theorem signature_bytes : submission.sizes.signature = 2802 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 2228 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 8571 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 11655 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 22454 := by
  have h1 : (submission.image .keygen).byteSize = 2228 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 11655 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 8571 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffc10 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffc10 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
