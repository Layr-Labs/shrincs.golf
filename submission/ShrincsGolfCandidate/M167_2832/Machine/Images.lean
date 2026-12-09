import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`CHAMP_A`, `S = 2802 B`; `A = 21802 B`)

- `keygenImage`: 557 instructions (2228 B), `data = []` (0 B).
- `verifyImage`: 1822 instructions (7288 B) + 999 B data `lebBytes` = 8287 B.
- `signImage`:   2572 instructions (10288 B) + 999 B data `lebBytes` = 11287 B.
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
theorem verify_byteSize : verifyImage.byteSize = 8287 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 11287 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 21802 := by
  have h1 : (submission.image .keygen).byteSize = 2228 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 11287 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 8287 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffc10 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffc10 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
