import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2803 B`; `A = 16486 B`)

- `keygenImage`: 145 instructions (580 B).
- `verifyImage`: 1589 instructions (6356 B) + 653 B data stream (7009 B), decoded by `rodec` (`Rodec.lean`).
- `signImage`:   2061 instructions (9016 B; 29 shared save/restore words at the end) + the same 653 B (8897 B).
- `dataBase`: `0xfffd70` for both.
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

theorem signature_bytes : submission.sizes.signature = 2803 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 580 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 7009 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 8897 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 16486 := by
  have h1 : (submission.image .keygen).byteSize = 580 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 8897 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7009 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffd70 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffd70 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
