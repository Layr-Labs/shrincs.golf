import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2824 B`)

- `keygenImage`: 358 instructions (1432 B), `data = []` (0 B). A proof object only: the submitted
  key generator is the 107-instruction program of `SmallKeygen/`.
- `verifyImage`: 1547 instructions (6188 B) + 768 B data (6956 B).
- `signImage`:   2215 instructions (8860 B) + 768 B data (9628 B).
- Both carry the table as a stream and packed increments (`lebBytes`), rebuilt at start-up
  (`Rodec.lean`); their `dataBase` is `0xfffd00`.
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

theorem signature_bytes : submission.sizes.signature = 2824 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 1432 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 6956 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 9628 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 18016 := by
  have h1 : (submission.image .keygen).byteSize = 1432 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 9628 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 6956 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffd00 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffd00 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
