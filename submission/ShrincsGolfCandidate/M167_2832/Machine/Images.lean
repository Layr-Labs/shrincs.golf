import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2824 B`)

- `keygenImage`: 358 instructions (1432 B), `data = []` (0 B). A proof object only: the submitted
  key generator is the 107-instruction program of `SmallKeygen/`.
- `verifyImage`: 1512 instructions (6048 B) + 2270 B RODATA (8318 B).
- `signImage`:   2203 instructions (8812 B) + 1072 B data (9884 B): the table as a stream and
  increment bytes, rebuilt at start-up (`Rodec.lean`).
- `dataBase`: `0xfff720` for `verifyImage`, `0xfffbd0` for `signImage`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
/-- Binary search never loads the final cumulative weight. -/
def verifyData : List Byte := rodataBytes.take 2270
def verifyImage : Image := ⟨verifyCode, verifyData⟩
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
theorem verify_byteSize : verifyImage.byteSize = 8318 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 9884 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19634 := by
  have h1 : (submission.image .keygen).byteSize = 1432 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 9884 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 8318 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfff720 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffbd0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
