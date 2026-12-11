import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2828 B`, `A = 20778 B`)

- `keygenImage`: 421 instructions (1684 B), `data = []` (0 B).
- `verifyImage`: 1748 instructions (6992 B) + 1033 B RODATA (8025 B).
- `signImage`:   2509 instructions (10036 B) + 1033 B RODATA (11069 B).
- `dataBase` for `verifyImage` and `signImage`: `0xfffbf0`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
/-- RODATA with its 7 trailing zero bytes dropped (the loader zero-fills memory). -/
def rodataData : List Byte := rodataBytes.take 1033

def verifyImage : Image := ⟨verifyCode, rodataData⟩
def signImage   : Image := ⟨signCode, rodataData⟩

def m167Images : Program → Image
  | .keygen => keygenImage
  | .sign   => signImage
  | .verify => verifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, m167Images⟩

theorem signature_bytes : submission.sizes.signature = 2828 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem keygen_byteSize : keygenImage.byteSize = 1684 := by decide +kernel
theorem verify_byteSize : verifyImage.byteSize = 8025 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 11069 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 20778 := by
  have h1 : (submission.image .keygen).byteSize = 1684 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 11069 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 8025 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffbf0 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffbf0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
