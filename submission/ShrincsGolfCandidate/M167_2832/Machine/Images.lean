import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-!
# `M167_2832` RV64IM Program Images (`S = 2812 B`, `A = 19488 B`)

- `keygenImage`: 442 instructions (1768 B), `data = []` (0 B).
- `verifyImage`: 1640 instructions (6560 B) + 760 B data stream (7320 B), decoded by `rodec` (`Rodec.lean`).
- `signImage`:   2410 instructions (9640 B) + 760 B data stream (10400 B), decoded by `rodec` (`Rodec.lean`).
- `dataBase`: `0xfffd00` for `verifyImage` and `signImage`; both decode the table to `0xfff700`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Images

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832

def m167Layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }

def keygenImage : Image := ⟨keygenCode, []⟩
/-- The start-up table decoder (`Rodec.rodecCode`, 32 words), as the verify image carries it. -/
def verifyRodecWords : List (BitVec 32) := [
  0xa0010593#32, 0xe1810693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32, 0x00761613#32, 0x00f66633#32,
  0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5eee3#32, 0x00000613#32, 0x00000813#32, 0x27058593#32, 0x00014703#32,
  0x00110113#32, 0x00777793#32, 0x00f60633#32, 0x00375713#32, 0x00e80833#32, 0x00865793#32, 0x00885713#32, 0x00777713#32,
  0xd8c58823#32, 0xd8f588a3#32, 0x01058023#32, 0x00e580a3#32, 0x00258593#32, 0xfc25e4e3#32, 0x00800713#32, 0x3ae68fa3#32,
  0xbe868113#32]

/-- `verifyCode` with its entry call redirected to the decoder (`jal ra, rodec`, `0x2918`), followed by the
decoder and its tail jump `j unpack_sig` (`0x1ccc`). Words `1 .. 1605` are those of `verifyCode`. -/
def verifyCodeR : List (BitVec 32) :=
  (0x119010ef#32 :: verifyCode.drop 1) ++ verifyRodecWords ++ [0xb30ff06f#32]

def verifyImage : Image := ⟨verifyCodeR, lebBytes⟩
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
theorem verify_byteSize : verifyImage.byteSize = 7320 := by decide +kernel
theorem sign_byteSize   : signImage.byteSize   = 10400 := by decide +kernel

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19488 := by
  have h1 : (submission.image .keygen).byteSize = 1768 := keygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 10400 := sign_byteSize
  have h3 : (submission.image .verify).byteSize = 7320 := verify_byteSize
  omega

theorem dataBase_verify : Riscv.dataBase verifyImage = 0xfffd00 := by decide +kernel
theorem dataBase_sign   : Riscv.dataBase signImage   = 0xfffd00 := by decide +kernel

set_option maxRecDepth 8000 in
theorem admission : submission.Admission := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.Images
