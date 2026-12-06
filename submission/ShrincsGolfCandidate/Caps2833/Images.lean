import ShrincsGolf.Statements
import ShrincsGolfCandidate.Caps2833.Literals

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833
open ShrincsGolf ShrincsGolf.Riscv

private theorem imageSize (im : Image) (words bytes : Nat)
    (hc : im.code.length = words) (hd : im.data.length = bytes) :
    im.byteSize = 4 * words + bytes := by
  unfold Image.byteSize
  rw [hc, hd]

private theorem imageBase (im : Image) (bytes : Nat) (hd : im.data.length = bytes) :
    dataBase im = 16 * ((MEMORY_BYTES - bytes) / 16) := by
  unfold dataBase
  rw [hd]

private theorem totalSize (a b c : Image) (x y z : Nat)
    (ha : a.byteSize = x) (hb : b.byteSize = y) (hc : c.byteSize = z) :
    a.byteSize + b.byteSize + c.byteSize = x + y + z := by rw [ha, hb, hc]

def keygenImage : Image := ⟨keygenCode, keygenData⟩

theorem keygen_byteSize : keygenImage.byteSize = 4216 :=
  imageSize keygenImage 814 960 keygenCode_length keygenData_length

theorem keygen_dataBase : dataBase keygenImage = 16776256 :=
  imageBase keygenImage 960 keygenData_length

def signImage : Image := ⟨signCode, signData⟩

theorem sign_byteSize : signImage.byteSize = 453252 :=
  imageSize signImage 3329 439936 signCode_length signData_length

theorem sign_dataBase : dataBase signImage = 16337280 :=
  imageBase signImage 439936 signData_length

def verifyImage : Image := ⟨verifyCode, verifyData⟩

theorem verify_byteSize : verifyImage.byteSize = 449504 :=
  imageSize verifyImage 2376 440000 verifyCode_length verifyData_length

theorem verify_dataBase : dataBase verifyImage = 16337216 :=
  imageBase verifyImage 440000 verifyData_length

def images : Program → Image
  | .keygen => keygenImage
  | .sign => signImage
  | .verify => verifyImage

def submission : Submission :=
  { sizes := ⟨2833⟩, layout := ⟨48, 0, 32, 80⟩, image := images }

theorem signatureBytes : submission.sizes.signature = 2833 := rfl
theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithmBytes : (submission.image .keygen).byteSize +
    (submission.image .sign).byteSize + (submission.image .verify).byteSize = 906972 :=
  totalSize keygenImage signImage verifyImage 4216 453252 449504 keygen_byteSize sign_byteSize verify_byteSize

theorem cycleCeiling : submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE = 566600 := rfl
theorem compressionCeiling :
    submission.sizes.signature * VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR /
      VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR = 2323 := rfl

private def memoryConditions (base : Nat) : Prop :=
  (∀ buffer ∈ layoutBuffers ⟨48, 0, 32, 80⟩ ⟨2833⟩,
    buffer.1 % 8 = 0 ∧ buffer.1 + buffer.2 ≤ base) ∧
  (layoutBuffers ⟨48, 0, 32, 80⟩ ⟨2833⟩).Pairwise DisjointBuffers

private instance (base : Nat) : Decidable (memoryConditions base) := by
  unfold memoryConditions
  infer_instance

private theorem validAt (im : Image) (size base : Nat)
    (hs : im.byteSize = size) (hb : dataBase im = base) (hsize : size < MAX_PROGRAM_BYTES)
    (hm : memoryConditions base) : im.Valid ⟨2833⟩ ⟨48, 0, 32, 80⟩ := by
  constructor
  · rw [hs]
    exact hsize
  · unfold LayoutValid
    rw [hb]
    exact hm

theorem admission : submission.Admission := by
  constructor
  · decide
  · intro program
    cases program with
    | keygen => exact validAt keygenImage 4216 16776256 keygen_byteSize keygen_dataBase (by decide) (by decide)
    | sign => exact validAt signImage 453252 16337280 sign_byteSize sign_dataBase (by decide) (by decide)
    | verify => exact validAt verifyImage 449504 16337216 verify_byteSize verify_dataBase (by decide) (by decide)

end ShrincsGolfCandidate.Caps2833
