/-
Image.Admission (MLIB). The submission of the big rung: sizes (`S = 3,312`), the layout of
`big/rv/build/manifest.json` (message 0, secret key 32, public key 64, signature 2048) and the three image
literals; `admission` (the contract's `Submission.Admission`: sizes, image size limit, buffers 8-aligned,
pairwise disjoint and below the data base) by `decide`; the image byte sizes (`algorithm_bytes`:
806 + 3,041 + 2,497 = 6,344) and the data bases (`0xFFFD80` for sign and verify, `0xFFFFE0` for keygen).
-/
import ShrincsGolfCandidate.BigRung.Image.Keygen
import ShrincsGolfCandidate.BigRung.Image.Sign
import ShrincsGolfCandidate.BigRung.Image.Verify
import ShrincsGolfCandidate.BigRung.Spec.Params
import ShrincsGolfCandidate.BigRung.Rv.Memory

namespace ShrincsGolfCandidate.BigRung.Image

open ShrincsGolf

/-- `S = 3,312` (`Spec.SIGNATURE_BYTES`). -/
def sizes : Sizes := ⟨Spec.SIGNATURE_BYTES⟩

/-- The layout of the manifest. -/
def layout : Layout := { message := 0, secretKey := 32, publicKey := 64, signature := 2048 }

/-- The three images. -/
def image : Program → Riscv.Image
  | .keygen => keygenImage
  | .sign => signImage
  | .verify => verifyImage

/-- The submission. -/
def submission : Submission := ⟨sizes, layout, image⟩

set_option maxRecDepth 10000

/-- **Admission** (the contract's predicate), by `decide`. -/
theorem admission : submission.Admission := by
  refine ⟨by decide, ?_⟩
  intro p
  cases p <;> decide +kernel

/-- Image byte sizes. -/
theorem image_bytes : keygenImage.byteSize = 788 ∧ signImage.byteSize = 3004 ∧
    verifyImage.byteSize = 2572 := by
  simp only [Riscv.Image.byteSize, keygenImage_code_length, signImage_code_length,
    verifyImage_code_length, keygenImage_data_length, signImage_data_length, verifyImage_data_length]
  decide

/-- **`algorithm_bytes`**: `A = 788 + 3,004 + 2,572 = 6,364`. -/
theorem algorithm_bytes :
    (image .keygen).byteSize + (image .sign).byteSize + (image .verify).byteSize = 6364 := by
  obtain ⟨h1, h2, h3⟩ := image_bytes
  simp only [image, h1, h2, h3]

/-- Sign and verify have 116 data bytes, so their data base is `DATA.base + 512 = 0xFFFF80`. -/
theorem image_data_length (p : Program) (hp : p ≠ .keygen := by decide) : (image p).data.length = 116 := by
  cases p
  · exact absurd rfl hp
  · exact imageData_length
  · exact imageData_length

theorem dataBase_image (p : Program) (hp : p ≠ .keygen := by decide) : Riscv.dataBase (image p) = Rv.DATA.base + 512 := by
  simp [Riscv.dataBase, image_data_length p hp, Rv.DATA, MEMORY_BYTES]

/-- Where keygen's entry block puts the fields of layer entry 3. -/
def KDATA : ℕ := 16777184

theorem dataBase_keygen : Riscv.dataBase (image .keygen) = 16777216 := by
  simp [Riscv.dataBase, image, keygenImage_data_length, MEMORY_BYTES]

theorem submission_sizes : submission.sizes = sizes := rfl
theorem submission_layout : submission.layout = layout := rfl

end ShrincsGolfCandidate.BigRung.Image
