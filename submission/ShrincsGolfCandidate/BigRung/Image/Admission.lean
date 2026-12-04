/-
Image.Admission (MLIB). The submission of the big rung: sizes (`S = 3,312`), the layout of
`big/rv/build/manifest.json` (message 0, secret key 32, public key 64, signature 2048) and the three image
literals; `admission` (the contract's `Submission.Admission`: sizes, image size limit, buffers 8-aligned,
pairwise disjoint and below the data base) by `decide`; the image byte sizes (`algorithm_bytes`:
860 + 2,972 + 2,428 = 6,260) and the data base `0xFFFE60` of the signing and verification images.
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
theorem image_bytes : keygenImage.byteSize = 860 ∧ signImage.byteSize = 2972 ∧
    verifyImage.byteSize = 2428 := by
  simp only [Riscv.Image.byteSize, keygenImage_code_length, signImage_code_length,
    verifyImage_code_length, keygenImage_data_length, signImage_data_length, verifyImage_data_length]
  decide

/-- **`algorithm_bytes`**: `A = 860 + 2,972 + 2,428 = 6,260`. -/
theorem algorithm_bytes :
    (image .keygen).byteSize + (image .sign).byteSize + (image .verify).byteSize = 6260 := by
  obtain ⟨h1, h2, h3⟩ := image_bytes
  simp only [image, h1, h2, h3]

/-- The signer and verifier store the first 404 bytes of the table (`tableData`). -/
theorem image_data_length (p : Program) (hp : p ≠ .keygen) : (image p).data.length = 404 := by
  cases p with
  | keygen => exact False.elim (hp rfl)
  | sign => exact tableData_length
  | verify => exact tableData_length

theorem image_data (p : Program) (hp : p ≠ .keygen) : (image p).data = tableData := by
  cases p with
  | keygen => exact False.elim (hp rfl)
  | sign => rfl
  | verify => rfl

/-- Their data base, where `sp` starts: `0xFFFE60`. -/
theorem dataBase_image (p : Program) (hp : p ≠ .keygen) : Riscv.dataBase (image p) = 16776800 := by
  unfold Riscv.dataBase
  rw [image_data_length p hp]
  decide

theorem submission_sizes : submission.sizes = sizes := rfl
theorem submission_layout : submission.layout = layout := rfl

end ShrincsGolfCandidate.BigRung.Image
