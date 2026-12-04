/-
Image.Admission (MLIB). The submission of the big rung: sizes (`S = 3,312`), the layout of
`big/rv/build/manifest.json` (message 0, secret key 32, public key 64, signature 2048) and the three image
literals; `admission` (the contract's `Submission.Admission`: sizes, image size limit, buffers 8-aligned,
pairwise disjoint and below the data base) by `decide`; the image byte sizes (`algorithm_bytes`:
856 + 3,172 + 2,628 = 6,656), the data base `0xFFFE00` of the sign and verify images (they embed only
the count tables; the layer entries and constants below are written by their setup code) and the
top of memory for keygen, which carries no data table.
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
theorem image_bytes : keygenImage.byteSize = 856 ∧ signImage.byteSize = 3172 ∧
    verifyImage.byteSize = 2628 := by
  simp only [Riscv.Image.byteSize, keygenImage_code_length, signImage_code_length,
    verifyImage_code_length, keygenImage_data_length, signImage_data_length, verifyImage_data_length]
  decide

/-- **`algorithm_bytes`**: `A = 856 + 3,172 + 2,628 = 6,656`. -/
theorem algorithm_bytes :
    (image .keygen).byteSize + (image .sign).byteSize + (image .verify).byteSize = 6656 := by
  obtain ⟨h1, h2, h3⟩ := image_bytes
  simp only [image, h1, h2, h3]

/-- Sign and verify embed the last 500 table bytes (the count tables), so their data base is
`DATA.base + 416 = 0xFFFE00`, the address of CNTA. -/
theorem image_data_length (p : Program) (hp : p ≠ .keygen) : (image p).data.length = 500 := by
  cases p
  · exact absurd rfl hp
  · exact signImage_data_length
  · exact verifyImage_data_length

theorem image_data (p : Program) (hp : p ≠ .keygen) : (image p).data = tailBytes := by
  cases p
  · exact absurd rfl hp
  all_goals rfl

theorem dataBase_image (p : Program) (hp : p ≠ .keygen) : Riscv.dataBase (image p) = Rv.DATA.base + 416 :=
  Rv.dataBase_928 _ (image_data_length p hp)

/-- The keygen image has no data, so its data base is the top of memory. -/
theorem dataBase_keygen : Riscv.dataBase (image .keygen) = 2 ^ 24 := by
  simp [Riscv.dataBase, image, keygenImage, MEMORY_BYTES]

theorem submission_sizes : submission.sizes = sizes := rfl
theorem submission_layout : submission.layout = layout := rfl

end ShrincsGolfCandidate.BigRung.Image
