-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.Sizes
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
section
namespace A156.Images
open ShrincsGolf A156.Yukon
def layout : Layout :=
  { secretKey := 0, publicKey := 32, message := 48, signature := 80 }
def impl (key sign verify : Riscv.Image) : Implementation :=
  ⟨layout, fun
    | .keygen => key
    | .sign => sign
    | .verify => verify⟩
structure Chunk where
  count : Nat
  value : Nat
def fields (width : Nat) (parts : List Chunk) : List (BitVec width) :=
  parts.flatMap (fun part =>
    (List.range part.count).map fun j => BitVec.ofNat width (part.value >>> (width*j)))
def unpack (code data : List Chunk) : Riscv.Image :=
  ⟨fields 32 code, fields 8 data⟩
theorem fields_length (width : Nat) (parts : List Chunk) :
    (fields width parts).length = (parts.map Chunk.count).sum := by
  simp [fields, List.length_flatMap]
theorem unpack_size (code data : List Chunk) :
    (unpack code data).byteSize =
      4 * (code.map Chunk.count).sum + (data.map Chunk.count).sum := by
  simp [Riscv.Image.byteSize, unpack, fields_length]
theorem valid_of_size (im : Riscv.Image) (size : im.byteSize < MAX_PROGRAM_BYTES) :
    im.Valid exactSizes layout := by
  refine ⟨size, ?_, by decide⟩
  have low : 2828 ≤ Riscv.dataBase im := by
    unfold Riscv.dataBase MEMORY_BYTES
    unfold Riscv.Image.byteSize MAX_PROGRAM_BYTES at size
    omega
  intro b inside
  simp only [Riscv.layoutBuffers, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl|rfl|rfl|rfl <;>
    exact ⟨by decide, Nat.le_trans (by decide) low⟩
theorem admission {key sign verify : Riscv.Image}
    (k : key.byteSize < MAX_PROGRAM_BYTES) (s : sign.byteSize < MAX_PROGRAM_BYTES)
    (v : verify.byteSize < MAX_PROGRAM_BYTES) :
    (submitted (impl key sign verify)).Admission := by
  refine ⟨show exactSizes.Valid from by decide, ?_⟩
  intro p
  cases p
  · exact valid_of_size key k
  · exact valid_of_size sign s
  · exact valid_of_size verify v
theorem bytes_bound {key sign verify : Riscv.Image} :
    (submitted (impl key sign verify)).sizes.signature = 2738 := rfl
end A156.Images
end

