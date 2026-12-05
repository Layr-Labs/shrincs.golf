import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.CompactKeygen2928.Transfer

/-! A 75-instruction key generator for the sparse 2,928-byte scheme. It computes the same top-layer
WOTS leaves and Merkle root with the same hash requests as the scheme's original 2,116-byte image. -/

namespace ShrincsGolfCandidate.CompactKeygen2928.Compact
open ShrincsGolf ShrincsGolf.Riscv

def keygenCode : List (BitVec 32) := [
  0x00002937#32, 0x00003537#32, 0x0014d613#32, 0x02060613#32, 0x00000b13#32, 0x01400b93#32,
  0x10000c13#32, 0x04000593#32, 0x00b49993#32, 0x00a9e9b3#32, 0x00000e13#32, 0x04600e93#32,
  0x01cb1313#32, 0x0069efb3#32, 0x001f8f13#32, 0x01003c83#32, 0x01803d03#32, 0x01e53023#32,
  0x01953823#32, 0x01a53c23#32, 0x00000073#32, 0x00063c83#32, 0x00863d03#32, 0x01063d83#32,
  0x001dfd93#32, 0x028d9d93#32, 0x01de7c63#32, 0x021e1313#32, 0x006fef33#32, 0x01bf6f33#32,
  0x001e0e13#32, 0xfc9ff06f#32, 0x004b1393#32, 0x00750333#32, 0x41933823#32, 0x41a33c23#32,
  0x016d9f33#32, 0x01ec6c33#32, 0x001b0b13#32, 0xf97b66e3#32, 0x40050513#32, 0x0189ef33#32,
  0x01e53023#32, 0x18000593#32, 0x00000073#32, 0x02048493#32, 0xf524e6e3#32, 0x00003537#32,
  0x20056f93#32, 0x00195913#32, 0x05796c63#32, 0x00000993#32, 0x02000613#32, 0x00b99f13#32,
  0x01ff6f33#32, 0x01e53023#32, 0x0209b383#32, 0x00753823#32, 0x0289b383#32, 0x00753c23#32,
  0x0309b383#32, 0x02753023#32, 0x0389b383#32, 0x02753423#32, 0x04000593#32, 0x00000073#32,
  0x01060613#32, 0x02098993#32, 0xfd29e2e3#32, 0x100003b7#32, 0x007f8fb3#32, 0xfa9ff06f#32,
  0x00100293#32, 0x00000513#32, 0x00000073#32
]

def keygenImage : Image := ⟨keygenCode, []⟩

def submission : Submission := Transfer.replace Sparse2928.Images.submission keygenImage

theorem keygen_bytes : keygenImage.byteSize = 300 := by decide +kernel

theorem keygen_data_base : dataBase keygenImage = 16777216 := by decide +kernel

theorem keygen_valid : keygenImage.Valid Sparse2928.Images.sizes Sparse2928.Images.layout := by
  constructor
  · rw [keygen_bytes]; decide
  · change (∀ b ∈ layoutBuffers Sparse2928.Images.layout Sparse2928.Images.sizes, _ ∧ _ ≤ dataBase keygenImage) ∧ _
    rw [keygen_data_base]
    simp [layoutBuffers, Sparse2928.Images.layout, Sparse2928.Images.sizes, DisjointBuffers]

theorem admission : submission.Admission := by
  refine ⟨by decide, ?_⟩
  intro p
  cases p
  · exact keygen_valid
  · exact Sparse2928.Images.sign_valid
  · exact Sparse2928.Images.verify_valid

end ShrincsGolfCandidate.CompactKeygen2928.Compact
