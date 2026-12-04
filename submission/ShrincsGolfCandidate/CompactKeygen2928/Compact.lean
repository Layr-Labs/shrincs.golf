import ShrincsGolfCandidate.Sparse2928.Proof.Sparse2928Images
import ShrincsGolfCandidate.CompactKeygen2928.Transfer

/-! A 79-instruction key generator for the sparse scheme (2,926-byte transmitted signatures). It computes the same top-layer
WOTS leaves and Merkle root with the same hash requests as the scheme's original 2,116-byte image. -/

namespace ShrincsGolfCandidate.CompactKeygen2928.Compact
open ShrincsGolf ShrincsGolf.Riscv

def keygenCode : List (BitVec 32) := [
  0x10000913#32, 0x00003537#32, 0x20050613#32, 0x00000b13#32, 0x01400b93#32, 0x00000c13#32,
  0x04000593#32, 0x01049993#32, 0x00a9e9b3#32, 0x00000e13#32, 0x04600e93#32, 0x01cb1313#32,
  0x0069efb3#32, 0x001f8f13#32, 0x01003c83#32, 0x01803d03#32, 0x01e53023#32, 0x01953823#32,
  0x01a53c23#32, 0x00000073#32, 0x00063c83#32, 0x00863d03#32, 0x01063d83#32, 0x001dfd93#32,
  0x028d9d93#32, 0x01de7c63#32, 0x021e1313#32, 0x006fef33#32, 0x01bf6f33#32, 0x001e0e13#32,
  0xfc9ff06f#32, 0x004b1393#32, 0x00750333#32, 0x41933823#32, 0x41a33c23#32, 0x016d9f33#32,
  0x01ec6c33#32, 0x001b0b13#32, 0xf97b66e3#32, 0x40050513#32, 0x1009ef13#32, 0x018f6f33#32,
  0x01e53023#32, 0x18000593#32, 0x00449393#32, 0x02038613#32, 0x00000073#32, 0x00148493#32,
  0xf524e2e3#32, 0x00003537#32, 0x20056f93#32, 0x00195913#32, 0x06090063#32, 0x00000993#32,
  0x02000313#32, 0x02000613#32, 0x01099f13#32, 0x01ff6f33#32, 0x01e53023#32, 0x00033383#32,
  0x00753823#32, 0x00833383#32, 0x00753c23#32, 0x01033383#32, 0x02753023#32, 0x01833383#32,
  0x02753423#32, 0x04000593#32, 0x00000073#32, 0x02030313#32, 0x01060613#32, 0x00198993#32,
  0xfd29e0e3#32, 0x100003b7#32, 0x007f8fb3#32, 0xfa1ff06f#32, 0x00100293#32, 0x00000513#32,
  0x00000073#32
]

def keygenImage : Image := ⟨keygenCode, []⟩

def submission : Submission := Transfer.replace Sparse2928.Images.publicSubmission keygenImage

theorem keygen_bytes : keygenImage.byteSize = 316 := by decide +kernel

theorem keygen_data_base : dataBase keygenImage = 16777216 := by decide +kernel

theorem keygen_valid : keygenImage.Valid Sparse2928.Images.publicSizes Sparse2928.Images.layout := by
  constructor
  · rw [keygen_bytes]; decide
  · change (∀ b ∈ layoutBuffers Sparse2928.Images.layout Sparse2928.Images.publicSizes, _ ∧ _ ≤ dataBase keygenImage) ∧ _
    rw [keygen_data_base]
    simp [layoutBuffers, Sparse2928.Images.layout, Sparse2928.Images.publicSizes, DisjointBuffers]

theorem admission : submission.Admission := by
  refine ⟨by decide, ?_⟩
  intro p
  cases p
  · exact keygen_valid
  · exact Sparse2928.Images.public_admission.2 .sign
  · exact Sparse2928.Images.public_admission.2 .verify

end ShrincsGolfCandidate.CompactKeygen2928.Compact
