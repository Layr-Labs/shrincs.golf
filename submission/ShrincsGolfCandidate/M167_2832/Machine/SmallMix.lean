import ShrincsGolfCandidate.M167_2832.Codec

/-!
# Radix of the Merkle digits (`SmallMix.lean`)

`unpack_sig` and `pack_sig` use radix 67 for all 37 Merkle digits `144..180`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SmallMix

theorem merkleRad_eq : ∀ j < 37, smallRadList.getD (144 + j) 0 = 67 := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.SmallMix
