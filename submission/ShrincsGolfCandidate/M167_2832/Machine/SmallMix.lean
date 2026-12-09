import ShrincsGolfCandidate.M167_2832.Codec

/-!
# Radix of the Merkle digits (`SmallMix.lean`)

`unpack_sig` and `pack_sig` use mixed radices `mHi (wireMerkleExtra j) ∈ {17280, 11520}`
for the 37 uncarried Merkle digits `143..179`, encoded by the 37-bit mask `MASK_37 = 0x1038381e0e`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SmallMix

open ShrincsGolfCandidate.M167_2832

abbrev MASK_37 : Nat := 0x1038381e0e

def merkleRadAt (j : Nat) : Nat :=
  if (MASK_37 / 2 ^ j) % 2 = 0 then 17280 else 11520

theorem merkleRad_eq : ∀ j < 37, smallRadList.getD (143 + j) 0 = merkleRadAt j := by decide +kernel

theorem merkleRadAt_eq_mHi : ∀ j < 37, merkleRadAt j = mHi (wireMerkleExtra j) := by decide +kernel

theorem merkleRadAt_pos (j : Nat) : 0 < merkleRadAt j := by
  unfold merkleRadAt; split_ifs <;> decide

theorem merkleRadAt_le (j : Nat) : merkleRadAt j ≤ 17280 := by
  unfold merkleRadAt; split_ifs <;> decide

end ShrincsGolfCandidate.M167_2832.Machine.SmallMix
