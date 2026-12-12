import ShrincsGolfCandidate.Match.SkelCorrTree

/-! # Matched bits on the way to a leaf are those of the wire format (`SkelCorrBits.lean`) -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

theorem bits_ht : ∀ l < 4, ∀ lf < htN l, bitsOn (htShape l) (leafRoute l lf) =
    some (if shallow l lf = 1 then mNonceSh l else mNonce l, (List.range (pathLen l lf)).map fun j => layBits l lf j) := by
  decide +kernel
theorem bits_fts : ∀ s < 3, ∀ o < 2 ^ (4 + s), bitsOn (ftsShape (4 + s)) (route (4 + s) o) = some (mNonce 4, (List.range (4 + s)).map (ftsBits (4 + s))) := by
  decide +kernel

end ShrincsGolfCandidate.S2769.Corr
