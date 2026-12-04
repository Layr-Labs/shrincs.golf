import ShrincsGolfCandidate.Bgs4.CompactIdeal
import ShrincsGolfCandidate.Bgs4.CompactWireViews
namespace ShrincsGolfCandidate.Bgs4.CompactIdeal
open ShrincsGolf Scheme
open scoped BigOperators
theorem goodFits : GoodFits := by
  intro p hp hf hs
  unfold CompactWire.FitsRaw
  rw [CompactWire.raw_eq _ p (decodeSig_encodeSig p hp)]
  refine ⟨hf, ?_⟩
  simp only [CompactColex.bars, CompactWire.high, List.sum_cons, List.sum_nil]
  have hs2 : (∑ l : Fin 4, (p.ctrsHt l).toNat / CompactPath.width l) ≤ 12 := hs
  rw [Fin.sum_univ_four] at hs2
  change (p.ctrsHt ⟨0,by decide⟩).toNat/524288 + (p.ctrsHt ⟨1,by decide⟩).toNat/524288 +
    (p.ctrsHt ⟨2,by decide⟩).toNat/262144 + (p.ctrsHt ⟨3,by decide⟩).toNat/1048576 ≤ 12 at hs2
  clear hs
  omega
end ShrincsGolfCandidate.Bgs4.CompactIdeal
#print axioms ShrincsGolfCandidate.Bgs4.CompactIdeal.goodFits
