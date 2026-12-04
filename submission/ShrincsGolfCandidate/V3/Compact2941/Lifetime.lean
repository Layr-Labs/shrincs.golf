import ShrincsGolfCandidate.V3.CompactLifetime
import ShrincsGolfCandidate.V3.Compact2941.Views

namespace ShrincsGolfCandidate.V3.Compact2941.Lifetime

theorem fits_of_joint (s : Spec.Sig) (h : CompactLifetime.Fits s) :
    Wire.fits (Wire.longView (Spec.encodeSig s)) := by
  apply Wire.fits_of_packable
  unfold Counters.packable Colex.Fits Colex.bars Counters.highs Wire.Parts.grouped
  simp only [Views.c0, Views.c1, Views.c2, Views.c3, Spec.decodeSig_encodeSig,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.div_div_eq_div_mul]
  unfold CompactLifetime.Fits at h
  rw [Fin.sum_univ_four] at h
  change _ / 102400 + _ / 114688 + _ / 139264 + _ / 83968 ≤ 54 at h
  change (s.ht 3).ctr.toNat / 83968 + ((s.ht 2).ctr.toNat / 139264 +
    ((s.ht 1).ctr.toNat / 114688 + (s.ht 0).ctr.toNat / 102400)) ≤ 54
  simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

end ShrincsGolfCandidate.V3.Compact2941.Lifetime
