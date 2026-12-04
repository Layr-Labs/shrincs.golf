import ShrincsGolfCandidate.V3.CompactLifetime
import ShrincsGolfCandidate.V3.Compact2942.Views

namespace ShrincsGolfCandidate.V3.Compact2942.Lifetime

theorem packable_of_fits (s : Spec.Sig) (h : CompactLifetime.Fits s) :
    Counters.packable (Wire.longView (Spec.encodeSig s)).raw := by
  unfold Counters.packable Colex.Fits Colex.bars Counters.highs Wire.Parts.raw
  simp only [Views.c0, Views.c1, Views.c2, Views.c3, Spec.decodeSig_encodeSig,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  unfold CompactLifetime.Fits at h
  rw [Fin.sum_univ_four] at h
  change _ / 409600 + _ / 434176 + _ / 475136 + _ / 311296 ≤ 15 at h
  change (s.ht 3).ctr.toNat / 311296 + ((s.ht 2).ctr.toNat / 475136 +
    ((s.ht 1).ctr.toNat / 434176 + (s.ht 0).ctr.toNat / 409600)) ≤ 15
  simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

end ShrincsGolfCandidate.V3.Compact2942.Lifetime
