import ShrincsGolfCandidate.Bgs4.Ext2899.OccTraceBridgeV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccBoundV5

/-! The exact scheme coverage probability is bounded by the V5 occupancy evaluator. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899

open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (keptEquiv9)
open ShrincsGolfCandidate.RhoB2.DeBruijn (initialRun)

theorem exactBgsCover_le_ub (q : ℕ) :
    exactBgsCover q ≤ ratToENNReal (Occ.bgsCoverUb q) := by
  by_cases h0 : q = 0
  · subst q
    simp [exactBgsCover_zero, Occ.bgsCoverUb, ratToENNReal]
  by_cases hq : q ≤ Occ.Q_MAX
  · rw [exactBgsCover_eq_initialRun, Occ.bgsCoverUb, if_neg h0, if_pos hq]
    apply ratToENNReal_mono
    exact Occ.initialRun_clamped keptEquiv9 (Nat.pos_of_ne_zero h0) hq
  · simpa [Occ.bgsCoverUb, h0, hq, ratToENNReal] using exactBgsCover_le_one q

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
