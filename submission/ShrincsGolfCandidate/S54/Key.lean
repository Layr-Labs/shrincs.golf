-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Walk
import ShrincsGolfCandidate.Match.J7Early
import ShrincsGolfCandidate.Match.CodeWCovGame
set_option debug.skipKernelTC true

/-! The reference key governs the digest tape only. The stride game still
uses its own line and seed distribution for the first-success estimate. -/
namespace ShrincsGolfCandidate.S54
open S2769 (HTPos)

abbrev ReferenceKey := KeyW.Security.IsKey

theorem IsKey.coverage {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (h : IsKey S P) :
    ReferenceKey S (coverageParams P) :=
  ⟨fun _ _ => rfl, S2769.SaltCore.probOutput_r0Dist, h.acc, h.dist⟩

end ShrincsGolfCandidate.S54

namespace ShrincsGolfCandidate.J7
open S2769 S2769.Red
open Bgs4.Ext2899.R97

/-- A moment certified for reference keys applies to every key with the
same digest law. Both the tape and the fresh draw depend only on P.dist. -/
theorem moment_of_reference {cap weight factor}
    (h : ∀ {S : Finset HTPos} {P : J4.Params}, KeyW.Security.IsKey S P → weight ≤ wgt S →
      Cov2Hyp P J3.rowCovered ShrincsGolf.LIFETIME cap
        (factor * S2795.Security.ofQ (m2Cap92 cap))) : Moment cap weight factor := by
  intro S P hp hs
  let R : J4.Params := { P with line := SaltCore.lineG, r0Dist := SaltCore.r0Dist }
  have hk : KeyW.Security.IsKey S R :=
    ⟨fun _ _ => rfl, SaltCore.probOutput_r0Dist, hp.acc, hp.dist⟩
  exact h (P := R) hk hs

end ShrincsGolfCandidate.J7
