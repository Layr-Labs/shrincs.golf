-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
import ShrincsGolfCandidate.S54.Walk
import ShrincsGolfCandidate.Match.J7Early
import ShrincsGolfCandidate.Match.CodeWCovGame
set_option debug.skipKernelTC true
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
end ShrincsGolfCandidate.J7
