import ShrincsGolfCandidate.BigRung.M.Grouped.ForestJoin
import ShrincsGolfCandidate.BigRung.GroupedFast

namespace ShrincsGolfCandidate.BigRung.M.Grouped.FastJoin
open ShrincsGolf
open Ver.Start (Inputs)
open Spec (SigFlat partsOf frozen unpack digestCounter randomizer decodeSig)
set_option backward.isDefEq.respectTransparency false

theorem fast_eq (m : Message) (pk : PublicKey) (s : GroupedWire.Short) (flat : SigFlat)
    (hu : unpack (GroupedWire.expand0 s) = some flat) :
    let v : Inputs := ⟨m,pk,GroupedWire.expand0 s⟩
    GroupedSpec.fast m pk s =
      (DigestRun.groupSearch v (randomizer flat) (digestCounter flat) 106 >>=
        ForestJoin.afterSearch v flat) := by
  have hd : decodeSig frozen (GroupedWire.expand0 s) = some (partsOf flat) := by
    rw [Spec.decodeSig_bridge (GroupedWire.expand0 s),hu]; rfl
  have hb : (digestCounter flat)%106 = 0 :=
    (GroupedWire.base_counters s (partsOf flat) hd).1
  have ha : GroupedSpec.base (partsOf flat).dctr = digestCounter flat := by
    change digestCounter flat / 106 * 106 = digestCounter flat
    omega
  dsimp only
  unfold GroupedSpec.fast
  simp only [hd]
  unfold GroupedSpec.fastParts DigestRun.groupSearch
  rw [ha]
  rfl

theorem fast_none (m : Message) (pk : PublicKey) (s : GroupedWire.Short)
    (hu : unpack (GroupedWire.expand0 s) = none) : GroupedSpec.fast m pk s = pure false := by
  unfold GroupedSpec.fast
  rw [Spec.decodeSig_bridge (GroupedWire.expand0 s),hu]
  rfl

end ShrincsGolfCandidate.BigRung.M.Grouped.FastJoin
