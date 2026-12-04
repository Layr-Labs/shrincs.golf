import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualCases
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalNodeFrames

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf Spec Sites BlindRates Extract.SpecBridge AssemblyGame AssemblyTerminal

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem noSecondPreimage {w : CutOut × St7} {g : Table sites.Site} {sk : SecretKey} {base : Hash}
    (he : AssemblyReplay.Explains g sk w base) (rows : ProbeRows w)
    (term : BlindSitesLazy.Terminal sites g w.2.1.1.2.1) :
    ∀ q ∈ w.1.2.filterMap probeOf, ¬ QEvent (FS (BlindSitesSound.overlay sites g base) sk).SecondPreimage q := by
  let hash := BlindSitesSound.overlay sites g base
  rintro _ hq ⟨call, hr, rfl, hcollision⟩
  exact notSiteCollision he rows term hq (collision_of_secondPreimage hash sk
    (fun range hit => AssemblyTerminal.fnodeCollision hash sk range hit)
    (fun range hit => AssemblyTerminal.onodeCollision hash sk range hit) hr hcollision)

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.noSecondPreimage
