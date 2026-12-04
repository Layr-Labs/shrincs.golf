import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualSteps
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalRouting
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf Spec Sites BlindRates Extract Extract.SpecBridge LabelsProofs AssemblyGame AssemblyTerminal

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

def SiteCollision (hash : Hash) (sk : SecretKey) (call : FCall) : Prop :=
  ∃ site : Site, sites.addr (frame frozen call) = some site ∧
    frame frozen call ≠ sites.wire site (labelTable hash sk) ∧
    low site.width (hash (frame frozen call)) = low site.width (labelTable hash sk site)

theorem StepFrame.collision {hash sk call site honest} (link : StepFrame hash sk call site honest)
    (hn : ¬ honest) (he : (FS hash sk).SecondPreimage call) : SiteCollision hash sk call :=
  ⟨site, link.addr, fun eq => hn (link.wire.mp eq), link.kept he⟩

theorem loggedSite {w : CutOut × St7} (rows : ProbeRows w) {q : Query} (hq : q ∈ w.1.2.filterMap probeOf)
    {site : Site} (ha : sites.addr q = some site) : q ∈ w.2.1.1.2.1.probes := by
  apply rows.site q hq <;> intro hc <;> have hn : sites.addr q = none := addr_eq_none_of_classOf (by tauto)
  all_goals exact Option.some_ne_none _ (ha.symm.trans hn)

theorem notSiteCollision {w : CutOut × St7} {g : Table sites.Site} {sk : SecretKey} {base : Hash}
    (he : AssemblyReplay.Explains g sk w base) (rows : ProbeRows w)
    (term : BlindSitesLazy.Terminal sites g w.2.1.1.2.1) {call : FCall}
    (hq : frame frozen call ∈ w.1.2.filterMap probeOf) :
    ¬ SiteCollision (BlindSitesSound.overlay sites g base) sk call := by
  rintro ⟨site, ha, hn, hout⟩
  have ht := he.table
  change g = labelTable (BlindSitesSound.overlay sites g base) sk at ht
  exact term.no_second_preimage he.cache (loggedSite rows hq ha) ha
    (fun eq => hn (eq.trans (congrArg (sites.wire site) ht)))
    (hout.trans (congrArg (fun t : Table sites.Site => low site.width (t site)) ht.symm))

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.notSiteCollision
