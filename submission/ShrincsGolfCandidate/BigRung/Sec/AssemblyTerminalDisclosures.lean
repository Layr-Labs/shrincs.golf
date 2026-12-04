import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalDiscloseGame
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalDiscloseSign
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplayLayer
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRequests

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec AssemblyGame Sites BlindRates AssemblyReplay
open BlindDisclosure (Disc slots)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- Every slot in the observed site's base is justified by an honest disclosure of an actual
signing request. This holds for *every* explaining residual, and needs only the clear WIDE flag. -/
theorem disclosureSubset (a : Adversary sizes) (Q : ℕ) (t : List TapeDigest.Row) (g : Table sites.Site)
    (w : CutOut × St7) (hw : w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)))
    (hwide : w.2.2.advance = false) (sk : SecretKey) (base : Hash) (he : Explains g sk w base)
    (b : Bool) (rq : List Message) (hr : w.1.1 = some (b, rq)) :
    let hash := BlindSitesSound.overlay sites g base
    w.2.1.1.2.1.base ⊆ BlindSitesSound.disclosed slots ((histOf hash sk rq).filterMap fun e => Labels.discPure hash sk e.1) := by
  let hash := BlindSitesSound.overlay sites g base
  let ds := (histOf hash sk rq).filterMap fun e => Labels.discPure hash sk e.1
  let pol : DiscPolicy := ⟨g, hash, requestOrFail w.2.2, BlindSitesSound.disclosed slots ds⟩
  have hguard := disclosureGuard pol sk w.2.2 he.table rfl he.dout (fun m hm d hd => by
    obtain ⟨sig, hs⟩ := sign_of_discPure hash sk m hd
    have hreq := (AssemblyInv.digestRequests a Q t g w hw b rq hr).1 m hm
    have hmem : (m, sig) ∈ histOf hash sk rq := List.mem_filterMap.mpr
      ⟨m, hreq, Option.map_eq_some_iff.mpr ⟨sig, hs, rfl⟩⟩
    have hdisc : d ∈ ds := List.mem_filterMap.mpr ⟨(m, sig), hmem, hd⟩
    exact fun u hu => BlindSitesSound.mem_disclosed.mpr ⟨d, hdisc, hu⟩) (cutG a Q)
  obtain ⟨_, hsite⟩ := project_of digestReplay layerReplay hw hwide he.dtable he.ltable
    (answers := requestOrFail w.2.2) (fun m o ho => by simp [requestOrFail, ho])
  exact base_of_guard pol (MGL a Q) hguard ([], AssemblySites.init0)
    (Finset.empty_subset _) (w.1, w.2.1.1) hsite

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.disclosureSubset
