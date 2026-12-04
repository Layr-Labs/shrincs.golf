import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualSecond
import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualHidden
import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualLayer
import ShrincsGolfCandidate.BigRung.Sec.AssemblyCutProofsLog
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvHandlerLog

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf AssemblyTerminal AssemblyReplay

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem noEvents : AssemblyReplay.NoEvents := by
  intro a Q t g w hw sk _ hhit hwide _ base he _ term
  have rows := probeRows_of AssemblyCutProofs.logPerm AssemblyInv.routingInv AssemblyInv.handlerLog a Q t g w hw
  have origin := (project_of digestReplay layerReplay hw hwide he.dtable he.ltable he.dout).1
  refine ⟨?_, rows.mdig⟩
  intro b rq hr q hq
  exact ⟨noSecondPreimage he rows term q hq,
    noHiddenGuess a Q t g w hw hwide sk base he rows term b rq hr q hq,
    noLayerMatch a Q t g w hw sk base he rows origin hhit q hq⟩

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.noEvents
