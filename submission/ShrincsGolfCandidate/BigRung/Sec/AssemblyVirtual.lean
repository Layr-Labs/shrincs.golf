import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualEvents
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalHashBuild
import ShrincsGolfCandidate.BigRung.Sec.AssemblyHonest

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

theorem virtualHash : AssemblyTerminal.VirtualHash :=
  AssemblyReplay.virtualHash_of AssemblyTerminal.hashBuild AssemblyReplay.digestReplay
    AssemblyReplay.layerReplay AssemblyHonest.perOpHonest noEvents

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.virtualHash
