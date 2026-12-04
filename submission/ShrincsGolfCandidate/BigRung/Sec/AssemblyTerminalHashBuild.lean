import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalProjection
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplayLayer
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvCache

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf AssemblyGame AssemblyStatements AssemblyReplay Sites

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem hashBuild : HashBuild := by
  intro a Q t g w hw sk hwide hkey
  obtain ⟨residual, hc⟩ := completion_of AssemblyInv.routingInv AssemblyInv.handlerLog AssemblyInv.cacheLogged
    a Q t g w hw sk (by change ¬ PrivateRate.hit sk w.2.1.1.1 = true; simp [hkey])
  have ho := TapeOrigin.origin_run (n := nD) (by decide) ((hbK g).parallelStateT (LayerDigest.layer nL))
    (MGL a Q) (([], AssemblySites.init0), LayerDigest.LState.init) t w hw
  have dout := fun m o hs => @digestOutcome_of_stored _ sk t w.2.2 ho hc.digest hc.rand m o hs
  obtain ⟨hl, _⟩ := project_of digestReplay layerReplay hw hwide hc.digest hc.layer dout
  refine ⟨residual, hc.cache, hc.digest, dout, hc.layer, ?_, hc.planted⟩
  intro key tr ht
  obtain ⟨hs, he⟩ := hl.stored key tr ht
  exact transcript_of_stored _ _ _ _ (by simp) _ _ _ hs fun j hj => by
    rw [Nat.zero_add]; exact hc.layer _ _ (he j hj)

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.hashBuild
