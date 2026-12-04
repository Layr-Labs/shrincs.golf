import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvHandlerLog

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyInv

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.BigRung AssemblyGame

theorem cacheLogged : AssemblyStatements.CacheLogged := by
  intro α p t g w hw
  apply runSiteInv g (fun ks => ∀ q, ks.2.1.cache q ≠ none → q ∈ ks.2.1.probes) ?_ p (st0 t) ?_ w hw
  · intro op ks hs v hv rec q hq
    obtain ⟨hl, hc⟩ := handlerEffect op ks.2.1 v hv
    change q ∈ v.2.probes
    rw [hl, List.mem_append]
    exact (hc q hq).imp_right (hs q)
  · intro q hq
    exact (hq rfl).elim

#print axioms cacheLogged

end ShrincsGolfCandidate.BigRung.Sec.AssemblyInv
