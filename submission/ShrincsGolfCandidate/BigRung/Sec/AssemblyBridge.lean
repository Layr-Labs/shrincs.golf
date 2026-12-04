import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeLaw

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Sites AssemblyGame
open BlindDisclosure (slots)
open LayerDigest (LState)

theorem bridgeB : AssemblyStatements.BridgeB := by
  intro α p sk tape E
  let event (z : Observed α) := (E z.1.1.1 ∨ z.2 = true) ∨ z.1.1.2.advance = true
  have h : Pr[event | observeSplit <$> (simulateQ (splitHandler sk) (Pfull p)).run
      (((∅, false), LState.init), TapeDigest.init tape)] =
      Pr[event | observeLog sk <$> Circuit.honestLaw sites slots CircuitScheme.order (a3 p tape)] := by
    rw [probEvent_def, bridgeLaw, ← probEvent_def]
  rw [probEvent_map, probEvent_map] at h
  exact h.le

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.monitored_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.public_random
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.bridgeB
