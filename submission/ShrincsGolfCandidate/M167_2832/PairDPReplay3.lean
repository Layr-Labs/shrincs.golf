import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPReplay2

/-!
# `M167_2832` (`B_7884_E10`) 3-State PairDP Replay Shard 3 (`q = 16`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPReplay3

open ShrincsGolfCandidate.M167_2832.PairDPKernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkShard3 : Bool :=
  runPairCached 16 buildPairTables == 3577865910804451205489712

theorem checkShard3_ok : checkShard3 = true := by decide +kernel

theorem pairDPVal_16 : pairDPVal 16 = 3577865910804451205489712 := by
  have h := checkShard3_ok
  unfold checkShard3 at h
  simp only [beq_iff_eq] at h
  exact (runPairCached_eq (by decide)).symm.trans h

end ShrincsGolfCandidate.M167_2832.PairDPReplay3
