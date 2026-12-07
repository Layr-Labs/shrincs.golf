import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPReplay3

/-!
# `M167_2832` (`B_7884_E10`) 3-State PairDP Replay Shard 4 (`q = 17`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4

open ShrincsGolfCandidate.M167_2832.PairDPKernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkShard4 : Bool :=
  runPairCached 17 buildPairTables == 9262209224698133311700992

theorem checkShard4_ok : checkShard4 = true := by decide +kernel

theorem pairDPVal_17 : pairDPVal 17 = 9262209224698133311700992 := by
  have h := checkShard4_ok
  unfold checkShard4 at h
  simp only [beq_iff_eq] at h
  exact (runPairCached_eq (by decide)).symm.trans h

end ShrincsGolfCandidate.M167_2832.PairDPReplay4
