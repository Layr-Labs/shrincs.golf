import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPReplay1

/-!
# `M167_2832` (`B_7884_E10`) 3-State PairDP Replay Shard 2 (`q = 15`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2

open ShrincsGolfCandidate.M167_2832.PairDPKernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkShard2 : Bool :=
  runPairCached 15 buildPairTables == 1334458332385354990174595

theorem checkShard2_ok : checkShard2 = true := by decide +kernel

theorem pairDPVal_15 : pairDPVal 15 = 1334458332385354990174595 := by
  have h := checkShard2_ok
  unfold checkShard2 at h
  simp only [beq_iff_eq] at h
  exact (runPairCached_eq (by decide)).symm.trans h

end ShrincsGolfCandidate.M167_2832.PairDPReplay2
