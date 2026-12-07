import ShrincsGolfCandidate.M167_2832.PairDPCheckpoint

/-! `M167_2832` 3-State PairDP Replay Shard 0 (`q = 1..6`) -/

namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0

open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTablesLit (pairTablesLit)
open ShrincsGolfCandidate.M167_2832.PairDPCheckpoint

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem chk_q1 : (runPairCached 1 pairTablesLit == 1) = true := by decide +kernel
theorem pairDPVal_1 : pairDPVal 1 = 1 :=
  pairDPVal_of_runLit (by decide) (beq_iff_eq.mp chk_q1)

private theorem chk_q2 : (runPairCached 2 pairTablesLit == 1194083322479544) = true := by decide +kernel
theorem pairDPVal_2 : pairDPVal 2 = 1194083322479544 :=
  pairDPVal_of_runLit (by decide) (beq_iff_eq.mp chk_q2)

private theorem chk_q3 : (runPairCached 3 pairTablesLit == 24096685070152627) = true := by decide +kernel
theorem pairDPVal_3 : pairDPVal 3 = 24096685070152627 :=
  pairDPVal_of_runLit (by decide) (beq_iff_eq.mp chk_q3)

private theorem chk_q4 : (runPairCached 4 pairTablesLit == 265146693848783935) = true := by decide +kernel
theorem pairDPVal_4 : pairDPVal 4 = 265146693848783935 :=
  pairDPVal_of_runLit (by decide) (beq_iff_eq.mp chk_q4)

private theorem chk_q5 : (runPairCached 5 pairTablesLit == 2079253010804487440) = true := by decide +kernel
theorem pairDPVal_5 : pairDPVal 5 = 2079253010804487440 :=
  pairDPVal_of_runLit (by decide) (beq_iff_eq.mp chk_q5)

private theorem chk_q6 : (runPairCached 6 pairTablesLit == 12941980109484590039) = true := by decide +kernel
theorem pairDPVal_6 : pairDPVal 6 = 12941980109484590039 :=
  pairDPVal_of_runLit (by decide) (beq_iff_eq.mp chk_q6)

end ShrincsGolfCandidate.M167_2832.PairDPReplay0
