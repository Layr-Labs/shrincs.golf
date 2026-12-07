import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPReplay0

/-!
# `M167_2832` (`B_7884_E10`) 3-State PairDP Replay Shard 1 (`q = 12..14`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1

open ShrincsGolfCandidate.M167_2832.PairDPKernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkShard1 : Bool :=
  let tbl := buildPairTables
  (runPairCached 12 tbl == 53587932243063123471317) &&
  (runPairCached 13 tbl == 164203793834745086543535) &&
  (runPairCached 14 tbl == 478564543191282822318292)

theorem checkShard1_ok : checkShard1 = true := by decide +kernel

private theorem shard1_conj :
    runPairCached 12 buildPairTables = 53587932243063123471317 ∧
    runPairCached 13 buildPairTables = 164203793834745086543535 ∧
    runPairCached 14 buildPairTables = 478564543191282822318292 := by
  have h := checkShard1_ok
  unfold checkShard1 at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pairDPVal_12 : pairDPVal 12 = 53587932243063123471317 :=
  (runPairCached_eq (by decide)).symm.trans shard1_conj.1

theorem pairDPVal_13 : pairDPVal 13 = 164203793834745086543535 :=
  (runPairCached_eq (by decide)).symm.trans shard1_conj.2.1

theorem pairDPVal_14 : pairDPVal 14 = 478564543191282822318292 :=
  (runPairCached_eq (by decide)).symm.trans shard1_conj.2.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay1
