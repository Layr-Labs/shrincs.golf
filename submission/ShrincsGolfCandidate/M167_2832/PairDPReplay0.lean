import ShrincsGolfCandidate.M167_2832.PairDPKernel

/-!
# `M167_2832` (`B_7884_E10`) 3-State PairDP Replay Shard 0 (`q = 1..11`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0

open ShrincsGolfCandidate.M167_2832.PairDPKernel

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkShard0 : Bool :=
  let tbl := buildPairTables
  (runPairCached 1 tbl == 1) &&
  (runPairCached 2 tbl == 1194083322479544) &&
  (runPairCached 3 tbl == 24096685070152627) &&
  (runPairCached 4 tbl == 265146693848783935) &&
  (runPairCached 5 tbl == 2079253010804487440) &&
  (runPairCached 6 tbl == 12941980109484590039) &&
  (runPairCached 7 tbl == 67806036766076516101) &&
  (runPairCached 8 tbl == 310319825961472991297) &&
  (runPairCached 9 tbl == 1272637315287969936707) &&
  (runPairCached 10 tbl == 4764576851988339718933) &&
  (runPairCached 11 tbl == 16515289612883438962444)

theorem checkShard0_ok : checkShard0 = true := by decide +kernel

private theorem shard0_conj :
    runPairCached 1 buildPairTables = 1 ∧
    runPairCached 2 buildPairTables = 1194083322479544 ∧
    runPairCached 3 buildPairTables = 24096685070152627 ∧
    runPairCached 4 buildPairTables = 265146693848783935 ∧
    runPairCached 5 buildPairTables = 2079253010804487440 ∧
    runPairCached 6 buildPairTables = 12941980109484590039 ∧
    runPairCached 7 buildPairTables = 67806036766076516101 ∧
    runPairCached 8 buildPairTables = 310319825961472991297 ∧
    runPairCached 9 buildPairTables = 1272637315287969936707 ∧
    runPairCached 10 buildPairTables = 4764576851988339718933 ∧
    runPairCached 11 buildPairTables = 16515289612883438962444 := by
  have h := checkShard0_ok
  unfold checkShard0 at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem pairDPVal_1 : pairDPVal 1 = 1 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.1

theorem pairDPVal_2 : pairDPVal 2 = 1194083322479544 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.1

theorem pairDPVal_3 : pairDPVal 3 = 24096685070152627 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.1

theorem pairDPVal_4 : pairDPVal 4 = 265146693848783935 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.1

theorem pairDPVal_5 : pairDPVal 5 = 2079253010804487440 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.1

theorem pairDPVal_6 : pairDPVal 6 = 12941980109484590039 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.2.1

theorem pairDPVal_7 : pairDPVal 7 = 67806036766076516101 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.2.2.1

theorem pairDPVal_8 : pairDPVal 8 = 310319825961472991297 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.2.2.2.1

theorem pairDPVal_9 : pairDPVal 9 = 1272637315287969936707 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.2.2.2.2.1

theorem pairDPVal_10 : pairDPVal 10 = 4764576851988339718933 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.2.2.2.2.2.1

theorem pairDPVal_11 : pairDPVal 11 = 16515289612883438962444 :=
  (runPairCached_eq (by decide)).symm.trans shard0_conj.2.2.2.2.2.2.2.2.2.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay0
