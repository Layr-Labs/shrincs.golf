import ShrincsGolfCandidate.M167_2832.PairDPTableCert3c

/-!
# PairDP Table Certificate 3d (`sqSM` for `z = 20..21` + assembly)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert3d

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3a
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3b
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3c

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert3d : Bool :=
  (List.range' 20 2).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z

theorem checkCert3d_ok : checkCert3d = true := by decide +kernel

theorem sqSMLit_get_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] sqSMLit z = buildSqSM_z k2MLit z := by
  by_cases h14 : z < 14
  · exact beq_iff_eq.mp (List.all_eq_true.mp checkCert3a_ok z (List.mem_range.mpr h14))
  · by_cases h18 : z < 18
    · have hmem : z ∈ List.range' 14 4 := by
        rw [List.mem_range']; exact ⟨z - 14, by omega, by omega⟩
      exact beq_iff_eq.mp (List.all_eq_true.mp checkCert3b_ok z hmem)
    · by_cases h20 : z < 20
      · have hmem : z ∈ List.range' 18 2 := by
          rw [List.mem_range']; exact ⟨z - 18, by omega, by omega⟩
        exact beq_iff_eq.mp (List.all_eq_true.mp checkCert3c_ok z hmem)
      · have hmem : z ∈ List.range' 20 2 := by
          rw [List.mem_range']; exact ⟨z - 20, by unfold Q_PAIR at hz; omega, by omega⟩
        exact beq_iff_eq.mp (List.all_eq_true.mp checkCert3d_ok z hmem)

end ShrincsGolfCandidate.M167_2832.PairDPTableCert3d
