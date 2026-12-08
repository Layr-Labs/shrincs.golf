import ShrincsGolfCandidate.M167_2832.PairDPTableCert4d
import ShrincsGolfCandidate.M167_2832.PairDPTableCert4a
import ShrincsGolfCandidate.M167_2832.PairDPTableCert4b
import ShrincsGolfCandidate.M167_2832.PairDPTableCert4c

/-!
# PairDP Table Certificate 4e (`wVsDiffM` for `z = 22` + assembly)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert4e

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableCert4a
open ShrincsGolfCandidate.M167_2832.PairDPTableCert4b
open ShrincsGolfCandidate.M167_2832.PairDPTableCert4c
open ShrincsGolfCandidate.M167_2832.PairDPTableCert4d

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert4e : Bool :=
  listGet [] wVsDiffMLit 22 == buildKSplit_z false 22

theorem checkCert4e_ok : checkCert4e = true := by decide +kernel

theorem wVsDiffMLit_get_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] wVsDiffMLit z = buildKSplit_z false z := by
  by_cases h14 : z < 14
  · exact beq_iff_eq.mp (List.all_eq_true.mp cert4a_m_ok z (List.mem_range.mpr h14))
  · by_cases h18 : z < 18
    · have hmem : z ∈ List.range' 14 4 := by rw [List.mem_range']; exact ⟨z - 14, by omega, by omega⟩
      exact beq_iff_eq.mp (List.all_eq_true.mp checkCert4b_ok z hmem)
    · by_cases h20 : z < 20
      · have hmem : z ∈ List.range' 18 2 := by rw [List.mem_range']; exact ⟨z - 18, by omega, by omega⟩
        exact beq_iff_eq.mp (List.all_eq_true.mp checkCert4c_ok z hmem)
      · by_cases h22 : z < 22
        · have hmem : z ∈ List.range' 20 2 := by rw [List.mem_range']; exact ⟨z - 20, by omega, by omega⟩
          exact beq_iff_eq.mp (List.all_eq_true.mp checkCert4d_ok z hmem)
        · have heq : z = 22 := by unfold Q_PAIR at hz; omega
          subst heq; exact beq_iff_eq.mp checkCert4e_ok

private theorem listGet_eq_getElem {α : Type} (d : α) (l : List α) (j : Nat) (hj : j < l.length) :
    listGet d l j = l[j]'hj := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih => cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)

theorem wVsDiffMLit_eq : wVsDiffMLit = buildKSplitTbl false := by
  have hlen : wVsDiffMLit.length = Q_PAIR + 1 := rfl
  unfold buildKSplitTbl
  apply List.ext_getElem
  · rw [hlen, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i ≤ Q_PAIR := by rw [hlen] at h1; omega
    rw [← listGet_eq_getElem [] wVsDiffMLit i h1, wVsDiffMLit_get_eq hi]; simp

end ShrincsGolfCandidate.M167_2832.PairDPTableCert4e
