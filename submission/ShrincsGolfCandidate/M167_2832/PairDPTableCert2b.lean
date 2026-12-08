import ShrincsGolfCandidate.M167_2832.PairDPTableCert2a

/-!
# PairDP Table Certificate 2b (`w1Same` for `z = 17..22` + assembly)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert2b

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableCert2a

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert2b : Bool :=
  (List.range' 17 6).all fun z => listGet [] w1SameLit z == buildW1Same_z sqLocLit z

theorem checkCert2b_ok : checkCert2b = true := by decide +kernel

theorem w1SameLit_get_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] w1SameLit z = buildW1Same_z sqLocLit z := by
  by_cases h17 : z < 17
  · exact beq_iff_eq.mp (List.all_eq_true.mp cert2a_w1_ok z (List.mem_range.mpr h17))
  · have hmem : z ∈ List.range' 17 6 := by
      rw [List.mem_range']; exact ⟨z - 17, by unfold Q_PAIR at hz; omega, by omega⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp checkCert2b_ok z hmem)

private theorem listGet_eq_getElem {α : Type} (d : α) (l : List α) (j : Nat) (hj : j < l.length) :
    listGet d l j = l[j]'hj := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih => cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)

theorem w1SameLit_eq : w1SameLit = buildW1Same sqLocLit := by
  have hlen : w1SameLit.length = Q_PAIR + 1 := rfl
  unfold buildW1Same
  apply List.ext_getElem
  · rw [hlen, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i ≤ Q_PAIR := by rw [hlen] at h1; omega
    rw [← listGet_eq_getElem [] w1SameLit i h1, w1SameLit_get_eq hi]; simp

end ShrincsGolfCandidate.M167_2832.PairDPTableCert2b
