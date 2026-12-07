import ShrincsGolfCandidate.M167_2832.PairDPTableCert3

/-!
# PairDP Table Certificate 4 (`sqSM` for `z = 14..17` + `wVsDiffM`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert4

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableCert0
open ShrincsGolfCandidate.M167_2832.PairDPTableCert2
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildWVsDiffM (sqSM : List (List (List (List Nat)))) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    let sqSz := listGet [] sqSM z
    (List.range (min z MCAP + 1)).map fun m =>
      buildWVsDiffRow z (listGet [] sqSz m)

def checkCert4 : Bool :=
  ((List.range' 14 4).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z) &&
  (wVsDiffMLit == buildWVsDiffM sqSMLit)

theorem checkCert4_ok : checkCert4 = true := by decide +kernel

private theorem cert4_conj :
    ((List.range' 14 4).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z) = true ∧
    wVsDiffMLit = buildWVsDiffM sqSMLit := by
  have h := checkCert4_ok
  unfold checkCert4 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem wVsDiffMLit_eq : wVsDiffMLit = buildWVsDiffM sqSMLit := cert4_conj.2

theorem sqSMLit_get_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] sqSMLit z = buildSqSM_z k2MLit z := by
  by_cases h14 : z < 14
  · have h := List.all_eq_true.mp checkCert3_ok z (List.mem_range.mpr h14)
    exact beq_iff_eq.mp h
  · have hmem : z ∈ List.range' 14 4 := by
      rw [List.mem_range']; exact ⟨z - 14, by unfold Q_PAIR at hz; omega, by omega⟩
    have h := List.all_eq_true.mp cert4_conj.1 z hmem
    exact beq_iff_eq.mp h

theorem sqSMLit_eq : sqSMLit = buildSqSTbl (buildK2Tbl false) := by
  rw [← k2MLit_eq]
  have hlen : sqSMLit.length = Q_PAIR + 1 := rfl
  have hbuild : buildSqSTbl k2MLit = (List.range (Q_PAIR + 1)).map (buildSqSM_z k2MLit) := rfl
  rw [hbuild]
  apply List.ext_getElem
  · rw [hlen, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i ≤ Q_PAIR := by rw [hlen] at h1; omega
    have hget : ∀ (l : List (List (List (List Nat)))) (j : Nat) (hj : j < l.length),
        listGet [] l j = l[j]'hj := by
      intro l; induction l with
      | nil => intro j hj; simp at hj
      | cons a as ih =>
        intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
    rw [← hget sqSMLit i h1, sqSMLit_get_eq hi]
    simp

end ShrincsGolfCandidate.M167_2832.PairDPTableCert4
