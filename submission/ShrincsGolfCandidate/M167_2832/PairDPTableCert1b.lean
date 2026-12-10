import ShrincsGolfCandidate.M167_2832.PairDPTableCert1a

/-!
# PairDP Table Certificate 1b (`capK1M`/`minK1M`/`deltaCapK1M` `z = 17..22` + assembly)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert1b

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataC
open ShrincsGolfCandidate.M167_2832.PairDPTableCert1a

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert1b : Bool :=
  (List.range' 17 6).all checkCert1_z

theorem checkCert1b_ok : checkCert1b = true := by decide +kernel

private theorem cert1_z_all {z : Nat} (hz : z ≤ Q_PAIR) : checkCert1_z z = true := by
  by_cases h17 : z < 17
  · exact List.all_eq_true.mp cert1a_z_ok z (List.mem_range.mpr h17)
  · have hmem : z ∈ List.range' 17 6 := by
      rw [List.mem_range']; exact ⟨z - 17, by unfold Q_PAIR at hz; omega, by omega⟩
    exact List.all_eq_true.mp checkCert1b_ok z hmem

theorem capK1MLit_get_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] capK1MLit z = buildCapK1_z k1MLit z := by
  have h := cert1_z_all hz; unfold checkCert1_z at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.1

theorem minK1MLit_get_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] minK1MLit z = buildMinK1_z k1MLit z := by
  have h := cert1_z_all hz; unfold checkCert1_z at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.2

theorem deltaCapK1M_ok : checkDeltaCapK1M = true := by
  unfold checkDeltaCapK1M
  refine List.all_eq_true.mpr fun z hz => ?_
  have hz' : z ≤ Q_PAIR := Nat.lt_succ_iff.mp (List.mem_range.mp hz)
  have h := cert1_z_all hz'; unfold checkCert1_z at h; simp only [Bool.and_eq_true] at h
  exact h.2

private theorem listGet_eq_getElem {α : Type} (d : α) (l : List α) (j : Nat) (hj : j < l.length) :
    listGet d l j = l[j]'hj := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih => cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)

theorem capK1MLit_eq : capK1MLit = buildCapK1 k1MLit := by
  have hlen : capK1MLit.length = Q_PAIR + 1 := rfl
  unfold buildCapK1
  apply List.ext_getElem
  · rw [hlen, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i ≤ Q_PAIR := by rw [hlen] at h1; omega
    rw [← listGet_eq_getElem [] capK1MLit i h1, capK1MLit_get_eq hi]; simp

theorem minK1MLit_eq : minK1MLit = buildMinK1 k1MLit := by
  have hlen : minK1MLit.length = Q_PAIR + 1 := rfl
  unfold buildMinK1
  apply List.ext_getElem
  · rw [hlen, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i ≤ Q_PAIR := by rw [hlen] at h1; omega
    rw [← listGet_eq_getElem [] minK1MLit i h1, minK1MLit_get_eq hi]; simp

end ShrincsGolfCandidate.M167_2832.PairDPTableCert1b
