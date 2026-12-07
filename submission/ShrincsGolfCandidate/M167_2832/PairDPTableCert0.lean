import ShrincsGolfCandidate.M167_2832.PairDPTableDataB

/-!
# PairDP Table Certificate 0 (`k1M`, `k2M`, `k10Diag`, `k20Diag`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert0

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def diagOfK (tbl : List (List (List Nat))) : List (List Nat) :=
  (List.range (Q_PAIR + 1)).map fun z => listGet [] (listGet [] tbl z) (min z MCAP)

def checkCert0 : Bool :=
  (k1MLit == buildK1Tbl false) &&
  (k2MLit == buildK2Tbl false) &&
  (k10DiagLit == diagOfK (buildK1Tbl true)) &&
  (k20DiagLit == diagOfK (buildK2Tbl true))

theorem checkCert0_ok : checkCert0 = true := by decide +kernel

private theorem cert0_conj :
    k1MLit = buildK1Tbl false ∧
    k2MLit = buildK2Tbl false ∧
    k10DiagLit = diagOfK (buildK1Tbl true) ∧
    k20DiagLit = diagOfK (buildK2Tbl true) := by
  have h := checkCert0_ok
  unfold checkCert0 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem k1MLit_eq : k1MLit = buildK1Tbl false := cert0_conj.1
theorem k2MLit_eq : k2MLit = buildK2Tbl false := cert0_conj.2.1
theorem k10DiagLit_eq : k10DiagLit = diagOfK (buildK1Tbl true) := cert0_conj.2.2.1
theorem k20DiagLit_eq : k20DiagLit = diagOfK (buildK2Tbl true) := cert0_conj.2.2.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert0
