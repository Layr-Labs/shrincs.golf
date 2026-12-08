-- optimize-pairdp: v1
import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
import ShrincsGolfCandidate.M167_2832.PairDPFastV2Tables

/-!
# Kernel Certificates for `PairDPFastV2Tables` (`PairDPFastV2Cert.lean`)

Verifies all precomputed literal tables in `PairDPFastV2Tables.lean` ONCE via
`decide +kernel` against `PairDPKernel` / `PairDPTableDataA` / `PairDPTableDataB`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPFastV2Cert

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableDataC
open ShrincsGolfCandidate.M167_2832.PairDPFastV2Tables

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildWV1Diff_z (z : Nat) : List (List (List (List Nat))) :=
  let sqSz := listGet [] sqSMLit z
  (List.range (min z MCAP + 1)).map fun m1 =>
    let sq1 := listGet [] sqSz m1
    (List.range (min z MCAP + 1 - m1)).map fun dm =>
      let m2 := m1 + dm
      if m1 + m2 ≤ z then
        let sq2 := listGet [] sqSz m2
        (List.range (z + 1)).map fun a =>
          let sq1a := listGet [] sq1 a
          (List.range (z - a + 1)).map fun b =>
            pRnd1 (listGetN sq1a b * listGetN (listGet [] sq2 b) a)
      else []

def decodeGaps (nextIdx : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (dk, v) :: rest =>
    let k := nextIdx + dk
    (k, v) :: decodeGaps (k + 1) rest

def buildCapIFlat_z (z : Nat) : List (List (Nat × Nat)) :=
  let capz := listGet [] capK1MLit z
  (List.range (min z MCAP + 1)).map fun m =>
    let capm := listGet [] capz m
    (List.range (z + 1)).filterMap fun j =>
      let v := listGetN (listGet [] capm j) 0
      if v = 0 then none else some (j, v)

def buildDelCapDecoded_z (z : Nat) : List (List (Nat × List (Nat × Nat))) :=
  let capz := listGet [] capK1MLit z
  let delz := listGet [] deltaCapK1MLit z
  (List.range (min z MCAP + 1)).map fun m =>
    if m = 0 then
      let cap0 := listGet [] capz 0
      (List.range (z + 1)).filterMap fun j =>
        let row := listGet [] cap0 j
        let sp := (List.range' 1 (z - j)).filterMap fun k1 =>
          let v := listGetN row k1
          if v = 0 then none else some (k1, v)
        if sp.isEmpty then none else some (j, sp)
    else
      let delm := listGet [] delz m
      (List.range (z + 1)).filterMap fun j =>
        match listGet [] delm j with
        | [] => none
        | sp => some (j, sp)

def checkM16AndSparse : Bool :=
  (m16ExactLit == m16ExactTbl) &&
  (b16ExactLit == b16ExactTbl) &&
  (pow16Lit == pow16Tbl) &&
  (pUnitLit == PUNIT) &&
  (pUnitM1Lit + 1 == PUNIT) &&
  (pUnit16Lit == 16 * PUNIT) &&
  (pUnit16M1Lit + 1 == 16 * PUNIT) &&
  ((List.range (Q_PAIR + 1)).all fun z =>
    listGet [] capIFlatLit z == buildCapIFlat_z z) &&
  ((List.range (Q_PAIR + 1)).all fun z =>
    let rows := listGet [] delCapGapLit z
    (rows.map fun ml => ml.map fun (j, sp) => (j, decodeGaps 1 sp)) == buildDelCapDecoded_z z) &&
  ((List.range zZeroLimit).all fun z =>
    (listGet [] (listGet [] k1MLit z) 0).all (· == 0) &&
    (listGet [] (listGet [] capK1MLit z) 0).all (fun r => r.all (· == 0)) &&
    (listGet [] (listGet [] minK1MLit z) 0).all (fun r => r.all (· == 0)))

theorem checkM16AndSparse_ok : checkM16AndSparse = true := by decide +kernel

def checkWV1_lo : Bool :=
  (List.range (min 16 (Q_PAIR + 1))).all fun z => listGet [] wV1DiffMLit z == buildWV1Diff_z z

def checkWV1_hi : Bool :=
  (List.range' 16 (Q_PAIR + 1 - 16)).all fun z => listGet [] wV1DiffMLit z == buildWV1Diff_z z

theorem checkWV1_lo_ok : checkWV1_lo = true := by decide +kernel
theorem checkWV1_hi_ok : checkWV1_hi = true := by decide +kernel

def checkK1MLen : Bool :=
  ((List.range (Q_PAIR + 1)).all fun z =>
    (List.range (min z MCAP + 1)).all fun m =>
      (listGet [] (listGet [] k1MLit z) m).length == z + 1) &&
  ((List.range (Q_PAIR + 1)).all fun z =>
    (List.range (z + 1)).all fun j =>
      (listGet [] (listGet [] (listGet [] capK1MLit z) 0) j).length == z - j + 1)

theorem checkK1MLen_ok : checkK1MLen = true := by decide +kernel

private theorem sparse_conj :
    m16ExactLit = m16ExactTbl ∧
    b16ExactLit = b16ExactTbl ∧
    pow16Lit = pow16Tbl ∧
    pUnitLit = PUNIT ∧
    pUnitM1Lit + 1 = PUNIT ∧
    pUnit16Lit = 16 * PUNIT ∧
    pUnit16M1Lit + 1 = 16 * PUNIT ∧
    ((List.range (Q_PAIR + 1)).all fun z => listGet [] capIFlatLit z == buildCapIFlat_z z) = true ∧
    ((List.range (Q_PAIR + 1)).all fun z =>
      (listGet [] delCapGapLit z).map (fun ml => ml.map fun (j, sp) => (j, decodeGaps 1 sp)) ==
      buildDelCapDecoded_z z) = true ∧
    ((List.range zZeroLimit).all fun z =>
      (listGet [] (listGet [] k1MLit z) 0).all (· == 0) &&
      (listGet [] (listGet [] capK1MLit z) 0).all (fun r => r.all (· == 0)) &&
      (listGet [] (listGet [] minK1MLit z) 0).all (fun r => r.all (· == 0))) = true := by
  have h := checkM16AndSparse_ok
  unfold checkM16AndSparse at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem m16ExactLit_eq : m16ExactLit = m16ExactTbl := sparse_conj.1
theorem b16ExactLit_eq : b16ExactLit = b16ExactTbl := sparse_conj.2.1
theorem pow16Lit_eq : pow16Lit = pow16Tbl := sparse_conj.2.2.1
theorem pUnitLit_eq : pUnitLit = PUNIT := sparse_conj.2.2.2.1
theorem pUnitM1Lit_eq : pUnitM1Lit + 1 = PUNIT := sparse_conj.2.2.2.2.1
theorem pUnit16Lit_eq : pUnit16Lit = 16 * PUNIT := sparse_conj.2.2.2.2.2.1
theorem pUnit16M1Lit_eq : pUnit16M1Lit + 1 = 16 * PUNIT := sparse_conj.2.2.2.2.2.2.1

theorem capIFlatLit_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] capIFlatLit z = buildCapIFlat_z z := by
  have h := List.all_eq_true.mp sparse_conj.2.2.2.2.2.2.2.1 z (List.mem_range.mpr (Nat.lt_succ_of_le hz))
  exact beq_iff_eq.mp h

theorem delCapGapLit_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    (listGet [] delCapGapLit z).map (fun ml => ml.map fun (j, sp) => (j, decodeGaps 1 sp)) =
      buildDelCapDecoded_z z := by
  have h := List.all_eq_true.mp sparse_conj.2.2.2.2.2.2.2.2.1 z (List.mem_range.mpr (Nat.lt_succ_of_le hz))
  exact beq_iff_eq.mp h

theorem zZeroLimit_k1_zero {z : Nat} (hz : z < zZeroLimit) :
    (listGet [] (listGet [] k1MLit z) 0).all (· == 0) = true := by
  have h := List.all_eq_true.mp sparse_conj.2.2.2.2.2.2.2.2.2 z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true] at h; exact h.1.1

theorem zZeroLimit_cap_zero {z : Nat} (hz : z < zZeroLimit) :
    (listGet [] (listGet [] capK1MLit z) 0).all (fun r => r.all (· == 0)) = true := by
  have h := List.all_eq_true.mp sparse_conj.2.2.2.2.2.2.2.2.2 z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true] at h; exact h.1.2

theorem zZeroLimit_min_zero {z : Nat} (hz : z < zZeroLimit) :
    (listGet [] (listGet [] minK1MLit z) 0).all (fun r => r.all (· == 0)) = true := by
  have h := List.all_eq_true.mp sparse_conj.2.2.2.2.2.2.2.2.2 z (List.mem_range.mpr hz)
  simp only [Bool.and_eq_true] at h; exact h.2

theorem wV1DiffMLit_eq {z : Nat} (hz : z ≤ Q_PAIR) :
    listGet [] wV1DiffMLit z = buildWV1Diff_z z := by
  by_cases h16 : z < 16
  · have hmem : z ∈ List.range (min 16 (Q_PAIR + 1)) := by
      rw [List.mem_range]; omega
    exact beq_iff_eq.mp (List.all_eq_true.mp checkWV1_lo_ok z hmem)
  · have hmem : z ∈ List.range' 16 (Q_PAIR + 1 - 16) := by
      rw [List.mem_range']; exact ⟨z - 16, by omega, by omega⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp checkWV1_hi_ok z hmem)

theorem k1MLit_len {z m : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) :
    (listGet [] (listGet [] k1MLit z) m).length = z + 1 := by
  have h0 := (Bool.and_eq_true _ _).mp checkK1MLen_ok
  have h1 := List.all_eq_true.mp h0.1 z (List.mem_range.mpr (Nat.lt_succ_of_le hz))
  have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
  exact beq_iff_eq.mp h2

theorem capK1MLit_m0_len {z j : Nat} (hz : z ≤ Q_PAIR) (hj : j ≤ z) :
    (listGet [] (listGet [] (listGet [] capK1MLit z) 0) j).length = z - j + 1 := by
  have h0 := (Bool.and_eq_true _ _).mp checkK1MLen_ok
  have h1 := List.all_eq_true.mp h0.2 z (List.mem_range.mpr (Nat.lt_succ_of_le hz))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact beq_iff_eq.mp h2

end ShrincsGolfCandidate.M167_2832.PairDPFastV2Cert
