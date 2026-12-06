import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairGridV5
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load1
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load2
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load3
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load4
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load5
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load6
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load7
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load8
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load9
import ShrincsGolfCandidate.Fable.T1.PairCertV5.Load10
import ShrincsGolfCandidate.Fable.T1.PairCertV5.RowLoad11
import ShrincsGolfCandidate.Fable.T1.PairCertV5.RowLoad12
import ShrincsGolfCandidate.Fable.T1.PairCertV5.RowLoad13

/-! Pair recurrence certificates for the first thirteen loads. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.V5PairGrid

open ShrincsGolfCandidate.Fable.T1
open ShrincsGolfCandidate.Bgs4.Ext2899.D180 (SuffixMonotone)

theorem pairNum_le_numerator_of_le_twelve (q : ℕ) (hmin : 1 ≤ q) (hmax : q ≤ 12) :
    PairDP.V5.pairNum BgsRhoTables.v5LocalTables q ≤ numerator q := by
  interval_cases q
  · rw [PairCertV5.Load1.pairNum_eq]
    decide
  · rw [PairCertV5.Load2.pairNum_eq]
    decide
  · rw [PairCertV5.Load3.pairNum_eq]
    decide
  · rw [PairCertV5.Load4.pairNum_eq]
    decide
  · rw [PairCertV5.Load5.pairNum_eq]
    decide
  · rw [PairCertV5.Load6.pairNum_eq]
    decide
  · rw [PairCertV5.Load7.pairNum_eq]
    decide
  · rw [PairCertV5.Load8.pairNum_eq]
    decide
  · rw [PairCertV5.Load9.pairNum_eq]
    decide
  · rw [PairCertV5.Load10.pairNum_eq]
    decide
  · rw [ShrincsGolfCandidate.Bgs4.Ext2899.D180.pairNum_eq_suffix, PairCertV5.RowLoad11.suffix9]
    decide +kernel
  · rw [ShrincsGolfCandidate.Bgs4.Ext2899.D180.pairNum_eq_suffix, PairCertV5.RowLoad12.suffix9]
    decide +kernel

theorem pairNum_le_numerator_of_le_thirteen (q : ℕ) (hmin : 1 ≤ q) (hmax : q ≤ 13) :
    PairDP.V5.pairNum BgsRhoTables.v5LocalTables q ≤ numerator q := by
  by_cases h : q ≤ 12
  · exact pairNum_le_numerator_of_le_twelve q hmin h
  · obtain rfl : q = 13 := by omega
    rw [ShrincsGolfCandidate.Bgs4.Ext2899.D180.pairNum_eq_suffix, PairCertV5.RowLoad13.suffix9]
    decide +kernel

theorem suffixMonotone_of_le_ten (q : ℕ) (hmin : 2 ≤ q) (hmax : q ≤ 10) (r : ℕ) (hr : r ≤ 9) :
    SuffixMonotone q r := by
  interval_cases q
  · exact PairCertV5.Load2.suffixMonotone r hr
  · exact PairCertV5.Load3.suffixMonotone r hr
  · exact PairCertV5.Load4.suffixMonotone r hr
  · exact PairCertV5.Load5.suffixMonotone r hr
  · exact PairCertV5.Load6.suffixMonotone r hr
  · exact PairCertV5.Load7.suffixMonotone r hr
  · exact PairCertV5.Load8.suffixMonotone r hr
  · exact PairCertV5.Load9.suffixMonotone r hr
  · exact PairCertV5.Load10.suffixMonotone r hr

theorem suffixMonotone_of_le_thirteen (q : ℕ) (hmin : 2 ≤ q) (hmax : q ≤ 13) (r : ℕ) (hr : r ≤ 9) :
    SuffixMonotone q r := by
  by_cases h : q ≤ 10
  · exact suffixMonotone_of_le_ten q hmin h r hr
  · interval_cases q
    · exact PairCertV5.RowLoad11.suffixMonotone r hr
    · exact PairCertV5.RowLoad12.suffixMonotone r hr
    · exact PairCertV5.RowLoad13.suffixMonotone r hr

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.V5PairGrid
