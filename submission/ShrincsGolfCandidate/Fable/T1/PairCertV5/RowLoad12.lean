import ShrincsGolfCandidate.Fable.T1.PairCertV5.RowLoad12.Step9

/-! Feasible-count checks for all suffixes at load 12. -/

namespace ShrincsGolfCandidate.Fable.T1.PairCertV5.RowLoad12

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 (SuffixMonotone pairSuffix_mono_zero)

theorem suffixMonotone (r : ℕ) (hr : r ≤ 9) : SuffixMonotone 12 r := by
  interval_cases r
  · exact pairSuffix_mono_zero 12
  · exact monotone1
  · exact monotone2
  · exact monotone3
  · exact monotone4
  · exact monotone5
  · exact monotone6
  · exact monotone7
  · exact monotone8
  · exact monotone9

end ShrincsGolfCandidate.Fable.T1.PairCertV5.RowLoad12
