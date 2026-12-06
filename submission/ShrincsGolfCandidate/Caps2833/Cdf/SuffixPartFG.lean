import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsW
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartFB
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartFC
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartFD
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartFE
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartFF

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords false 5 1152 45=true := by decide +kernel
theorem partF6 (i : Nat) (lo : 1152 ≤ i) (hi : i<1197) : packed false 5 i=rawWord false 5 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
theorem wordsF (i : Nat) (bound : i<1197) : packed false 5 i=rawWord false 5 i := by
  by_cases cut0:i<192
  · exact partF0 i (by omega) cut0
  by_cases cut1:i<384
  · exact partF1 i (by omega) cut1
  by_cases cut2:i<576
  · exact partF2 i (by omega) cut2
  by_cases cut3:i<768
  · exact partF3 i (by omega) cut3
  by_cases cut4:i<960
  · exact partF4 i (by omega) cut4
  by_cases cut5:i<1152
  · exact partF5 i (by omega) cut5
  exact partF6 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
