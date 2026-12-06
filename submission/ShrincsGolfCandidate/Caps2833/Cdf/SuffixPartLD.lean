import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartLA
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartLB
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartLC

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords false 11 576 128=true := by decide +kernel
theorem partL3 (i : Nat) (lo : 576 ≤ i) (hi : i<704) : packed false 11 i=rawWord false 11 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
theorem wordsL (i : Nat) (bound : i<704) : packed false 11 i=rawWord false 11 i := by
  by_cases cut0:i<192
  · exact partL0 i (by omega) cut0
  by_cases cut1:i<384
  · exact partL1 i (by omega) cut1
  by_cases cut2:i<576
  · exact partL2 i (by omega) cut2
  exact partL3 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
