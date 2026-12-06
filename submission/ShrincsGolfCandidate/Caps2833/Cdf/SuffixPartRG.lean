import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRA
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRB
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRC
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRD
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRE
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRF

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords true 5 1152 101=true := by decide +kernel
theorem partR6 (i : Nat) (lo : 1152 ≤ i) (hi : i<1253) : packed true 5 i=rawWord true 5 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
theorem wordsR (i : Nat) (bound : i<1253) : packed true 5 i=rawWord true 5 i := by
  by_cases cut0:i<192
  · exact partR0 i (by omega) cut0
  by_cases cut1:i<384
  · exact partR1 i (by omega) cut1
  by_cases cut2:i<576
  · exact partR2 i (by omega) cut2
  by_cases cut3:i<768
  · exact partR3 i (by omega) cut3
  by_cases cut4:i<960
  · exact partR4 i (by omega) cut4
  by_cases cut5:i<1152
  · exact partR5 i (by omega) cut5
  exact partR6 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
