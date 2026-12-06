import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block0 : checkWords false 10 0 96=true := by decide +kernel
private theorem block1 : checkWords false 10 96 96=true := by decide +kernel
private theorem block2 : checkWords false 10 192 48=true := by decide +kernel

theorem wordsK (i : Nat) (bound : i<240) : packed false 10 i=rawWord false 10 i := by
  by_cases cut0:i<96
  · exact word_checked block0 i (by omega) cut0
  by_cases cut1:i<192
  · exact word_checked block1 i (by omega) cut1
  exact word_checked block2 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
