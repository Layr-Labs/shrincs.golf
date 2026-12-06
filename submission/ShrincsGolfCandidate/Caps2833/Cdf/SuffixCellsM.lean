import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block0 : checkWords true 0 0 96=true := by decide +kernel
private theorem block1 : checkWords true 0 96 96=true := by decide +kernel
private theorem block2 : checkWords true 0 192 54=true := by decide +kernel

theorem wordsM (i : Nat) (bound : i<246) : packed true 0 i=rawWord true 0 i := by
  by_cases cut0:i<96
  · exact word_checked block0 i (by omega) cut0
  by_cases cut1:i<192
  · exact word_checked block1 i (by omega) cut1
  exact word_checked block2 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
