import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords false 5 768 192=true := by decide +kernel
theorem partF4 (i : Nat) (lo : 768 ≤ i) (hi : i<960) : packed false 5 i=rawWord false 5 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
