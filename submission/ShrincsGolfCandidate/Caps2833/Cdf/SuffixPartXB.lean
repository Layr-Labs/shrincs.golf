import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords true 11 192 192=true := by decide +kernel
theorem partX1 (i : Nat) (lo : 192 ≤ i) (hi : i<384) : packed true 11 i=rawWord true 11 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
