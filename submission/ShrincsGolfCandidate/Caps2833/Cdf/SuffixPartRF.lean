import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords true 5 960 192=true := by decide +kernel
theorem partR5 (i : Nat) (lo : 960 ≤ i) (hi : i<1152) : packed true 5 i=rawWord true 5 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
