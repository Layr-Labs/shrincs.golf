import ShrincsGolfCandidate.Match.CodeWMeanDef
/-! Weighted middle code: kernel checks of the law tables, part H. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

theorem kL : okL 160 wL l14 = true := by decide +kernel
theorem hhM : okH 3 8 255 wM (l3 hM) = true := by decide +kernel
theorem hh1 : okH 4 8 512 w1 (l3 h1) = true := by decide +kernel
theorem hh0 : okH 4 4 512 w0 (l3 h0) = true := by decide +kernel
end ShrincsGolfCandidate.CodeW.Mean
