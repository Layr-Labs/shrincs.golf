import ShrincsGolfCandidate.Match.CodeWMeanDef
/-! Weighted middle code: kernel checks of the law tables, part M. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

theorem kM : all 16 (fun s => all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => okT 50 s (Nat.mul 255 (Nat.pow 2040 s)) (fa 3 8 255 (l3 hM) a) (lt tM s a)) = true := by
  decide +kernel
end ShrincsGolfCandidate.CodeW.Mean
