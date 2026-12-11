import ShrincsGolfCandidate.Match.CodeWMeanDef
/-! Weighted middle code: kernel checks of the law tables, part O. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace ShrincsGolfCandidate.CodeW.Mean

theorem k1 : all 20 (fun s => all (cond (Nat.ble 8 s) 8 (Nat.succ s)) fun a => okT 50 s (Nat.mul 167 (Nat.pow 2672 s)) (fa 4 8 167 (l3 h1) a) (lt t1 s a)) = true := by
  decide +kernel
theorem k0a : all 24 (fun s => okT 50 s (Nat.mul 173 (Nat.pow 2768 s)) (fa 4 4 173 (l3 h0) s) (lt t0 s 0)) = true := by decide +kernel
theorem k0b : all 24 (fun s => okT 50 s (Nat.mul 173 (Nat.pow 5536 s)) (fb 4 4 173 (l3 h0)) (lt t0 s 1)) = true := by decide +kernel

end ShrincsGolfCandidate.CodeW.Mean
