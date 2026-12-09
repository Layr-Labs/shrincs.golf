import ShrincsGolfCandidate.M167_2832.SplitRun5

/-! # Heavy-path split: kernel run for load 21 (`SplitRun6.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk21 : Nat.ble (dpq K0L KML 21) 568155527821031374 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
