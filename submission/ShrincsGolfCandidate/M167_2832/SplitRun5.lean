import ShrincsGolfCandidate.M167_2832.SplitRun4

/-! # Heavy-path split: kernel run for load 20 (`SplitRun5.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk20 : Nat.ble (dpq K0L KML 20) 271396084377881906 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
