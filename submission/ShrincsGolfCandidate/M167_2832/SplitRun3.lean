import ShrincsGolfCandidate.M167_2832.SplitRun2

/-! # Heavy-path split: kernel run for loads 17 to 18 (`SplitRun3.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk17 : Nat.ble (dpq K0L KML 17) 30697249389508850 = true := by decide +kernel
theorem chk18 : Nat.ble (dpq K0L KML 18) 65323826314869298 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
