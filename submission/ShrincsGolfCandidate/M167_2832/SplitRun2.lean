import ShrincsGolfCandidate.M167_2832.SplitRun1

/-! # Heavy-path split: kernel run for loads 14 to 16 (`SplitRun2.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk14 : Nat.ble (dpq K0L KML 14) 2588345996423212 = true := by decide +kernel
theorem chk15 : Nat.ble (dpq K0L KML 15) 6132049341879553 = true := by decide +kernel
theorem chk16 : Nat.ble (dpq K0L KML 16) 13966309802988233 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
