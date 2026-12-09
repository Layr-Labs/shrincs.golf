import ShrincsGolfCandidate.M167_2832.SplitRun1

/-! # Heavy-path split: kernel run for loads 15 to 16 (`SplitRun2.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk15 : Nat.ble (dpq K0L KML 15) 6613015949652640 = true := by decide +kernel
theorem chk16 : Nat.ble (dpq K0L KML 16) 15033828410810448 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
