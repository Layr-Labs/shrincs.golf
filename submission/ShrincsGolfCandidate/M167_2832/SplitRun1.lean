import ShrincsGolfCandidate.M167_2832.SplitRun0

/-! # Heavy-path split: kernel run for loads 11 to 13 (`SplitRun1.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk11 : Nat.ble (dpq K0L KML 11) 146285217510607 = true := by decide +kernel
theorem chk12 : Nat.ble (dpq K0L KML 12) 402144062854810 = true := by decide +kernel
theorem chk13 : Nat.ble (dpq K0L KML 13) 1045652579919696 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
