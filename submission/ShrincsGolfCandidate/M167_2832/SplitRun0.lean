import ShrincsGolfCandidate.M167_2832.SplitTabM
import ShrincsGolfCandidate.M167_2832.SplitProg

/-! # Heavy-path split: kernel run for loads 1 to 10 (`SplitRun0.lean`)

One theorem per load: the kernel keeps every intermediate number until a theorem is done. -/

namespace ShrincsGolfCandidate.M167_2832.SplitRun

open SplitLocal (K0L KML)

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem chk1 : Nat.ble (dpq K0L KML 1) 1 = true := by decide +kernel
theorem chk2 : Nat.ble (dpq K0L KML 2) 60467271 = true := by decide +kernel
theorem chk3 : Nat.ble (dpq K0L KML 3) 978190836 = true := by decide +kernel
theorem chk4 : Nat.ble (dpq K0L KML 4) 8628985047 = true := by decide +kernel
theorem chk5 : Nat.ble (dpq K0L KML 5) 54777423953 = true := by decide +kernel
theorem chk6 : Nat.ble (dpq K0L KML 6) 279044854611 = true := by decide +kernel
theorem chk7 : Nat.ble (dpq K0L KML 7) 1208238199944 = true := by decide +kernel
theorem chk8 : Nat.ble (dpq K0L KML 8) 4606434436474 = true := by decide +kernel
theorem chk9 : Nat.ble (dpq K0L KML 9) 15835818907500 = true := by decide +kernel
theorem chk10 : Nat.ble (dpq K0L KML 10) 49933911965379 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.SplitRun
