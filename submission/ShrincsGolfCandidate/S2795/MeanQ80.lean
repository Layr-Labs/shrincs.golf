import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 80 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q80
meanLoad 80 532
theorem m : ckM 80 532 Gs = true ∧ ckM 80 532 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 532 160 80 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 80 532 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 80 532 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 80 532 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 80 532 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 80 532 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 80 532 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 80 532 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 80 532 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 80 532 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 80 532 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 80 532 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 80 532 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 80 532 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 80 532 Gs Rs (Sheet.at2 Sheet.Mf 0 0) (Sheet.at2 Sheet.Mf 1 0) (Sheet.at2 Sheet.Mf 2 0) = true := by decide +kernel
theorem ok : MeanLe 16 80 (Sheet.at2 Sheet.Mf 0 0 / 2 ^ 200) ∧ MeanLe 32 80 (Sheet.at2 Sheet.Mf 1 0 / 2 ^ 200) ∧ MeanLe 64 80 (Sheet.at2 Sheet.Mf 2 0 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q80
end ShrincsGolfCandidate.S2795.Mean
