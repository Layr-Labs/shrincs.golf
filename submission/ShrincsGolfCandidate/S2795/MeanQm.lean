import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 59, 60 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q59
meanLoad 59 448
theorem m : ckM 59 448 Gs = true ∧ ckM 59 448 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 448 160 59 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 59 448 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 59 448 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 59 448 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 59 448 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 59 448 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 59 448 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 59 448 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 59 448 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 59 448 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 59 448 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 59 448 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 59 448 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 59 448 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 59 448 Gs Rs (Sheet.at2 Sheet.Mt 0 59) (Sheet.at2 Sheet.Mt 1 59) (Sheet.at2 Sheet.Mt 2 59) = true := by decide +kernel
theorem ok : MeanLe 16 59 (Sheet.at2 Sheet.Mt 0 59 / 2 ^ 200) ∧ MeanLe 32 59 (Sheet.at2 Sheet.Mt 1 59 / 2 ^ 200) ∧ MeanLe 64 59 (Sheet.at2 Sheet.Mt 2 59 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q59
namespace Q60
meanLoad 60 452
theorem m : ckM 60 452 Gs = true ∧ ckM 60 452 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 452 160 60 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 60 452 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 60 452 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 60 452 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 60 452 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 60 452 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 60 452 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 60 452 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 60 452 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 60 452 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 60 452 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 60 452 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 60 452 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 60 452 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 60 452 Gs Rs (Sheet.at2 Sheet.Mt 0 60) (Sheet.at2 Sheet.Mt 1 60) (Sheet.at2 Sheet.Mt 2 60) = true := by decide +kernel
theorem ok : MeanLe 16 60 (Sheet.at2 Sheet.Mt 0 60 / 2 ^ 200) ∧ MeanLe 32 60 (Sheet.at2 Sheet.Mt 1 60 / 2 ^ 200) ∧ MeanLe 64 60 (Sheet.at2 Sheet.Mt 2 60 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q60
end ShrincsGolfCandidate.S2795.Mean
