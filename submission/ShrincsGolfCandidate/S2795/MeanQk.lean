import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 55, 56 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q55
meanLoad 55 432
theorem m : ckM 55 432 Gs = true ∧ ckM 55 432 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 432 160 55 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 55 432 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 55 432 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 55 432 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 55 432 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 55 432 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 55 432 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 55 432 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 55 432 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 55 432 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 55 432 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 55 432 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 55 432 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 55 432 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 55 432 Gs Rs (Sheet.at2 Sheet.Mt 0 55) (Sheet.at2 Sheet.Mt 1 55) (Sheet.at2 Sheet.Mt 2 55) = true := by decide +kernel
theorem ok : MeanLe 16 55 (Sheet.at2 Sheet.Mt 0 55 / 2 ^ 200) ∧ MeanLe 32 55 (Sheet.at2 Sheet.Mt 1 55 / 2 ^ 200) ∧ MeanLe 64 55 (Sheet.at2 Sheet.Mt 2 55 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q55
namespace Q56
meanLoad 56 436
theorem m : ckM 56 436 Gs = true ∧ ckM 56 436 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 436 160 56 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 56 436 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 56 436 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 56 436 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 56 436 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 56 436 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 56 436 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 56 436 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 56 436 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 56 436 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 56 436 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 56 436 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 56 436 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 56 436 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 56 436 Gs Rs (Sheet.at2 Sheet.Mt 0 56) (Sheet.at2 Sheet.Mt 1 56) (Sheet.at2 Sheet.Mt 2 56) = true := by decide +kernel
theorem ok : MeanLe 16 56 (Sheet.at2 Sheet.Mt 0 56 / 2 ^ 200) ∧ MeanLe 32 56 (Sheet.at2 Sheet.Mt 1 56 / 2 ^ 200) ∧ MeanLe 64 56 (Sheet.at2 Sheet.Mt 2 56 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q56
end ShrincsGolfCandidate.S2795.Mean
