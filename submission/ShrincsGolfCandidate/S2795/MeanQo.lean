import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 63 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q63
meanLoad 63 464
theorem m : ckM 63 464 Gs = true ∧ ckM 63 464 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 464 160 63 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 63 464 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 63 464 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 63 464 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 63 464 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 63 464 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 63 464 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 63 464 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 63 464 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 63 464 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 63 464 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 63 464 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 63 464 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 63 464 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 63 464 Gs Rs (Sheet.at2 Sheet.Mt 0 63) (Sheet.at2 Sheet.Mt 1 63) (Sheet.at2 Sheet.Mt 2 63) = true := by decide +kernel
theorem ok : MeanLe 16 63 (Sheet.at2 Sheet.Mt 0 63 / 2 ^ 200) ∧ MeanLe 32 63 (Sheet.at2 Sheet.Mt 1 63 / 2 ^ 200) ∧ MeanLe 64 63 (Sheet.at2 Sheet.Mt 2 63 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q63
end ShrincsGolfCandidate.S2795.Mean
