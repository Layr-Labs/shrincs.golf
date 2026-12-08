import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 53, 54 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q53
meanLoad 53 424
theorem m : ckM 53 424 Gs = true ∧ ckM 53 424 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 424 160 53 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 53 424 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 53 424 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 53 424 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 53 424 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 53 424 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 53 424 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 53 424 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 53 424 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 53 424 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 53 424 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 53 424 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 53 424 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 53 424 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 53 424 Gs Rs (Sheet.at2 Sheet.Mt 0 53) (Sheet.at2 Sheet.Mt 1 53) (Sheet.at2 Sheet.Mt 2 53) = true := by decide +kernel
theorem ok : MeanLe 16 53 (Sheet.at2 Sheet.Mt 0 53 / 2 ^ 200) ∧ MeanLe 32 53 (Sheet.at2 Sheet.Mt 1 53 / 2 ^ 200) ∧ MeanLe 64 53 (Sheet.at2 Sheet.Mt 2 53 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q53
namespace Q54
meanLoad 54 428
theorem m : ckM 54 428 Gs = true ∧ ckM 54 428 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 428 160 54 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 54 428 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 54 428 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 54 428 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 54 428 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 54 428 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 54 428 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 54 428 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 54 428 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 54 428 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 54 428 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 54 428 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 54 428 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 54 428 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 54 428 Gs Rs (Sheet.at2 Sheet.Mt 0 54) (Sheet.at2 Sheet.Mt 1 54) (Sheet.at2 Sheet.Mt 2 54) = true := by decide +kernel
theorem ok : MeanLe 16 54 (Sheet.at2 Sheet.Mt 0 54 / 2 ^ 200) ∧ MeanLe 32 54 (Sheet.at2 Sheet.Mt 1 54 / 2 ^ 200) ∧ MeanLe 64 54 (Sheet.at2 Sheet.Mt 2 54 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q54
end ShrincsGolfCandidate.S2795.Mean
