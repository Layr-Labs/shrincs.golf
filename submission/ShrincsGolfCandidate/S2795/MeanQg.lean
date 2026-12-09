import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 44, 45, 46 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q44
meanLoad 44 388
theorem m : ckM 44 388 Gs = true ∧ ckM 44 388 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 388 160 44 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 44 388 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 44 388 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 44 388 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 44 388 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 44 388 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 44 388 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 44 388 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 44 388 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 44 388 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 44 388 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 44 388 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 44 388 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 44 388 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 44 388 Gs Rs (Sheet.at2 Sheet.Mt 0 44) (Sheet.at2 Sheet.Mt 1 44) (Sheet.at2 Sheet.Mt 2 44) = true := by decide +kernel
theorem ok : MeanLe 16 44 (Sheet.at2 Sheet.Mt 0 44 / 2 ^ 200) ∧ MeanLe 32 44 (Sheet.at2 Sheet.Mt 1 44 / 2 ^ 200) ∧ MeanLe 64 44 (Sheet.at2 Sheet.Mt 2 44 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q44
namespace Q45
meanLoad 45 392
theorem m : ckM 45 392 Gs = true ∧ ckM 45 392 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 392 160 45 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 45 392 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 45 392 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 45 392 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 45 392 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 45 392 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 45 392 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 45 392 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 45 392 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 45 392 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 45 392 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 45 392 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 45 392 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 45 392 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 45 392 Gs Rs (Sheet.at2 Sheet.Mt 0 45) (Sheet.at2 Sheet.Mt 1 45) (Sheet.at2 Sheet.Mt 2 45) = true := by decide +kernel
theorem ok : MeanLe 16 45 (Sheet.at2 Sheet.Mt 0 45 / 2 ^ 200) ∧ MeanLe 32 45 (Sheet.at2 Sheet.Mt 1 45 / 2 ^ 200) ∧ MeanLe 64 45 (Sheet.at2 Sheet.Mt 2 45 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q45
namespace Q46
meanLoad 46 396
theorem m : ckM 46 396 Gs = true ∧ ckM 46 396 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 396 160 46 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 46 396 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 46 396 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 46 396 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 46 396 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 46 396 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 46 396 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 46 396 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 46 396 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 46 396 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 46 396 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 46 396 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 46 396 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 46 396 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 46 396 Gs Rs (Sheet.at2 Sheet.Mt 0 46) (Sheet.at2 Sheet.Mt 1 46) (Sheet.at2 Sheet.Mt 2 46) = true := by decide +kernel
theorem ok : MeanLe 16 46 (Sheet.at2 Sheet.Mt 0 46 / 2 ^ 200) ∧ MeanLe 32 46 (Sheet.at2 Sheet.Mt 1 46 / 2 ^ 200) ∧ MeanLe 64 46 (Sheet.at2 Sheet.Mt 2 46 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q46
end ShrincsGolfCandidate.S2795.Mean
