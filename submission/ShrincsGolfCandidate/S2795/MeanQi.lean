import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 50, 51, 52 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q50
meanLoad 50 412
theorem m : ckM 50 412 Gs = true ∧ ckM 50 412 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 412 160 50 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 50 412 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 50 412 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 50 412 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 50 412 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 50 412 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 50 412 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 50 412 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 50 412 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 50 412 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 50 412 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 50 412 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 50 412 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 50 412 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 50 412 Gs Rs (Sheet.at2 Sheet.Mt 0 50) (Sheet.at2 Sheet.Mt 1 50) (Sheet.at2 Sheet.Mt 2 50) = true := by decide +kernel
theorem ok : MeanLe 16 50 (Sheet.at2 Sheet.Mt 0 50 / 2 ^ 200) ∧ MeanLe 32 50 (Sheet.at2 Sheet.Mt 1 50 / 2 ^ 200) ∧ MeanLe 64 50 (Sheet.at2 Sheet.Mt 2 50 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q50
namespace Q51
meanLoad 51 416
theorem m : ckM 51 416 Gs = true ∧ ckM 51 416 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 416 160 51 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 51 416 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 51 416 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 51 416 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 51 416 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 51 416 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 51 416 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 51 416 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 51 416 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 51 416 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 51 416 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 51 416 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 51 416 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 51 416 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 51 416 Gs Rs (Sheet.at2 Sheet.Mt 0 51) (Sheet.at2 Sheet.Mt 1 51) (Sheet.at2 Sheet.Mt 2 51) = true := by decide +kernel
theorem ok : MeanLe 16 51 (Sheet.at2 Sheet.Mt 0 51 / 2 ^ 200) ∧ MeanLe 32 51 (Sheet.at2 Sheet.Mt 1 51 / 2 ^ 200) ∧ MeanLe 64 51 (Sheet.at2 Sheet.Mt 2 51 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q51
namespace Q52
meanLoad 52 420
theorem m : ckM 52 420 Gs = true ∧ ckM 52 420 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 420 160 52 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 52 420 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 52 420 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 52 420 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 52 420 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 52 420 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 52 420 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 52 420 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 52 420 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 52 420 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 52 420 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 52 420 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 52 420 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 52 420 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 52 420 Gs Rs (Sheet.at2 Sheet.Mt 0 52) (Sheet.at2 Sheet.Mt 1 52) (Sheet.at2 Sheet.Mt 2 52) = true := by decide +kernel
theorem ok : MeanLe 16 52 (Sheet.at2 Sheet.Mt 0 52 / 2 ^ 200) ∧ MeanLe 32 52 (Sheet.at2 Sheet.Mt 1 52 / 2 ^ 200) ∧ MeanLe 64 52 (Sheet.at2 Sheet.Mt 2 52 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q52
end ShrincsGolfCandidate.S2795.Mean
