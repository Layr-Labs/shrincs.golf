import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 47, 48, 49 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q47
meanLoad 47 400
theorem m : ckM 47 400 Gs = true ∧ ckM 47 400 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 400 160 47 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 47 400 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 47 400 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 47 400 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 47 400 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 47 400 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 47 400 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 47 400 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 47 400 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 47 400 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 47 400 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 47 400 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 47 400 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 47 400 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 47 400 Gs Rs (Sheet.at2 Sheet.Mt 0 47) (Sheet.at2 Sheet.Mt 1 47) (Sheet.at2 Sheet.Mt 2 47) = true := by decide +kernel
theorem ok : MeanLe 16 47 (Sheet.at2 Sheet.Mt 0 47 / 2 ^ 200) ∧ MeanLe 32 47 (Sheet.at2 Sheet.Mt 1 47 / 2 ^ 200) ∧ MeanLe 64 47 (Sheet.at2 Sheet.Mt 2 47 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q47
namespace Q48
meanLoad 48 404
theorem m : ckM 48 404 Gs = true ∧ ckM 48 404 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 404 160 48 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 48 404 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 48 404 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 48 404 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 48 404 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 48 404 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 48 404 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 48 404 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 48 404 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 48 404 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 48 404 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 48 404 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 48 404 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 48 404 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 48 404 Gs Rs (Sheet.at2 Sheet.Mt 0 48) (Sheet.at2 Sheet.Mt 1 48) (Sheet.at2 Sheet.Mt 2 48) = true := by decide +kernel
theorem ok : MeanLe 16 48 (Sheet.at2 Sheet.Mt 0 48 / 2 ^ 200) ∧ MeanLe 32 48 (Sheet.at2 Sheet.Mt 1 48 / 2 ^ 200) ∧ MeanLe 64 48 (Sheet.at2 Sheet.Mt 2 48 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q48
namespace Q49
meanLoad 49 408
theorem m : ckM 49 408 Gs = true ∧ ckM 49 408 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 408 160 49 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 49 408 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 49 408 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 49 408 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 49 408 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 49 408 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 49 408 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 49 408 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 49 408 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 49 408 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 49 408 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 49 408 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 49 408 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 49 408 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 49 408 Gs Rs (Sheet.at2 Sheet.Mt 0 49) (Sheet.at2 Sheet.Mt 1 49) (Sheet.at2 Sheet.Mt 2 49) = true := by decide +kernel
theorem ok : MeanLe 16 49 (Sheet.at2 Sheet.Mt 0 49 / 2 ^ 200) ∧ MeanLe 32 49 (Sheet.at2 Sheet.Mt 1 49 / 2 ^ 200) ∧ MeanLe 64 49 (Sheet.at2 Sheet.Mt 2 49 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q49
end ShrincsGolfCandidate.S2795.Mean
