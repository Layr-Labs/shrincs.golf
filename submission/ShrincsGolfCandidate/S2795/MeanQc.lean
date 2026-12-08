import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 25, 26, 27, 28, 29, 30 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q25
meanLoad 25 312
theorem m : ckM 25 312 Gs = true ∧ ckM 25 312 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 312 160 25 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 25 312 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 25 312 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 25 312 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 25 312 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 25 312 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 25 312 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 25 312 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 25 312 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 25 312 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 25 312 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 25 312 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 25 312 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 25 312 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 25 312 Gs Rs (Sheet.at2 Sheet.Mt 0 25) (Sheet.at2 Sheet.Mt 1 25) (Sheet.at2 Sheet.Mt 2 25) = true := by decide +kernel
theorem ok : MeanLe 16 25 (Sheet.at2 Sheet.Mt 0 25 / 2 ^ 200) ∧ MeanLe 32 25 (Sheet.at2 Sheet.Mt 1 25 / 2 ^ 200) ∧ MeanLe 64 25 (Sheet.at2 Sheet.Mt 2 25 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q25
namespace Q26
meanLoad 26 316
theorem m : ckM 26 316 Gs = true ∧ ckM 26 316 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 316 160 26 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 26 316 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 26 316 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 26 316 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 26 316 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 26 316 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 26 316 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 26 316 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 26 316 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 26 316 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 26 316 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 26 316 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 26 316 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 26 316 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 26 316 Gs Rs (Sheet.at2 Sheet.Mt 0 26) (Sheet.at2 Sheet.Mt 1 26) (Sheet.at2 Sheet.Mt 2 26) = true := by decide +kernel
theorem ok : MeanLe 16 26 (Sheet.at2 Sheet.Mt 0 26 / 2 ^ 200) ∧ MeanLe 32 26 (Sheet.at2 Sheet.Mt 1 26 / 2 ^ 200) ∧ MeanLe 64 26 (Sheet.at2 Sheet.Mt 2 26 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q26
namespace Q27
meanLoad 27 320
theorem m : ckM 27 320 Gs = true ∧ ckM 27 320 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 320 160 27 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 27 320 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 27 320 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 27 320 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 27 320 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 27 320 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 27 320 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 27 320 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 27 320 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 27 320 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 27 320 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 27 320 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 27 320 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 27 320 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 27 320 Gs Rs (Sheet.at2 Sheet.Mt 0 27) (Sheet.at2 Sheet.Mt 1 27) (Sheet.at2 Sheet.Mt 2 27) = true := by decide +kernel
theorem ok : MeanLe 16 27 (Sheet.at2 Sheet.Mt 0 27 / 2 ^ 200) ∧ MeanLe 32 27 (Sheet.at2 Sheet.Mt 1 27 / 2 ^ 200) ∧ MeanLe 64 27 (Sheet.at2 Sheet.Mt 2 27 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q27
namespace Q28
meanLoad 28 324
theorem m : ckM 28 324 Gs = true ∧ ckM 28 324 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 324 160 28 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 28 324 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 28 324 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 28 324 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 28 324 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 28 324 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 28 324 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 28 324 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 28 324 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 28 324 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 28 324 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 28 324 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 28 324 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 28 324 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 28 324 Gs Rs (Sheet.at2 Sheet.Mt 0 28) (Sheet.at2 Sheet.Mt 1 28) (Sheet.at2 Sheet.Mt 2 28) = true := by decide +kernel
theorem ok : MeanLe 16 28 (Sheet.at2 Sheet.Mt 0 28 / 2 ^ 200) ∧ MeanLe 32 28 (Sheet.at2 Sheet.Mt 1 28 / 2 ^ 200) ∧ MeanLe 64 28 (Sheet.at2 Sheet.Mt 2 28 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q28
namespace Q29
meanLoad 29 328
theorem m : ckM 29 328 Gs = true ∧ ckM 29 328 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 328 160 29 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 29 328 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 29 328 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 29 328 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 29 328 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 29 328 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 29 328 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 29 328 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 29 328 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 29 328 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 29 328 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 29 328 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 29 328 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 29 328 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 29 328 Gs Rs (Sheet.at2 Sheet.Mt 0 29) (Sheet.at2 Sheet.Mt 1 29) (Sheet.at2 Sheet.Mt 2 29) = true := by decide +kernel
theorem ok : MeanLe 16 29 (Sheet.at2 Sheet.Mt 0 29 / 2 ^ 200) ∧ MeanLe 32 29 (Sheet.at2 Sheet.Mt 1 29 / 2 ^ 200) ∧ MeanLe 64 29 (Sheet.at2 Sheet.Mt 2 29 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q29
namespace Q30
meanLoad 30 332
theorem m : ckM 30 332 Gs = true ∧ ckM 30 332 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 332 160 30 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 30 332 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 30 332 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 30 332 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 30 332 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 30 332 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 30 332 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 30 332 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 30 332 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 30 332 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 30 332 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 30 332 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 30 332 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 30 332 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 30 332 Gs Rs (Sheet.at2 Sheet.Mt 0 30) (Sheet.at2 Sheet.Mt 1 30) (Sheet.at2 Sheet.Mt 2 30) = true := by decide +kernel
theorem ok : MeanLe 16 30 (Sheet.at2 Sheet.Mt 0 30 / 2 ^ 200) ∧ MeanLe 32 30 (Sheet.at2 Sheet.Mt 1 30 / 2 ^ 200) ∧ MeanLe 64 30 (Sheet.at2 Sheet.Mt 2 30 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q30
end ShrincsGolfCandidate.S2795.Mean
