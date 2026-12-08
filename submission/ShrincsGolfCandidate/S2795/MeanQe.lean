import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 36, 37, 38, 39 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q36
meanLoad 36 356
theorem m : ckM 36 356 Gs = true ∧ ckM 36 356 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 356 160 36 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 36 356 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 36 356 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 36 356 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 36 356 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 36 356 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 36 356 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 36 356 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 36 356 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 36 356 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 36 356 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 36 356 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 36 356 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 36 356 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 36 356 Gs Rs (Sheet.at2 Sheet.Mt 0 36) (Sheet.at2 Sheet.Mt 1 36) (Sheet.at2 Sheet.Mt 2 36) = true := by decide +kernel
theorem ok : MeanLe 16 36 (Sheet.at2 Sheet.Mt 0 36 / 2 ^ 200) ∧ MeanLe 32 36 (Sheet.at2 Sheet.Mt 1 36 / 2 ^ 200) ∧ MeanLe 64 36 (Sheet.at2 Sheet.Mt 2 36 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q36
namespace Q37
meanLoad 37 360
theorem m : ckM 37 360 Gs = true ∧ ckM 37 360 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 360 160 37 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 37 360 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 37 360 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 37 360 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 37 360 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 37 360 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 37 360 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 37 360 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 37 360 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 37 360 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 37 360 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 37 360 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 37 360 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 37 360 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 37 360 Gs Rs (Sheet.at2 Sheet.Mt 0 37) (Sheet.at2 Sheet.Mt 1 37) (Sheet.at2 Sheet.Mt 2 37) = true := by decide +kernel
theorem ok : MeanLe 16 37 (Sheet.at2 Sheet.Mt 0 37 / 2 ^ 200) ∧ MeanLe 32 37 (Sheet.at2 Sheet.Mt 1 37 / 2 ^ 200) ∧ MeanLe 64 37 (Sheet.at2 Sheet.Mt 2 37 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q37
namespace Q38
meanLoad 38 364
theorem m : ckM 38 364 Gs = true ∧ ckM 38 364 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 364 160 38 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 38 364 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 38 364 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 38 364 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 38 364 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 38 364 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 38 364 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 38 364 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 38 364 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 38 364 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 38 364 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 38 364 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 38 364 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 38 364 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 38 364 Gs Rs (Sheet.at2 Sheet.Mt 0 38) (Sheet.at2 Sheet.Mt 1 38) (Sheet.at2 Sheet.Mt 2 38) = true := by decide +kernel
theorem ok : MeanLe 16 38 (Sheet.at2 Sheet.Mt 0 38 / 2 ^ 200) ∧ MeanLe 32 38 (Sheet.at2 Sheet.Mt 1 38 / 2 ^ 200) ∧ MeanLe 64 38 (Sheet.at2 Sheet.Mt 2 38 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q38
namespace Q39
meanLoad 39 368
theorem m : ckM 39 368 Gs = true ∧ ckM 39 368 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 368 160 39 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 39 368 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 39 368 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 39 368 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 39 368 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 39 368 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 39 368 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 39 368 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 39 368 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 39 368 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 39 368 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 39 368 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 39 368 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 39 368 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 39 368 Gs Rs (Sheet.at2 Sheet.Mt 0 39) (Sheet.at2 Sheet.Mt 1 39) (Sheet.at2 Sheet.Mt 2 39) = true := by decide +kernel
theorem ok : MeanLe 16 39 (Sheet.at2 Sheet.Mt 0 39 / 2 ^ 200) ∧ MeanLe 32 39 (Sheet.at2 Sheet.Mt 1 39 / 2 ^ 200) ∧ MeanLe 64 39 (Sheet.at2 Sheet.Mt 2 39 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q39
end ShrincsGolfCandidate.S2795.Mean
