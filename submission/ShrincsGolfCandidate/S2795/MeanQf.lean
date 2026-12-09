import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 40, 41, 42, 43 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q40
meanLoad 40 372
theorem m : ckM 40 372 Gs = true ∧ ckM 40 372 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 372 160 40 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 40 372 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 40 372 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 40 372 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 40 372 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 40 372 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 40 372 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 40 372 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 40 372 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 40 372 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 40 372 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 40 372 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 40 372 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 40 372 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 40 372 Gs Rs (Sheet.at2 Sheet.Mt 0 40) (Sheet.at2 Sheet.Mt 1 40) (Sheet.at2 Sheet.Mt 2 40) = true := by decide +kernel
theorem ok : MeanLe 16 40 (Sheet.at2 Sheet.Mt 0 40 / 2 ^ 200) ∧ MeanLe 32 40 (Sheet.at2 Sheet.Mt 1 40 / 2 ^ 200) ∧ MeanLe 64 40 (Sheet.at2 Sheet.Mt 2 40 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q40
namespace Q41
meanLoad 41 376
theorem m : ckM 41 376 Gs = true ∧ ckM 41 376 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 376 160 41 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 41 376 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 41 376 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 41 376 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 41 376 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 41 376 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 41 376 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 41 376 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 41 376 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 41 376 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 41 376 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 41 376 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 41 376 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 41 376 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 41 376 Gs Rs (Sheet.at2 Sheet.Mt 0 41) (Sheet.at2 Sheet.Mt 1 41) (Sheet.at2 Sheet.Mt 2 41) = true := by decide +kernel
theorem ok : MeanLe 16 41 (Sheet.at2 Sheet.Mt 0 41 / 2 ^ 200) ∧ MeanLe 32 41 (Sheet.at2 Sheet.Mt 1 41 / 2 ^ 200) ∧ MeanLe 64 41 (Sheet.at2 Sheet.Mt 2 41 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q41
namespace Q42
meanLoad 42 380
theorem m : ckM 42 380 Gs = true ∧ ckM 42 380 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 380 160 42 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 42 380 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 42 380 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 42 380 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 42 380 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 42 380 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 42 380 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 42 380 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 42 380 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 42 380 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 42 380 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 42 380 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 42 380 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 42 380 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 42 380 Gs Rs (Sheet.at2 Sheet.Mt 0 42) (Sheet.at2 Sheet.Mt 1 42) (Sheet.at2 Sheet.Mt 2 42) = true := by decide +kernel
theorem ok : MeanLe 16 42 (Sheet.at2 Sheet.Mt 0 42 / 2 ^ 200) ∧ MeanLe 32 42 (Sheet.at2 Sheet.Mt 1 42 / 2 ^ 200) ∧ MeanLe 64 42 (Sheet.at2 Sheet.Mt 2 42 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q42
namespace Q43
meanLoad 43 384
theorem m : ckM 43 384 Gs = true ∧ ckM 43 384 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 384 160 43 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 43 384 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 43 384 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 43 384 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 43 384 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 43 384 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 43 384 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 43 384 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 43 384 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 43 384 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 43 384 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 43 384 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 43 384 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 43 384 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 43 384 Gs Rs (Sheet.at2 Sheet.Mt 0 43) (Sheet.at2 Sheet.Mt 1 43) (Sheet.at2 Sheet.Mt 2 43) = true := by decide +kernel
theorem ok : MeanLe 16 43 (Sheet.at2 Sheet.Mt 0 43 / 2 ^ 200) ∧ MeanLe 32 43 (Sheet.at2 Sheet.Mt 1 43 / 2 ^ 200) ∧ MeanLe 64 43 (Sheet.at2 Sheet.Mt 2 43 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q43
end ShrincsGolfCandidate.S2795.Mean
