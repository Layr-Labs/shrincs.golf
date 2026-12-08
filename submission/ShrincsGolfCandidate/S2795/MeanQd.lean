import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 31, 32, 33, 34, 35 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q31
meanLoad 31 336
theorem m : ckM 31 336 Gs = true ∧ ckM 31 336 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 336 160 31 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 31 336 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 31 336 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 31 336 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 31 336 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 31 336 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 31 336 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 31 336 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 31 336 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 31 336 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 31 336 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 31 336 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 31 336 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 31 336 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 31 336 Gs Rs (Sheet.at2 Sheet.Mt 0 31) (Sheet.at2 Sheet.Mt 1 31) (Sheet.at2 Sheet.Mt 2 31) = true := by decide +kernel
theorem ok : MeanLe 16 31 (Sheet.at2 Sheet.Mt 0 31 / 2 ^ 200) ∧ MeanLe 32 31 (Sheet.at2 Sheet.Mt 1 31 / 2 ^ 200) ∧ MeanLe 64 31 (Sheet.at2 Sheet.Mt 2 31 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q31
namespace Q32
meanLoad 32 340
theorem m : ckM 32 340 Gs = true ∧ ckM 32 340 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 340 160 32 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 32 340 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 32 340 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 32 340 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 32 340 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 32 340 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 32 340 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 32 340 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 32 340 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 32 340 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 32 340 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 32 340 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 32 340 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 32 340 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 32 340 Gs Rs (Sheet.at2 Sheet.Mt 0 32) (Sheet.at2 Sheet.Mt 1 32) (Sheet.at2 Sheet.Mt 2 32) = true := by decide +kernel
theorem ok : MeanLe 16 32 (Sheet.at2 Sheet.Mt 0 32 / 2 ^ 200) ∧ MeanLe 32 32 (Sheet.at2 Sheet.Mt 1 32 / 2 ^ 200) ∧ MeanLe 64 32 (Sheet.at2 Sheet.Mt 2 32 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q32
namespace Q33
meanLoad 33 344
theorem m : ckM 33 344 Gs = true ∧ ckM 33 344 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 344 160 33 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 33 344 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 33 344 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 33 344 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 33 344 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 33 344 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 33 344 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 33 344 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 33 344 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 33 344 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 33 344 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 33 344 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 33 344 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 33 344 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 33 344 Gs Rs (Sheet.at2 Sheet.Mt 0 33) (Sheet.at2 Sheet.Mt 1 33) (Sheet.at2 Sheet.Mt 2 33) = true := by decide +kernel
theorem ok : MeanLe 16 33 (Sheet.at2 Sheet.Mt 0 33 / 2 ^ 200) ∧ MeanLe 32 33 (Sheet.at2 Sheet.Mt 1 33 / 2 ^ 200) ∧ MeanLe 64 33 (Sheet.at2 Sheet.Mt 2 33 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q33
namespace Q34
meanLoad 34 348
theorem m : ckM 34 348 Gs = true ∧ ckM 34 348 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 348 160 34 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 34 348 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 34 348 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 34 348 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 34 348 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 34 348 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 34 348 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 34 348 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 34 348 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 34 348 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 34 348 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 34 348 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 34 348 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 34 348 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 34 348 Gs Rs (Sheet.at2 Sheet.Mt 0 34) (Sheet.at2 Sheet.Mt 1 34) (Sheet.at2 Sheet.Mt 2 34) = true := by decide +kernel
theorem ok : MeanLe 16 34 (Sheet.at2 Sheet.Mt 0 34 / 2 ^ 200) ∧ MeanLe 32 34 (Sheet.at2 Sheet.Mt 1 34 / 2 ^ 200) ∧ MeanLe 64 34 (Sheet.at2 Sheet.Mt 2 34 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q34
namespace Q35
meanLoad 35 352
theorem m : ckM 35 352 Gs = true ∧ ckM 35 352 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 352 160 35 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 35 352 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 35 352 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 35 352 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 35 352 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 35 352 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 35 352 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 35 352 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 35 352 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 35 352 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 35 352 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 35 352 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 35 352 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 35 352 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 35 352 Gs Rs (Sheet.at2 Sheet.Mt 0 35) (Sheet.at2 Sheet.Mt 1 35) (Sheet.at2 Sheet.Mt 2 35) = true := by decide +kernel
theorem ok : MeanLe 16 35 (Sheet.at2 Sheet.Mt 0 35 / 2 ^ 200) ∧ MeanLe 32 35 (Sheet.at2 Sheet.Mt 1 35 / 2 ^ 200) ∧ MeanLe 64 35 (Sheet.at2 Sheet.Mt 2 35 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q35
end ShrincsGolfCandidate.S2795.Mean
