import ShrincsGolfCandidate.S2795.MeanSplit
/-! Mean direct coverage after 59 to 64 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q59
meanLoad 59 448
theorem m : ckM 59 448 Gs = true ∧ ckM 59 448 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 448 160 59 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 59 448 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 59 448 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 59 448 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 59 448 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 59 448 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 59 448 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 59 448 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 59 448 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 59 448 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 59 448 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 59 448 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 59 448 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 59 448 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 59 448 Gs Rs (Sheet.at2 Sheet.Mt 0 59) (Sheet.at2 Sheet.Mt 1 59) (Sheet.at2 Sheet.Mt 2 59) = true := by decide +kernel
theorem ok : MeanLe 16 59 (Sheet.at2 Sheet.Mt 0 59 / 2 ^ 200) ∧ MeanLe 32 59 (Sheet.at2 Sheet.Mt 1 59 / 2 ^ 200) ∧ MeanLe 64 59 (Sheet.at2 Sheet.Mt 2 59 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q59
namespace Q60
meanLoad 60 452
theorem m : ckM 60 452 Gs = true ∧ ckM 60 452 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 452 160 60 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 60 452 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 60 452 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 60 452 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 60 452 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 60 452 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 60 452 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 60 452 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 60 452 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 60 452 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 60 452 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 60 452 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 60 452 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 60 452 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 60 452 Gs Rs (Sheet.at2 Sheet.Mt 0 60) (Sheet.at2 Sheet.Mt 1 60) (Sheet.at2 Sheet.Mt 2 60) = true := by decide +kernel
theorem ok : MeanLe 16 60 (Sheet.at2 Sheet.Mt 0 60 / 2 ^ 200) ∧ MeanLe 32 60 (Sheet.at2 Sheet.Mt 1 60 / 2 ^ 200) ∧ MeanLe 64 60 (Sheet.at2 Sheet.Mt 2 60 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q60
namespace Q61
meanLoad 61 456
theorem m : ckM 61 456 Gs = true ∧ ckM 61 456 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 456 160 61 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 61 456 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 61 456 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 61 456 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 61 456 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 61 456 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 61 456 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 61 456 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 61 456 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 61 456 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 61 456 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 61 456 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 61 456 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 61 456 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 61 456 Gs Rs (Sheet.at2 Sheet.Mt 0 61) (Sheet.at2 Sheet.Mt 1 61) (Sheet.at2 Sheet.Mt 2 61) = true := by decide +kernel
theorem ok : MeanLe 16 61 (Sheet.at2 Sheet.Mt 0 61 / 2 ^ 200) ∧ MeanLe 32 61 (Sheet.at2 Sheet.Mt 1 61 / 2 ^ 200) ∧ MeanLe 64 61 (Sheet.at2 Sheet.Mt 2 61 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q61
namespace Q62
meanLoad 62 460
theorem m : ckM 62 460 Gs = true ∧ ckM 62 460 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 460 160 62 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 62 460 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 62 460 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 62 460 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 62 460 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 62 460 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 62 460 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 62 460 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 62 460 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 62 460 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 62 460 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 62 460 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 62 460 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 62 460 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 62 460 Gs Rs (Sheet.at2 Sheet.Mt 0 62) (Sheet.at2 Sheet.Mt 1 62) (Sheet.at2 Sheet.Mt 2 62) = true := by decide +kernel
theorem ok : MeanLe 16 62 (Sheet.at2 Sheet.Mt 0 62 / 2 ^ 200) ∧ MeanLe 32 62 (Sheet.at2 Sheet.Mt 1 62 / 2 ^ 200) ∧ MeanLe 64 62 (Sheet.at2 Sheet.Mt 2 62 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q62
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
namespace Q64
meanLoad 64 468
theorem m : ckM 64 468 Gs = true ∧ ckM 64 468 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 468 160 64 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 64 468 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 64 468 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 64 468 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 64 468 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 64 468 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 64 468 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 64 468 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 64 468 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 64 468 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 64 468 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 64 468 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 64 468 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 64 468 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 64 468 Gs Rs (Sheet.at2 Sheet.Mt 0 64) (Sheet.at2 Sheet.Mt 1 64) (Sheet.at2 Sheet.Mt 2 64) = true := by decide +kernel
theorem ok : MeanLe 16 64 (Sheet.at2 Sheet.Mt 0 64 / 2 ^ 200) ∧ MeanLe 32 64 (Sheet.at2 Sheet.Mt 1 64 / 2 ^ 200) ∧ MeanLe 64 64 (Sheet.at2 Sheet.Mt 2 64 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q64
end ShrincsGolfCandidate.S2795.Mean
