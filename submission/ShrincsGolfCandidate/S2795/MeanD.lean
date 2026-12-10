import ShrincsGolfCandidate.S2795.MeanSplit
/-! Mean direct coverage after 53 to 58 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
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
namespace Q55
meanLoad 55 432
theorem m : ckM 55 432 Gs = true ∧ ckM 55 432 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 432 160 55 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 55 432 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 55 432 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 55 432 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 55 432 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 55 432 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 55 432 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 55 432 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 55 432 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 55 432 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 55 432 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 55 432 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 55 432 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 55 432 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 55 432 Gs Rs (Sheet.at2 Sheet.Mt 0 55) (Sheet.at2 Sheet.Mt 1 55) (Sheet.at2 Sheet.Mt 2 55) = true := by decide +kernel
theorem ok : MeanLe 16 55 (Sheet.at2 Sheet.Mt 0 55 / 2 ^ 200) ∧ MeanLe 32 55 (Sheet.at2 Sheet.Mt 1 55 / 2 ^ 200) ∧ MeanLe 64 55 (Sheet.at2 Sheet.Mt 2 55 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q55
namespace Q56
meanLoad 56 436
theorem m : ckM 56 436 Gs = true ∧ ckM 56 436 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 436 160 56 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 56 436 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 56 436 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 56 436 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 56 436 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 56 436 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 56 436 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 56 436 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 56 436 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 56 436 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 56 436 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 56 436 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 56 436 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 56 436 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 56 436 Gs Rs (Sheet.at2 Sheet.Mt 0 56) (Sheet.at2 Sheet.Mt 1 56) (Sheet.at2 Sheet.Mt 2 56) = true := by decide +kernel
theorem ok : MeanLe 16 56 (Sheet.at2 Sheet.Mt 0 56 / 2 ^ 200) ∧ MeanLe 32 56 (Sheet.at2 Sheet.Mt 1 56 / 2 ^ 200) ∧ MeanLe 64 56 (Sheet.at2 Sheet.Mt 2 56 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q56
namespace Q57
meanLoad 57 440
theorem m : ckM 57 440 Gs = true ∧ ckM 57 440 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 440 160 57 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 57 440 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 57 440 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 57 440 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 57 440 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 57 440 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 57 440 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 57 440 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 57 440 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 57 440 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 57 440 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 57 440 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 57 440 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 57 440 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 57 440 Gs Rs (Sheet.at2 Sheet.Mt 0 57) (Sheet.at2 Sheet.Mt 1 57) (Sheet.at2 Sheet.Mt 2 57) = true := by decide +kernel
theorem ok : MeanLe 16 57 (Sheet.at2 Sheet.Mt 0 57 / 2 ^ 200) ∧ MeanLe 32 57 (Sheet.at2 Sheet.Mt 1 57 / 2 ^ 200) ∧ MeanLe 64 57 (Sheet.at2 Sheet.Mt 2 57 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q57
namespace Q58
meanLoad 58 444
theorem m : ckM 58 444 Gs = true ∧ ckM 58 444 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 444 160 58 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 58 444 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 58 444 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 58 444 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 58 444 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 58 444 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 58 444 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 58 444 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 58 444 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 58 444 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 58 444 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 58 444 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 58 444 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 58 444 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 58 444 Gs Rs (Sheet.at2 Sheet.Mt 0 58) (Sheet.at2 Sheet.Mt 1 58) (Sheet.at2 Sheet.Mt 2 58) = true := by decide +kernel
theorem ok : MeanLe 16 58 (Sheet.at2 Sheet.Mt 0 58 / 2 ^ 200) ∧ MeanLe 32 58 (Sheet.at2 Sheet.Mt 1 58 / 2 ^ 200) ∧ MeanLe 64 58 (Sheet.at2 Sheet.Mt 2 58 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q58
end ShrincsGolfCandidate.S2795.Mean
