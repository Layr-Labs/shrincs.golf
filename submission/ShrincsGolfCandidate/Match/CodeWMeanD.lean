import ShrincsGolfCandidate.Match.CodeWMeanSplit
/-! Weighted middle code: mean direct coverage after 56 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet
namespace Q56
meanLoadW 56 436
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
end ShrincsGolfCandidate.CodeW.Mean
