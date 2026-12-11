import ShrincsGolfCandidate.Match.CodeWMeanSplit
/-! Weighted middle code: mean direct coverage after 44 and 48 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet
namespace Q44
meanLoadW 44 388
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
namespace Q48
meanLoadW 48 404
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
end ShrincsGolfCandidate.CodeW.Mean
