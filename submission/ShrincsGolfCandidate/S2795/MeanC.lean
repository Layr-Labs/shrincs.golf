import ShrincsGolfCandidate.S2795.MeanSplit
/-! Mean direct coverage after 44 to 52 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q44
meanLoad 44 388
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
namespace Q45
meanLoad 45 392
theorem m : ckM 45 392 Gs = true ∧ ckM 45 392 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 392 160 45 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 45 392 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 45 392 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 45 392 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 45 392 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 45 392 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 45 392 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 45 392 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 45 392 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 45 392 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 45 392 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 45 392 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 45 392 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 45 392 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 45 392 Gs Rs (Sheet.at2 Sheet.Mt 0 45) (Sheet.at2 Sheet.Mt 1 45) (Sheet.at2 Sheet.Mt 2 45) = true := by decide +kernel
theorem ok : MeanLe 16 45 (Sheet.at2 Sheet.Mt 0 45 / 2 ^ 200) ∧ MeanLe 32 45 (Sheet.at2 Sheet.Mt 1 45 / 2 ^ 200) ∧ MeanLe 64 45 (Sheet.at2 Sheet.Mt 2 45 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q45
namespace Q46
meanLoad 46 396
theorem m : ckM 46 396 Gs = true ∧ ckM 46 396 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 396 160 46 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 46 396 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 46 396 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 46 396 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 46 396 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 46 396 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 46 396 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 46 396 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 46 396 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 46 396 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 46 396 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 46 396 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 46 396 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 46 396 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 46 396 Gs Rs (Sheet.at2 Sheet.Mt 0 46) (Sheet.at2 Sheet.Mt 1 46) (Sheet.at2 Sheet.Mt 2 46) = true := by decide +kernel
theorem ok : MeanLe 16 46 (Sheet.at2 Sheet.Mt 0 46 / 2 ^ 200) ∧ MeanLe 32 46 (Sheet.at2 Sheet.Mt 1 46 / 2 ^ 200) ∧ MeanLe 64 46 (Sheet.at2 Sheet.Mt 2 46 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q46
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
