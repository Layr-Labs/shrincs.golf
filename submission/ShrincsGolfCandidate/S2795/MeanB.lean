import ShrincsGolfCandidate.S2795.MeanSplit
/-! Mean direct coverage after 31 to 43 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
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
