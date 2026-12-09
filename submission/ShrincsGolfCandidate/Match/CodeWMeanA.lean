import ShrincsGolfCandidate.Match.CodeWMeanSplit
/-! Weighted middle code: mean direct coverage after 1 to 30 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet
namespace Q1
meanLoadW 1 216
theorem m : ckM 1 216 Gs = true ∧ ckM 1 216 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 216 160 1 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 1 216 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 1 216 Gs Rs (Sheet.at2 Sheet.Mt 0 1) (Sheet.at2 Sheet.Mt 1 1) (Sheet.at2 Sheet.Mt 2 1) = true := by decide +kernel
theorem ok : MeanLe 16 1 (Sheet.at2 Sheet.Mt 0 1 / 2 ^ 200) ∧ MeanLe 32 1 (Sheet.at2 Sheet.Mt 1 1 / 2 ^ 200) ∧ MeanLe 64 1 (Sheet.at2 Sheet.Mt 2 1 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q1
namespace Q2
meanLoadW 2 220
theorem m : ckM 2 220 Gs = true ∧ ckM 2 220 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 220 160 2 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 2 220 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 2 220 Gs Rs (Sheet.at2 Sheet.Mt 0 2) (Sheet.at2 Sheet.Mt 1 2) (Sheet.at2 Sheet.Mt 2 2) = true := by decide +kernel
theorem ok : MeanLe 16 2 (Sheet.at2 Sheet.Mt 0 2 / 2 ^ 200) ∧ MeanLe 32 2 (Sheet.at2 Sheet.Mt 1 2 / 2 ^ 200) ∧ MeanLe 64 2 (Sheet.at2 Sheet.Mt 2 2 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q2
namespace Q3
meanLoadW 3 224
theorem m : ckM 3 224 Gs = true ∧ ckM 3 224 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 224 160 3 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 3 224 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 3 224 Gs Rs (Sheet.at2 Sheet.Mt 0 3) (Sheet.at2 Sheet.Mt 1 3) (Sheet.at2 Sheet.Mt 2 3) = true := by decide +kernel
theorem ok : MeanLe 16 3 (Sheet.at2 Sheet.Mt 0 3 / 2 ^ 200) ∧ MeanLe 32 3 (Sheet.at2 Sheet.Mt 1 3 / 2 ^ 200) ∧ MeanLe 64 3 (Sheet.at2 Sheet.Mt 2 3 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q3
namespace Q4
meanLoadW 4 228
theorem m : ckM 4 228 Gs = true ∧ ckM 4 228 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 228 160 4 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 4 228 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 4 228 Gs Rs (Sheet.at2 Sheet.Mt 0 4) (Sheet.at2 Sheet.Mt 1 4) (Sheet.at2 Sheet.Mt 2 4) = true := by decide +kernel
theorem ok : MeanLe 16 4 (Sheet.at2 Sheet.Mt 0 4 / 2 ^ 200) ∧ MeanLe 32 4 (Sheet.at2 Sheet.Mt 1 4 / 2 ^ 200) ∧ MeanLe 64 4 (Sheet.at2 Sheet.Mt 2 4 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q4
namespace Q5
meanLoadW 5 232
theorem m : ckM 5 232 Gs = true ∧ ckM 5 232 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 232 160 5 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 5 232 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 5 232 Gs Rs (Sheet.at2 Sheet.Mt 0 5) (Sheet.at2 Sheet.Mt 1 5) (Sheet.at2 Sheet.Mt 2 5) = true := by decide +kernel
theorem ok : MeanLe 16 5 (Sheet.at2 Sheet.Mt 0 5 / 2 ^ 200) ∧ MeanLe 32 5 (Sheet.at2 Sheet.Mt 1 5 / 2 ^ 200) ∧ MeanLe 64 5 (Sheet.at2 Sheet.Mt 2 5 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q5
namespace Q6
meanLoadW 6 236
theorem m : ckM 6 236 Gs = true ∧ ckM 6 236 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 236 160 6 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 6 236 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 6 236 Gs Rs (Sheet.at2 Sheet.Mt 0 6) (Sheet.at2 Sheet.Mt 1 6) (Sheet.at2 Sheet.Mt 2 6) = true := by decide +kernel
theorem ok : MeanLe 16 6 (Sheet.at2 Sheet.Mt 0 6 / 2 ^ 200) ∧ MeanLe 32 6 (Sheet.at2 Sheet.Mt 1 6 / 2 ^ 200) ∧ MeanLe 64 6 (Sheet.at2 Sheet.Mt 2 6 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q6
namespace Q7
meanLoadW 7 240
theorem m : ckM 7 240 Gs = true ∧ ckM 7 240 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 240 160 7 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 7 240 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 7 240 Gs Rs (Sheet.at2 Sheet.Mt 0 7) (Sheet.at2 Sheet.Mt 1 7) (Sheet.at2 Sheet.Mt 2 7) = true := by decide +kernel
theorem ok : MeanLe 16 7 (Sheet.at2 Sheet.Mt 0 7 / 2 ^ 200) ∧ MeanLe 32 7 (Sheet.at2 Sheet.Mt 1 7 / 2 ^ 200) ∧ MeanLe 64 7 (Sheet.at2 Sheet.Mt 2 7 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q7
namespace Q8
meanLoadW 8 244
theorem m : ckM 8 244 Gs = true ∧ ckM 8 244 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 244 160 8 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 8 244 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 8 244 Gs Rs (Sheet.at2 Sheet.Mt 0 8) (Sheet.at2 Sheet.Mt 1 8) (Sheet.at2 Sheet.Mt 2 8) = true := by decide +kernel
theorem ok : MeanLe 16 8 (Sheet.at2 Sheet.Mt 0 8 / 2 ^ 200) ∧ MeanLe 32 8 (Sheet.at2 Sheet.Mt 1 8 / 2 ^ 200) ∧ MeanLe 64 8 (Sheet.at2 Sheet.Mt 2 8 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q8
namespace Q9
meanLoadW 9 248
theorem m : ckM 9 248 Gs = true ∧ ckM 9 248 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 248 160 9 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 9 248 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 9 248 Gs Rs (Sheet.at2 Sheet.Mt 0 9) (Sheet.at2 Sheet.Mt 1 9) (Sheet.at2 Sheet.Mt 2 9) = true := by decide +kernel
theorem ok : MeanLe 16 9 (Sheet.at2 Sheet.Mt 0 9 / 2 ^ 200) ∧ MeanLe 32 9 (Sheet.at2 Sheet.Mt 1 9 / 2 ^ 200) ∧ MeanLe 64 9 (Sheet.at2 Sheet.Mt 2 9 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q9
namespace Q10
meanLoadW 10 252
theorem m : ckM 10 252 Gs = true ∧ ckM 10 252 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 252 160 10 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 10 252 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 10 252 Gs Rs (Sheet.at2 Sheet.Mt 0 10) (Sheet.at2 Sheet.Mt 1 10) (Sheet.at2 Sheet.Mt 2 10) = true := by decide +kernel
theorem ok : MeanLe 16 10 (Sheet.at2 Sheet.Mt 0 10 / 2 ^ 200) ∧ MeanLe 32 10 (Sheet.at2 Sheet.Mt 1 10 / 2 ^ 200) ∧ MeanLe 64 10 (Sheet.at2 Sheet.Mt 2 10 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q10
namespace Q11
meanLoadW 11 256
theorem m : ckM 11 256 Gs = true ∧ ckM 11 256 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 256 160 11 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 11 256 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 11 256 Gs Rs (Sheet.at2 Sheet.Mt 0 11) (Sheet.at2 Sheet.Mt 1 11) (Sheet.at2 Sheet.Mt 2 11) = true := by decide +kernel
theorem ok : MeanLe 16 11 (Sheet.at2 Sheet.Mt 0 11 / 2 ^ 200) ∧ MeanLe 32 11 (Sheet.at2 Sheet.Mt 1 11 / 2 ^ 200) ∧ MeanLe 64 11 (Sheet.at2 Sheet.Mt 2 11 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q11
namespace Q12
meanLoadW 12 260
theorem m : ckM 12 260 Gs = true ∧ ckM 12 260 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 260 160 12 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 12 260 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 12 260 Gs Rs (Sheet.at2 Sheet.Mt 0 12) (Sheet.at2 Sheet.Mt 1 12) (Sheet.at2 Sheet.Mt 2 12) = true := by decide +kernel
theorem ok : MeanLe 16 12 (Sheet.at2 Sheet.Mt 0 12 / 2 ^ 200) ∧ MeanLe 32 12 (Sheet.at2 Sheet.Mt 1 12 / 2 ^ 200) ∧ MeanLe 64 12 (Sheet.at2 Sheet.Mt 2 12 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q12
namespace Q13
meanLoadW 13 264
theorem m : ckM 13 264 Gs = true ∧ ckM 13 264 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 264 160 13 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 13 264 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 13 264 Gs Rs (Sheet.at2 Sheet.Mt 0 13) (Sheet.at2 Sheet.Mt 1 13) (Sheet.at2 Sheet.Mt 2 13) = true := by decide +kernel
theorem ok : MeanLe 16 13 (Sheet.at2 Sheet.Mt 0 13 / 2 ^ 200) ∧ MeanLe 32 13 (Sheet.at2 Sheet.Mt 1 13 / 2 ^ 200) ∧ MeanLe 64 13 (Sheet.at2 Sheet.Mt 2 13 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q13
namespace Q14
meanLoadW 14 268
theorem m : ckM 14 268 Gs = true ∧ ckM 14 268 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 268 160 14 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 14 268 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 14 268 Gs Rs (Sheet.at2 Sheet.Mt 0 14) (Sheet.at2 Sheet.Mt 1 14) (Sheet.at2 Sheet.Mt 2 14) = true := by decide +kernel
theorem ok : MeanLe 16 14 (Sheet.at2 Sheet.Mt 0 14 / 2 ^ 200) ∧ MeanLe 32 14 (Sheet.at2 Sheet.Mt 1 14 / 2 ^ 200) ∧ MeanLe 64 14 (Sheet.at2 Sheet.Mt 2 14 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q14
namespace Q15
meanLoadW 15 272
theorem m : ckM 15 272 Gs = true ∧ ckM 15 272 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 272 160 15 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 15 272 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 15 272 Gs Rs (Sheet.at2 Sheet.Mt 0 15) (Sheet.at2 Sheet.Mt 1 15) (Sheet.at2 Sheet.Mt 2 15) = true := by decide +kernel
theorem ok : MeanLe 16 15 (Sheet.at2 Sheet.Mt 0 15 / 2 ^ 200) ∧ MeanLe 32 15 (Sheet.at2 Sheet.Mt 1 15 / 2 ^ 200) ∧ MeanLe 64 15 (Sheet.at2 Sheet.Mt 2 15 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q15
namespace Q16
meanLoadW 16 276
theorem m : ckM 16 276 Gs = true ∧ ckM 16 276 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 276 160 16 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 16 276 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 16 276 Gs Rs (Sheet.at2 Sheet.Mt 0 16) (Sheet.at2 Sheet.Mt 1 16) (Sheet.at2 Sheet.Mt 2 16) = true := by decide +kernel
theorem ok : MeanLe 16 16 (Sheet.at2 Sheet.Mt 0 16 / 2 ^ 200) ∧ MeanLe 32 16 (Sheet.at2 Sheet.Mt 1 16 / 2 ^ 200) ∧ MeanLe 64 16 (Sheet.at2 Sheet.Mt 2 16 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q16
namespace Q17
meanLoadW 17 280
theorem m : ckM 17 280 Gs = true ∧ ckM 17 280 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 280 160 17 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 17 280 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 17 280 Gs Rs (Sheet.at2 Sheet.Mt 0 17) (Sheet.at2 Sheet.Mt 1 17) (Sheet.at2 Sheet.Mt 2 17) = true := by decide +kernel
theorem ok : MeanLe 16 17 (Sheet.at2 Sheet.Mt 0 17 / 2 ^ 200) ∧ MeanLe 32 17 (Sheet.at2 Sheet.Mt 1 17 / 2 ^ 200) ∧ MeanLe 64 17 (Sheet.at2 Sheet.Mt 2 17 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q17
namespace Q18
meanLoadW 18 284
theorem m : ckM 18 284 Gs = true ∧ ckM 18 284 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 284 160 18 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 18 284 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 18 284 Gs Rs (Sheet.at2 Sheet.Mt 0 18) (Sheet.at2 Sheet.Mt 1 18) (Sheet.at2 Sheet.Mt 2 18) = true := by decide +kernel
theorem ok : MeanLe 16 18 (Sheet.at2 Sheet.Mt 0 18 / 2 ^ 200) ∧ MeanLe 32 18 (Sheet.at2 Sheet.Mt 1 18 / 2 ^ 200) ∧ MeanLe 64 18 (Sheet.at2 Sheet.Mt 2 18 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q18
namespace Q19
meanLoadW 19 288
theorem m : ckM 19 288 Gs = true ∧ ckM 19 288 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 288 160 19 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 19 288 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 19 288 Gs Rs (Sheet.at2 Sheet.Mt 0 19) (Sheet.at2 Sheet.Mt 1 19) (Sheet.at2 Sheet.Mt 2 19) = true := by decide +kernel
theorem ok : MeanLe 16 19 (Sheet.at2 Sheet.Mt 0 19 / 2 ^ 200) ∧ MeanLe 32 19 (Sheet.at2 Sheet.Mt 1 19 / 2 ^ 200) ∧ MeanLe 64 19 (Sheet.at2 Sheet.Mt 2 19 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q19
namespace Q20
meanLoadW 20 292
theorem m : ckM 20 292 Gs = true ∧ ckM 20 292 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 292 160 20 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 20 292 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 20 292 Gs Rs (Sheet.at2 Sheet.Mt 0 20) (Sheet.at2 Sheet.Mt 1 20) (Sheet.at2 Sheet.Mt 2 20) = true := by decide +kernel
theorem ok : MeanLe 16 20 (Sheet.at2 Sheet.Mt 0 20 / 2 ^ 200) ∧ MeanLe 32 20 (Sheet.at2 Sheet.Mt 1 20 / 2 ^ 200) ∧ MeanLe 64 20 (Sheet.at2 Sheet.Mt 2 20 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q20
namespace Q21
meanLoadW 21 296
theorem m : ckM 21 296 Gs = true ∧ ckM 21 296 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 296 160 21 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 21 296 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 21 296 Gs Rs (Sheet.at2 Sheet.Mt 0 21) (Sheet.at2 Sheet.Mt 1 21) (Sheet.at2 Sheet.Mt 2 21) = true := by decide +kernel
theorem ok : MeanLe 16 21 (Sheet.at2 Sheet.Mt 0 21 / 2 ^ 200) ∧ MeanLe 32 21 (Sheet.at2 Sheet.Mt 1 21 / 2 ^ 200) ∧ MeanLe 64 21 (Sheet.at2 Sheet.Mt 2 21 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q21
namespace Q22
meanLoadW 22 300
theorem m : ckM 22 300 Gs = true ∧ ckM 22 300 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 300 160 22 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 22 300 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 22 300 Gs Rs (Sheet.at2 Sheet.Mt 0 22) (Sheet.at2 Sheet.Mt 1 22) (Sheet.at2 Sheet.Mt 2 22) = true := by decide +kernel
theorem ok : MeanLe 16 22 (Sheet.at2 Sheet.Mt 0 22 / 2 ^ 200) ∧ MeanLe 32 22 (Sheet.at2 Sheet.Mt 1 22 / 2 ^ 200) ∧ MeanLe 64 22 (Sheet.at2 Sheet.Mt 2 22 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q22
namespace Q23
meanLoadW 23 304
theorem m : ckM 23 304 Gs = true ∧ ckM 23 304 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 304 160 23 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 23 304 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 23 304 Gs Rs (Sheet.at2 Sheet.Mt 0 23) (Sheet.at2 Sheet.Mt 1 23) (Sheet.at2 Sheet.Mt 2 23) = true := by decide +kernel
theorem ok : MeanLe 16 23 (Sheet.at2 Sheet.Mt 0 23 / 2 ^ 200) ∧ MeanLe 32 23 (Sheet.at2 Sheet.Mt 1 23 / 2 ^ 200) ∧ MeanLe 64 23 (Sheet.at2 Sheet.Mt 2 23 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q23
namespace Q24
meanLoadW 24 308
theorem m : ckM 24 308 Gs = true ∧ ckM 24 308 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 308 160 24 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 24 308 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 24 308 Gs Rs (Sheet.at2 Sheet.Mt 0 24) (Sheet.at2 Sheet.Mt 1 24) (Sheet.at2 Sheet.Mt 2 24) = true := by decide +kernel
theorem ok : MeanLe 16 24 (Sheet.at2 Sheet.Mt 0 24 / 2 ^ 200) ∧ MeanLe 32 24 (Sheet.at2 Sheet.Mt 1 24 / 2 ^ 200) ∧ MeanLe 64 24 (Sheet.at2 Sheet.Mt 2 24 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q24
namespace Q25
meanLoadW 25 312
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
meanLoadW 26 316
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
meanLoadW 27 320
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
meanLoadW 28 324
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
meanLoadW 29 328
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
meanLoadW 30 332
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
end ShrincsGolfCandidate.CodeW.Mean
