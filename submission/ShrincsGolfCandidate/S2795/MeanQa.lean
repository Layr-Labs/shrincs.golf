import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q1
meanLoad 1 216
theorem m : ckM 1 216 Gs = true ∧ ckM 1 216 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 216 160 1 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 1 216 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 1 216 Gs Rs (Sheet.at2 Sheet.Mt 0 1) (Sheet.at2 Sheet.Mt 1 1) (Sheet.at2 Sheet.Mt 2 1) = true := by decide +kernel
theorem ok : MeanLe 16 1 (Sheet.at2 Sheet.Mt 0 1 / 2 ^ 200) ∧ MeanLe 32 1 (Sheet.at2 Sheet.Mt 1 1 / 2 ^ 200) ∧ MeanLe 64 1 (Sheet.at2 Sheet.Mt 2 1 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q1
namespace Q2
meanLoad 2 220
theorem m : ckM 2 220 Gs = true ∧ ckM 2 220 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 220 160 2 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 2 220 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 2 220 Gs Rs (Sheet.at2 Sheet.Mt 0 2) (Sheet.at2 Sheet.Mt 1 2) (Sheet.at2 Sheet.Mt 2 2) = true := by decide +kernel
theorem ok : MeanLe 16 2 (Sheet.at2 Sheet.Mt 0 2 / 2 ^ 200) ∧ MeanLe 32 2 (Sheet.at2 Sheet.Mt 1 2 / 2 ^ 200) ∧ MeanLe 64 2 (Sheet.at2 Sheet.Mt 2 2 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q2
namespace Q3
meanLoad 3 224
theorem m : ckM 3 224 Gs = true ∧ ckM 3 224 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 224 160 3 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 3 224 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 3 224 Gs Rs (Sheet.at2 Sheet.Mt 0 3) (Sheet.at2 Sheet.Mt 1 3) (Sheet.at2 Sheet.Mt 2 3) = true := by decide +kernel
theorem ok : MeanLe 16 3 (Sheet.at2 Sheet.Mt 0 3 / 2 ^ 200) ∧ MeanLe 32 3 (Sheet.at2 Sheet.Mt 1 3 / 2 ^ 200) ∧ MeanLe 64 3 (Sheet.at2 Sheet.Mt 2 3 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q3
namespace Q4
meanLoad 4 228
theorem m : ckM 4 228 Gs = true ∧ ckM 4 228 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 228 160 4 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 4 228 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 4 228 Gs Rs (Sheet.at2 Sheet.Mt 0 4) (Sheet.at2 Sheet.Mt 1 4) (Sheet.at2 Sheet.Mt 2 4) = true := by decide +kernel
theorem ok : MeanLe 16 4 (Sheet.at2 Sheet.Mt 0 4 / 2 ^ 200) ∧ MeanLe 32 4 (Sheet.at2 Sheet.Mt 1 4 / 2 ^ 200) ∧ MeanLe 64 4 (Sheet.at2 Sheet.Mt 2 4 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q4
namespace Q5
meanLoad 5 232
theorem m : ckM 5 232 Gs = true ∧ ckM 5 232 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 232 160 5 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 5 232 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 5 232 Gs Rs (Sheet.at2 Sheet.Mt 0 5) (Sheet.at2 Sheet.Mt 1 5) (Sheet.at2 Sheet.Mt 2 5) = true := by decide +kernel
theorem ok : MeanLe 16 5 (Sheet.at2 Sheet.Mt 0 5 / 2 ^ 200) ∧ MeanLe 32 5 (Sheet.at2 Sheet.Mt 1 5 / 2 ^ 200) ∧ MeanLe 64 5 (Sheet.at2 Sheet.Mt 2 5 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q5
namespace Q6
meanLoad 6 236
theorem m : ckM 6 236 Gs = true ∧ ckM 6 236 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 236 160 6 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 6 236 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 6 236 Gs Rs (Sheet.at2 Sheet.Mt 0 6) (Sheet.at2 Sheet.Mt 1 6) (Sheet.at2 Sheet.Mt 2 6) = true := by decide +kernel
theorem ok : MeanLe 16 6 (Sheet.at2 Sheet.Mt 0 6 / 2 ^ 200) ∧ MeanLe 32 6 (Sheet.at2 Sheet.Mt 1 6 / 2 ^ 200) ∧ MeanLe 64 6 (Sheet.at2 Sheet.Mt 2 6 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q6
namespace Q7
meanLoad 7 240
theorem m : ckM 7 240 Gs = true ∧ ckM 7 240 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 240 160 7 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 7 240 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 7 240 Gs Rs (Sheet.at2 Sheet.Mt 0 7) (Sheet.at2 Sheet.Mt 1 7) (Sheet.at2 Sheet.Mt 2 7) = true := by decide +kernel
theorem ok : MeanLe 16 7 (Sheet.at2 Sheet.Mt 0 7 / 2 ^ 200) ∧ MeanLe 32 7 (Sheet.at2 Sheet.Mt 1 7 / 2 ^ 200) ∧ MeanLe 64 7 (Sheet.at2 Sheet.Mt 2 7 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q7
namespace Q8
meanLoad 8 244
theorem m : ckM 8 244 Gs = true ∧ ckM 8 244 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 244 160 8 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 8 244 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 8 244 Gs Rs (Sheet.at2 Sheet.Mt 0 8) (Sheet.at2 Sheet.Mt 1 8) (Sheet.at2 Sheet.Mt 2 8) = true := by decide +kernel
theorem ok : MeanLe 16 8 (Sheet.at2 Sheet.Mt 0 8 / 2 ^ 200) ∧ MeanLe 32 8 (Sheet.at2 Sheet.Mt 1 8 / 2 ^ 200) ∧ MeanLe 64 8 (Sheet.at2 Sheet.Mt 2 8 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q8
namespace Q9
meanLoad 9 248
theorem m : ckM 9 248 Gs = true ∧ ckM 9 248 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 248 160 9 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 9 248 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 9 248 Gs Rs (Sheet.at2 Sheet.Mt 0 9) (Sheet.at2 Sheet.Mt 1 9) (Sheet.at2 Sheet.Mt 2 9) = true := by decide +kernel
theorem ok : MeanLe 16 9 (Sheet.at2 Sheet.Mt 0 9 / 2 ^ 200) ∧ MeanLe 32 9 (Sheet.at2 Sheet.Mt 1 9 / 2 ^ 200) ∧ MeanLe 64 9 (Sheet.at2 Sheet.Mt 2 9 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q9
namespace Q10
meanLoad 10 252
theorem m : ckM 10 252 Gs = true ∧ ckM 10 252 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 252 160 10 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 10 252 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 10 252 Gs Rs (Sheet.at2 Sheet.Mt 0 10) (Sheet.at2 Sheet.Mt 1 10) (Sheet.at2 Sheet.Mt 2 10) = true := by decide +kernel
theorem ok : MeanLe 16 10 (Sheet.at2 Sheet.Mt 0 10 / 2 ^ 200) ∧ MeanLe 32 10 (Sheet.at2 Sheet.Mt 1 10 / 2 ^ 200) ∧ MeanLe 64 10 (Sheet.at2 Sheet.Mt 2 10 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q10
namespace Q11
meanLoad 11 256
theorem m : ckM 11 256 Gs = true ∧ ckM 11 256 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 256 160 11 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 11 256 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 11 256 Gs Rs (Sheet.at2 Sheet.Mt 0 11) (Sheet.at2 Sheet.Mt 1 11) (Sheet.at2 Sheet.Mt 2 11) = true := by decide +kernel
theorem ok : MeanLe 16 11 (Sheet.at2 Sheet.Mt 0 11 / 2 ^ 200) ∧ MeanLe 32 11 (Sheet.at2 Sheet.Mt 1 11 / 2 ^ 200) ∧ MeanLe 64 11 (Sheet.at2 Sheet.Mt 2 11 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q11
namespace Q12
meanLoad 12 260
theorem m : ckM 12 260 Gs = true ∧ ckM 12 260 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 260 160 12 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 12 260 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 12 260 Gs Rs (Sheet.at2 Sheet.Mt 0 12) (Sheet.at2 Sheet.Mt 1 12) (Sheet.at2 Sheet.Mt 2 12) = true := by decide +kernel
theorem ok : MeanLe 16 12 (Sheet.at2 Sheet.Mt 0 12 / 2 ^ 200) ∧ MeanLe 32 12 (Sheet.at2 Sheet.Mt 1 12 / 2 ^ 200) ∧ MeanLe 64 12 (Sheet.at2 Sheet.Mt 2 12 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q12
namespace Q13
meanLoad 13 264
theorem m : ckM 13 264 Gs = true ∧ ckM 13 264 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 264 160 13 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 13 264 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 13 264 Gs Rs (Sheet.at2 Sheet.Mt 0 13) (Sheet.at2 Sheet.Mt 1 13) (Sheet.at2 Sheet.Mt 2 13) = true := by decide +kernel
theorem ok : MeanLe 16 13 (Sheet.at2 Sheet.Mt 0 13 / 2 ^ 200) ∧ MeanLe 32 13 (Sheet.at2 Sheet.Mt 1 13 / 2 ^ 200) ∧ MeanLe 64 13 (Sheet.at2 Sheet.Mt 2 13 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q13
namespace Q14
meanLoad 14 268
theorem m : ckM 14 268 Gs = true ∧ ckM 14 268 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 268 160 14 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 14 268 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 14 268 Gs Rs (Sheet.at2 Sheet.Mt 0 14) (Sheet.at2 Sheet.Mt 1 14) (Sheet.at2 Sheet.Mt 2 14) = true := by decide +kernel
theorem ok : MeanLe 16 14 (Sheet.at2 Sheet.Mt 0 14 / 2 ^ 200) ∧ MeanLe 32 14 (Sheet.at2 Sheet.Mt 1 14 / 2 ^ 200) ∧ MeanLe 64 14 (Sheet.at2 Sheet.Mt 2 14 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q14
namespace Q15
meanLoad 15 272
theorem m : ckM 15 272 Gs = true ∧ ckM 15 272 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 272 160 15 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 15 272 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 15 272 Gs Rs (Sheet.at2 Sheet.Mt 0 15) (Sheet.at2 Sheet.Mt 1 15) (Sheet.at2 Sheet.Mt 2 15) = true := by decide +kernel
theorem ok : MeanLe 16 15 (Sheet.at2 Sheet.Mt 0 15 / 2 ^ 200) ∧ MeanLe 32 15 (Sheet.at2 Sheet.Mt 1 15 / 2 ^ 200) ∧ MeanLe 64 15 (Sheet.at2 Sheet.Mt 2 15 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q15
namespace Q16
meanLoad 16 276
theorem m : ckM 16 276 Gs = true ∧ ckM 16 276 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 276 160 16 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 16 276 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 16 276 Gs Rs (Sheet.at2 Sheet.Mt 0 16) (Sheet.at2 Sheet.Mt 1 16) (Sheet.at2 Sheet.Mt 2 16) = true := by decide +kernel
theorem ok : MeanLe 16 16 (Sheet.at2 Sheet.Mt 0 16 / 2 ^ 200) ∧ MeanLe 32 16 (Sheet.at2 Sheet.Mt 1 16 / 2 ^ 200) ∧ MeanLe 64 16 (Sheet.at2 Sheet.Mt 2 16 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q16
end ShrincsGolfCandidate.S2795.Mean
