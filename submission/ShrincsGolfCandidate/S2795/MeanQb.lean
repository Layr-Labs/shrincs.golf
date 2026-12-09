import ShrincsGolfCandidate.S2795.MeanLoad
import ShrincsGolfCandidate.S2795.MeanGen
set_option debug.skipKernelTC true

/-! Mean direct coverage after 17, 18, 19, 20, 21, 22, 23, 24 signatures: kernel checks of all rounds. -/

set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q17
meanLoad 17 280
theorem m : ckM 17 280 Gs = true ∧ ckM 17 280 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 280 160 17 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 17 280 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 17 280 Gs Rs (Sheet.at2 Sheet.Mt 0 17) (Sheet.at2 Sheet.Mt 1 17) (Sheet.at2 Sheet.Mt 2 17) = true := by decide +kernel
theorem ok : MeanLe 16 17 (Sheet.at2 Sheet.Mt 0 17 / 2 ^ 200) ∧ MeanLe 32 17 (Sheet.at2 Sheet.Mt 1 17 / 2 ^ 200) ∧ MeanLe 64 17 (Sheet.at2 Sheet.Mt 2 17 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q17
namespace Q18
meanLoad 18 284
theorem m : ckM 18 284 Gs = true ∧ ckM 18 284 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 284 160 18 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 18 284 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 18 284 Gs Rs (Sheet.at2 Sheet.Mt 0 18) (Sheet.at2 Sheet.Mt 1 18) (Sheet.at2 Sheet.Mt 2 18) = true := by decide +kernel
theorem ok : MeanLe 16 18 (Sheet.at2 Sheet.Mt 0 18 / 2 ^ 200) ∧ MeanLe 32 18 (Sheet.at2 Sheet.Mt 1 18 / 2 ^ 200) ∧ MeanLe 64 18 (Sheet.at2 Sheet.Mt 2 18 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q18
namespace Q19
meanLoad 19 288
theorem m : ckM 19 288 Gs = true ∧ ckM 19 288 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 288 160 19 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 19 288 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 19 288 Gs Rs (Sheet.at2 Sheet.Mt 0 19) (Sheet.at2 Sheet.Mt 1 19) (Sheet.at2 Sheet.Mt 2 19) = true := by decide +kernel
theorem ok : MeanLe 16 19 (Sheet.at2 Sheet.Mt 0 19 / 2 ^ 200) ∧ MeanLe 32 19 (Sheet.at2 Sheet.Mt 1 19 / 2 ^ 200) ∧ MeanLe 64 19 (Sheet.at2 Sheet.Mt 2 19 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q19
namespace Q20
meanLoad 20 292
theorem m : ckM 20 292 Gs = true ∧ ckM 20 292 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 292 160 20 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 20 292 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 20 292 Gs Rs (Sheet.at2 Sheet.Mt 0 20) (Sheet.at2 Sheet.Mt 1 20) (Sheet.at2 Sheet.Mt 2 20) = true := by decide +kernel
theorem ok : MeanLe 16 20 (Sheet.at2 Sheet.Mt 0 20 / 2 ^ 200) ∧ MeanLe 32 20 (Sheet.at2 Sheet.Mt 1 20 / 2 ^ 200) ∧ MeanLe 64 20 (Sheet.at2 Sheet.Mt 2 20 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q20
namespace Q21
meanLoad 21 296
theorem m : ckM 21 296 Gs = true ∧ ckM 21 296 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 296 160 21 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 21 296 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 21 296 Gs Rs (Sheet.at2 Sheet.Mt 0 21) (Sheet.at2 Sheet.Mt 1 21) (Sheet.at2 Sheet.Mt 2 21) = true := by decide +kernel
theorem ok : MeanLe 16 21 (Sheet.at2 Sheet.Mt 0 21 / 2 ^ 200) ∧ MeanLe 32 21 (Sheet.at2 Sheet.Mt 1 21 / 2 ^ 200) ∧ MeanLe 64 21 (Sheet.at2 Sheet.Mt 2 21 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q21
namespace Q22
meanLoad 22 300
theorem m : ckM 22 300 Gs = true ∧ ckM 22 300 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 300 160 22 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 22 300 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 22 300 Gs Rs (Sheet.at2 Sheet.Mt 0 22) (Sheet.at2 Sheet.Mt 1 22) (Sheet.at2 Sheet.Mt 2 22) = true := by decide +kernel
theorem ok : MeanLe 16 22 (Sheet.at2 Sheet.Mt 0 22 / 2 ^ 200) ∧ MeanLe 32 22 (Sheet.at2 Sheet.Mt 1 22 / 2 ^ 200) ∧ MeanLe 64 22 (Sheet.at2 Sheet.Mt 2 22 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q22
namespace Q23
meanLoad 23 304
theorem m : ckM 23 304 Gs = true ∧ ckM 23 304 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 304 160 23 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 23 304 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 23 304 Gs Rs (Sheet.at2 Sheet.Mt 0 23) (Sheet.at2 Sheet.Mt 1 23) (Sheet.at2 Sheet.Mt 2 23) = true := by decide +kernel
theorem ok : MeanLe 16 23 (Sheet.at2 Sheet.Mt 0 23 / 2 ^ 200) ∧ MeanLe 32 23 (Sheet.at2 Sheet.Mt 1 23 / 2 ^ 200) ∧ MeanLe 64 23 (Sheet.at2 Sheet.Mt 2 23 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q23
namespace Q24
meanLoad 24 308
theorem m : ckM 24 308 Gs = true ∧ ckM 24 308 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 308 160 24 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c : all 13 (fun r => ckR 24 308 Gs Rs (Nat.succ r)) = true := by decide +kernel
theorem f : ck0 24 308 Gs Rs (Sheet.at2 Sheet.Mt 0 24) (Sheet.at2 Sheet.Mt 1 24) (Sheet.at2 Sheet.Mt 2 24) = true := by decide +kernel
theorem ok : MeanLe 16 24 (Sheet.at2 Sheet.Mt 0 24 / 2 ^ 200) ∧ MeanLe 32 24 (Sheet.at2 Sheet.Mt 1 24 / 2 ^ 200) ∧ MeanLe 64 24 (Sheet.at2 Sheet.Mt 2 24 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1; exact all_eq.mp c r (by omega)) f
end Q24
end ShrincsGolfCandidate.S2795.Mean
