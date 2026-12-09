import ShrincsGolfCandidate.S2795.MeanSplit
/-! Mean direct coverage after 80 and 96 signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
open Sheet
namespace Q80
meanLoad 80 532
theorem m : ckM 80 532 Gs = true ∧ ckM 80 532 Rs = true := ⟨by decide +kernel, by decide +kernel⟩
theorem s : okS 532 160 80 l14 (gr Gs 14) (gr Rs 14) = true := by decide +kernel
theorem c1 : ckR 80 532 Gs Rs 1 = true := by decide +kernel
theorem c2 : ckR 80 532 Gs Rs 2 = true := by decide +kernel
theorem c3 : ckR 80 532 Gs Rs 3 = true := by decide +kernel
theorem c4 : ckR 80 532 Gs Rs 4 = true := by decide +kernel
theorem c5 : ckR 80 532 Gs Rs 5 = true := by decide +kernel
theorem c6 : ckR 80 532 Gs Rs 6 = true := by decide +kernel
theorem c7 : ckR 80 532 Gs Rs 7 = true := by decide +kernel
theorem c8 : ckR 80 532 Gs Rs 8 = true := by decide +kernel
theorem c9 : ckR 80 532 Gs Rs 9 = true := by decide +kernel
theorem c10 : ckR 80 532 Gs Rs 10 = true := by decide +kernel
theorem c11 : ckR 80 532 Gs Rs 11 = true := by decide +kernel
theorem c12 : ckR 80 532 Gs Rs 12 = true := by decide +kernel
theorem c13 : ckR 80 532 Gs Rs 13 = true := by decide +kernel
theorem f : ck0 80 532 Gs Rs (Sheet.at2 Sheet.Mf 0 0) (Sheet.at2 Sheet.Mf 1 0) (Sheet.at2 Sheet.Mf 2 0) = true := by decide +kernel
theorem ok : MeanLe 16 80 (Sheet.at2 Sheet.Mf 0 0 / 2 ^ 200) ∧ MeanLe 32 80 (Sheet.at2 Sheet.Mf 1 0 / 2 ^ 200) ∧ MeanLe 64 80 (Sheet.at2 Sheet.Mf 2 0 / 2 ^ 200) :=
  load_ok (by norm_num) m.1 m.2 s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) f
end Q80
namespace Q96
meanLoad 96 596
meanFin 96 596
theorem mG : ckM 96 596 Gs = true := by decide +kernel
theorem mR : ckM 96 596 Rs = true := by decide +kernel
theorem s_3 : allR 29 68 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_2 : allR 16 13 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_1 : allR 7 9 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_0 : allR 0 7 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s : all 97 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := (join _ 29 68 97 rfl s_3 (join _ 16 13 29 rfl s_2 (join _ 7 9 16 rfl s_1 (join _ 0 7 7 rfl s_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
namespace Q96
theorem c8_3 : allR 29 68 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8_2 : allR 16 13 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8_1 : allR 7 9 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8_0 : allR 0 7 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8 : all 97 (fR 96 596 Gs Rs 8) = true := (join _ 29 68 97 rfl c8_3 (join _ 16 13 29 rfl c8_2 (join _ 7 9 16 rfl c8_1 (join _ 0 7 7 rfl c8_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c9_3 : allR 29 68 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9_2 : allR 16 13 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9_1 : allR 7 9 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9_0 : allR 0 7 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9 : all 97 (fR 96 596 Gs Rs 9) = true := (join _ 29 68 97 rfl c9_3 (join _ 16 13 29 rfl c9_2 (join _ 7 9 16 rfl c9_1 (join _ 0 7 7 rfl c9_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c10_3 : allR 29 68 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10_2 : allR 16 13 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10_1 : allR 7 9 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10_0 : allR 0 7 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10 : all 97 (fR 96 596 Gs Rs 10) = true := (join _ 29 68 97 rfl c10_3 (join _ 16 13 29 rfl c10_2 (join _ 7 9 16 rfl c10_1 (join _ 0 7 7 rfl c10_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c11_3 : allR 29 68 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11_2 : allR 16 13 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11_1 : allR 7 9 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11_0 : allR 0 7 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11 : all 97 (fR 96 596 Gs Rs 11) = true := (join _ 29 68 97 rfl c11_3 (join _ 16 13 29 rfl c11_2 (join _ 7 9 16 rfl c11_1 (join _ 0 7 7 rfl c11_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c12_3 : allR 29 68 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12_2 : allR 16 13 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12_1 : allR 7 9 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12_0 : allR 0 7 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12 : all 97 (fR 96 596 Gs Rs 12) = true := (join _ 29 68 97 rfl c12_3 (join _ 16 13 29 rfl c12_2 (join _ 7 9 16 rfl c12_1 (join _ 0 7 7 rfl c12_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c13_3 : allR 29 68 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13_2 : allR 16 13 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13_1 : allR 7 9 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13_0 : allR 0 7 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13 : all 97 (fR 96 596 Gs Rs 13) = true := (join _ 29 68 97 rfl c13_3 (join _ 16 13 29 rfl c13_2 (join _ 7 9 16 rfl c13_1 (join _ 0 7 7 rfl c13_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
namespace Q96
theorem c2_3 : allR 29 68 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2_2 : allR 16 13 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2_1 : allR 7 9 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2_0 : allR 0 7 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2 : all 97 (fR 96 596 Gs Rs 2) = true := (join _ 29 68 97 rfl c2_3 (join _ 16 13 29 rfl c2_2 (join _ 7 9 16 rfl c2_1 (join _ 0 7 7 rfl c2_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c3_3 : allR 29 68 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3_2 : allR 16 13 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3_1 : allR 7 9 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3_0 : allR 0 7 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3 : all 97 (fR 96 596 Gs Rs 3) = true := (join _ 29 68 97 rfl c3_3 (join _ 16 13 29 rfl c3_2 (join _ 7 9 16 rfl c3_1 (join _ 0 7 7 rfl c3_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c4_3 : allR 29 68 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4_2 : allR 16 13 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4_1 : allR 7 9 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4_0 : allR 0 7 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4 : all 97 (fR 96 596 Gs Rs 4) = true := (join _ 29 68 97 rfl c4_3 (join _ 16 13 29 rfl c4_2 (join _ 7 9 16 rfl c4_1 (join _ 0 7 7 rfl c4_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c5_3 : allR 29 68 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5_2 : allR 16 13 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5_1 : allR 7 9 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5_0 : allR 0 7 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5 : all 97 (fR 96 596 Gs Rs 5) = true := (join _ 29 68 97 rfl c5_3 (join _ 16 13 29 rfl c5_2 (join _ 7 9 16 rfl c5_1 (join _ 0 7 7 rfl c5_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c6_3 : allR 29 68 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6_2 : allR 16 13 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6_1 : allR 7 9 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6_0 : allR 0 7 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6 : all 97 (fR 96 596 Gs Rs 6) = true := (join _ 29 68 97 rfl c6_3 (join _ 16 13 29 rfl c6_2 (join _ 7 9 16 rfl c6_1 (join _ 0 7 7 rfl c6_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c7_3 : allR 29 68 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7_2 : allR 16 13 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7_1 : allR 7 9 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7_0 : allR 0 7 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7 : all 97 (fR 96 596 Gs Rs 7) = true := (join _ 29 68 97 rfl c7_3 (join _ 16 13 29 rfl c7_2 (join _ 7 9 16 rfl c7_1 (join _ 0 7 7 rfl c7_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
namespace Q96
theorem c1_3 : allR 29 68 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1_2 : allR 16 13 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1_1 : allR 7 9 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1_0 : allR 0 7 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1 : all 97 (fR 96 596 Gs Rs 1) = true := (join _ 29 68 97 rfl c1_3 (join _ 16 13 29 rfl c1_2 (join _ 7 9 16 rfl c1_1 (join _ 0 7 7 rfl c1_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem z_3 : allR 29 68 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z_2 : allR 16 13 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z_1 : allR 7 9 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z_0 : allR 0 7 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z : all 97 (fZ 96 596 Gs Rs Cs) = true := (join _ 29 68 97 rfl z_3 (join _ 16 13 29 rfl z_2 (join _ 7 9 16 rfl z_1 (join _ 0 7 7 rfl z_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
namespace Q96
theorem o0 : okZ 96 (Sheet.at2 Sheet.Mf 0 1) 28 (gr Cs 0) = true := by decide +kernel
theorem o1 : okZ 96 (Sheet.at2 Sheet.Mf 1 1) 30 (gr Cs 1) = true := by decide +kernel
theorem o2 : okZ 96 (Sheet.at2 Sheet.Mf 2 1) 30 (gr Cs 2) = true := by decide +kernel
theorem ok : MeanLe 16 96 (Sheet.at2 Sheet.Mf 0 1 / 2 ^ 200) ∧ MeanLe 32 96 (Sheet.at2 Sheet.Mf 1 1 / 2 ^ 200) ∧ MeanLe 64 96 (Sheet.at2 Sheet.Mf 2 1 / 2 ^ 200) :=
  load_ok (by norm_num) mG mR s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) (ck0_ok z o0 o1 o2)
end Q96
end ShrincsGolfCandidate.S2795.Mean
