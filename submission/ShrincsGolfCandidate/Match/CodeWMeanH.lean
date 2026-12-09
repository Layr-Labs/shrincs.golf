import ShrincsGolfCandidate.Match.CodeWMeanG
/-! Weighted middle code: mean direct coverage after 128 (rounds 6 to 0) signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet
namespace Q128
theorem c6_14 : allR 92 37 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_13 : allR 78 14 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_12 : allR 68 10 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_11 : allR 60 8 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_10 : allR 47 13 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_9 : allR 38 9 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_8 : allR 32 6 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_7 : allR 26 6 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_6 : allR 21 5 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_5 : allR 17 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_4 : allR 13 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_3 : allR 9 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_2 : allR 6 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_1 : allR 3 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6_0 : allR 0 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6 : all 129 (fR 128 724 Gs Rs 6) = true := (join _ 92 37 129 rfl c6_14 (join _ 78 14 92 rfl c6_13 (join _ 68 10 78 rfl c6_12 (join _ 60 8 68 rfl c6_11 (join _ 47 13 60 rfl c6_10 (join _ 38 9 47 rfl c6_9 (join _ 32 6 38 rfl c6_8 (join _ 26 6 32 rfl c6_7 (join _ 21 5 26 rfl c6_6 (join _ 17 4 21 rfl c6_5 (join _ 13 4 17 rfl c6_4 (join _ 9 4 13 rfl c6_3 (join _ 6 3 9 rfl c6_2 (join _ 3 3 6 rfl c6_1 (join _ 0 3 3 rfl c6_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c5_14 : allR 92 37 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_13 : allR 78 14 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_12 : allR 68 10 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_11 : allR 60 8 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_10 : allR 47 13 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_9 : allR 38 9 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_8 : allR 32 6 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_7 : allR 26 6 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_6 : allR 21 5 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_5 : allR 17 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_4 : allR 13 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_3 : allR 9 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_2 : allR 6 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_1 : allR 3 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5_0 : allR 0 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5 : all 129 (fR 128 724 Gs Rs 5) = true := (join _ 92 37 129 rfl c5_14 (join _ 78 14 92 rfl c5_13 (join _ 68 10 78 rfl c5_12 (join _ 60 8 68 rfl c5_11 (join _ 47 13 60 rfl c5_10 (join _ 38 9 47 rfl c5_9 (join _ 32 6 38 rfl c5_8 (join _ 26 6 32 rfl c5_7 (join _ 21 5 26 rfl c5_6 (join _ 17 4 21 rfl c5_5 (join _ 13 4 17 rfl c5_4 (join _ 9 4 13 rfl c5_3 (join _ 6 3 9 rfl c5_2 (join _ 3 3 6 rfl c5_1 (join _ 0 3 3 rfl c5_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c4_14 : allR 92 37 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_13 : allR 78 14 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_12 : allR 68 10 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_11 : allR 60 8 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_10 : allR 47 13 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_9 : allR 38 9 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_8 : allR 32 6 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_7 : allR 26 6 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_6 : allR 21 5 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_5 : allR 17 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_4 : allR 13 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_3 : allR 9 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_2 : allR 6 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_1 : allR 3 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4_0 : allR 0 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4 : all 129 (fR 128 724 Gs Rs 4) = true := (join _ 92 37 129 rfl c4_14 (join _ 78 14 92 rfl c4_13 (join _ 68 10 78 rfl c4_12 (join _ 60 8 68 rfl c4_11 (join _ 47 13 60 rfl c4_10 (join _ 38 9 47 rfl c4_9 (join _ 32 6 38 rfl c4_8 (join _ 26 6 32 rfl c4_7 (join _ 21 5 26 rfl c4_6 (join _ 17 4 21 rfl c4_5 (join _ 13 4 17 rfl c4_4 (join _ 9 4 13 rfl c4_3 (join _ 6 3 9 rfl c4_2 (join _ 3 3 6 rfl c4_1 (join _ 0 3 3 rfl c4_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c3_14 : allR 92 37 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_13 : allR 78 14 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_12 : allR 68 10 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_11 : allR 60 8 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_10 : allR 47 13 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_9 : allR 38 9 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_8 : allR 32 6 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_7 : allR 26 6 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_6 : allR 21 5 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_5 : allR 17 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_4 : allR 13 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_3 : allR 9 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_2 : allR 6 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_1 : allR 3 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3_0 : allR 0 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3 : all 129 (fR 128 724 Gs Rs 3) = true := (join _ 92 37 129 rfl c3_14 (join _ 78 14 92 rfl c3_13 (join _ 68 10 78 rfl c3_12 (join _ 60 8 68 rfl c3_11 (join _ 47 13 60 rfl c3_10 (join _ 38 9 47 rfl c3_9 (join _ 32 6 38 rfl c3_8 (join _ 26 6 32 rfl c3_7 (join _ 21 5 26 rfl c3_6 (join _ 17 4 21 rfl c3_5 (join _ 13 4 17 rfl c3_4 (join _ 9 4 13 rfl c3_3 (join _ 6 3 9 rfl c3_2 (join _ 3 3 6 rfl c3_1 (join _ 0 3 3 rfl c3_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c2_14 : allR 92 37 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_13 : allR 78 14 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_12 : allR 68 10 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_11 : allR 60 8 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_10 : allR 47 13 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_9 : allR 38 9 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_8 : allR 32 6 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_7 : allR 26 6 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_6 : allR 21 5 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_5 : allR 17 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_4 : allR 13 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_3 : allR 9 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_2 : allR 6 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_1 : allR 3 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2_0 : allR 0 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2 : all 129 (fR 128 724 Gs Rs 2) = true := (join _ 92 37 129 rfl c2_14 (join _ 78 14 92 rfl c2_13 (join _ 68 10 78 rfl c2_12 (join _ 60 8 68 rfl c2_11 (join _ 47 13 60 rfl c2_10 (join _ 38 9 47 rfl c2_9 (join _ 32 6 38 rfl c2_8 (join _ 26 6 32 rfl c2_7 (join _ 21 5 26 rfl c2_6 (join _ 17 4 21 rfl c2_5 (join _ 13 4 17 rfl c2_4 (join _ 9 4 13 rfl c2_3 (join _ 6 3 9 rfl c2_2 (join _ 3 3 6 rfl c2_1 (join _ 0 3 3 rfl c2_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c1_14 : allR 92 37 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_13 : allR 78 14 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_12 : allR 68 10 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_11 : allR 60 8 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_10 : allR 47 13 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_9 : allR 38 9 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_8 : allR 32 6 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_7 : allR 26 6 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_6 : allR 21 5 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_5 : allR 17 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_4 : allR 13 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_3 : allR 9 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_2 : allR 6 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_1 : allR 3 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1_0 : allR 0 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1 : all 129 (fR 128 724 Gs Rs 1) = true := (join _ 92 37 129 rfl c1_14 (join _ 78 14 92 rfl c1_13 (join _ 68 10 78 rfl c1_12 (join _ 60 8 68 rfl c1_11 (join _ 47 13 60 rfl c1_10 (join _ 38 9 47 rfl c1_9 (join _ 32 6 38 rfl c1_8 (join _ 26 6 32 rfl c1_7 (join _ 21 5 26 rfl c1_6 (join _ 17 4 21 rfl c1_5 (join _ 13 4 17 rfl c1_4 (join _ 9 4 13 rfl c1_3 (join _ 6 3 9 rfl c1_2 (join _ 3 3 6 rfl c1_1 (join _ 0 3 3 rfl c1_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem z_14 : allR 92 37 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_13 : allR 78 14 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_12 : allR 68 10 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_11 : allR 60 8 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_10 : allR 47 13 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_9 : allR 38 9 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_8 : allR 32 6 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_7 : allR 26 6 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_6 : allR 21 5 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_5 : allR 17 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_4 : allR 13 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_3 : allR 9 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_2 : allR 6 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_1 : allR 3 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_0 : allR 0 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z : all 129 (fZ 128 724 Gs Rs Cs) = true := (join _ 92 37 129 rfl z_14 (join _ 78 14 92 rfl z_13 (join _ 68 10 78 rfl z_12 (join _ 60 8 68 rfl z_11 (join _ 47 13 60 rfl z_10 (join _ 38 9 47 rfl z_9 (join _ 32 6 38 rfl z_8 (join _ 26 6 32 rfl z_7 (join _ 21 5 26 rfl z_6 (join _ 17 4 21 rfl z_5 (join _ 13 4 17 rfl z_4 (join _ 9 4 13 rfl z_3 (join _ 6 3 9 rfl z_2 (join _ 3 3 6 rfl z_1 (join _ 0 3 3 rfl z_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem o0 : okZ 128 (Sheet.at2 Sheet.Mf 0 2) 28 (gr Cs 0) = true := by decide +kernel
theorem o1 : okZ 128 (Sheet.at2 Sheet.Mf 1 2) 30 (gr Cs 1) = true := by decide +kernel
theorem o2 : okZ 128 (Sheet.at2 Sheet.Mf 2 2) 30 (gr Cs 2) = true := by decide +kernel
theorem ok : MeanLe 16 128 (Sheet.at2 Sheet.Mf 0 2 / 2 ^ 200) ∧ MeanLe 32 128 (Sheet.at2 Sheet.Mf 1 2 / 2 ^ 200) ∧ MeanLe 64 128 (Sheet.at2 Sheet.Mf 2 2 / 2 ^ 200) :=
  load_ok (by norm_num) mG mR s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) (ck0_ok z o0 o1 o2)
end Q128
end ShrincsGolfCandidate.CodeW.Mean
