import ShrincsGolfCandidate.Merge112
import ShrincsGolfCandidate.Merge113
import ShrincsGolfCandidate.Merge114
import ShrincsGolfCandidate.Merge115
import ShrincsGolfCandidate.Merge116
import ShrincsGolfCandidate.Merge117
import ShrincsGolfCandidate.Merge118

-- ==== merged from T3M_Verify_Nonbinary_ChainsGoodChecksPart8 ====
section

section

section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_13_0_part_0 : (List.range' 0 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_0_part_5 : (List.range' 5 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_0_part_10 : (List.range' 10 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_0_part_15 : (List.range' 15 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_0_part_20 : (List.range' 20 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_0 : (List.range' 0 25).all (inlineCheck 13) = true := by
  exact (@check_range_add (inlineCheck 13) 0 5 20 inlineBatch_13_0_part_0 (@check_range_add (inlineCheck 13) 5 5 15 inlineBatch_13_0_part_5 (@check_range_add (inlineCheck 13) 10 5 10 inlineBatch_13_0_part_10 (@check_range_add (inlineCheck 13) 15 5 5 inlineBatch_13_0_part_15 inlineBatch_13_0_part_20))))
theorem inlineGroupCheck_13_0 : inlineGroupCheck 13 0 25=true := by
  exact inlineBatch_13_0
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_13_25_part_25 : (List.range' 25 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_25_part_30 : (List.range' 30 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_25_part_35 : (List.range' 35 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_25_part_40 : (List.range' 40 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_25_part_45 : (List.range' 45 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_25 : (List.range' 25 25).all (inlineCheck 13) = true := by
  exact (@check_range_add (inlineCheck 13) 25 5 20 inlineBatch_13_25_part_25 (@check_range_add (inlineCheck 13) 30 5 15 inlineBatch_13_25_part_30 (@check_range_add (inlineCheck 13) 35 5 10 inlineBatch_13_25_part_35 (@check_range_add (inlineCheck 13) 40 5 5 inlineBatch_13_25_part_40 inlineBatch_13_25_part_45))))
theorem inlineGroupCheck_13_25 : inlineGroupCheck 13 25 25=true := by
  exact inlineBatch_13_25
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_13_50_part_50 : (List.range' 50 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_50_part_55 : (List.range' 55 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_50_part_60 : (List.range' 60 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_50_part_65 : (List.range' 65 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_50_part_70 : (List.range' 70 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_50 : (List.range' 50 25).all (inlineCheck 13) = true := by
  exact (@check_range_add (inlineCheck 13) 50 5 20 inlineBatch_13_50_part_50 (@check_range_add (inlineCheck 13) 55 5 15 inlineBatch_13_50_part_55 (@check_range_add (inlineCheck 13) 60 5 10 inlineBatch_13_50_part_60 (@check_range_add (inlineCheck 13) 65 5 5 inlineBatch_13_50_part_65 inlineBatch_13_50_part_70))))
theorem inlineGroupCheck_13_50 : inlineGroupCheck 13 50 25=true := by
  exact inlineBatch_13_50
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_13_75_part_75 : (List.range' 75 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_75_part_80 : (List.range' 80 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_75_part_85 : (List.range' 85 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_75_part_90 : (List.range' 90 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_75_part_95 : (List.range' 95 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_75 : (List.range' 75 25).all (inlineCheck 13) = true := by
  exact (@check_range_add (inlineCheck 13) 75 5 20 inlineBatch_13_75_part_75 (@check_range_add (inlineCheck 13) 80 5 15 inlineBatch_13_75_part_80 (@check_range_add (inlineCheck 13) 85 5 10 inlineBatch_13_75_part_85 (@check_range_add (inlineCheck 13) 90 5 5 inlineBatch_13_75_part_90 inlineBatch_13_75_part_95))))
theorem inlineGroupCheck_13_75 : inlineGroupCheck 13 75 25=true := by
  exact inlineBatch_13_75
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_13_100_part_100 : (List.range' 100 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_100_part_105 : (List.range' 105 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_100_part_110 : (List.range' 110 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_100_part_115 : (List.range' 115 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_100_part_120 : (List.range' 120 5).all (inlineCheck 13) = true := by decide +kernel
private theorem inlineBatch_13_100 : (List.range' 100 25).all (inlineCheck 13) = true := by
  exact (@check_range_add (inlineCheck 13) 100 5 20 inlineBatch_13_100_part_100 (@check_range_add (inlineCheck 13) 105 5 15 inlineBatch_13_100_part_105 (@check_range_add (inlineCheck 13) 110 5 10 inlineBatch_13_100_part_110 (@check_range_add (inlineCheck 13) 115 5 5 inlineBatch_13_100_part_115 inlineBatch_13_100_part_120))))
theorem inlineGroupCheck_13_100 : inlineGroupCheck 13 100 25=true := by
  exact inlineBatch_13_100
end ShrincsGolfCandidate.T3M.Nonbinary
end
end
end
-- ==== merged from T3M_Verify_Nonbinary_ChainsGoodChecksPart9 ====
section

section

section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_14_0_part_0 : (List.range' 0 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_0_part_5 : (List.range' 5 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_0_part_10 : (List.range' 10 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_0_part_15 : (List.range' 15 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_0_part_20 : (List.range' 20 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_0 : (List.range' 0 25).all (inlineCheck 14) = true := by
  exact (@check_range_add (inlineCheck 14) 0 5 20 inlineBatch_14_0_part_0 (@check_range_add (inlineCheck 14) 5 5 15 inlineBatch_14_0_part_5 (@check_range_add (inlineCheck 14) 10 5 10 inlineBatch_14_0_part_10 (@check_range_add (inlineCheck 14) 15 5 5 inlineBatch_14_0_part_15 inlineBatch_14_0_part_20))))
theorem inlineGroupCheck_14_0 : inlineGroupCheck 14 0 25=true := by
  exact inlineBatch_14_0
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_14_25_part_25 : (List.range' 25 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_25_part_30 : (List.range' 30 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_25_part_35 : (List.range' 35 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_25_part_40 : (List.range' 40 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_25_part_45 : (List.range' 45 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_25 : (List.range' 25 25).all (inlineCheck 14) = true := by
  exact (@check_range_add (inlineCheck 14) 25 5 20 inlineBatch_14_25_part_25 (@check_range_add (inlineCheck 14) 30 5 15 inlineBatch_14_25_part_30 (@check_range_add (inlineCheck 14) 35 5 10 inlineBatch_14_25_part_35 (@check_range_add (inlineCheck 14) 40 5 5 inlineBatch_14_25_part_40 inlineBatch_14_25_part_45))))
theorem inlineGroupCheck_14_25 : inlineGroupCheck 14 25 25=true := by
  exact inlineBatch_14_25
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_14_50_part_50 : (List.range' 50 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_50_part_55 : (List.range' 55 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_50_part_60 : (List.range' 60 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_50_part_65 : (List.range' 65 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_50_part_70 : (List.range' 70 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_50 : (List.range' 50 25).all (inlineCheck 14) = true := by
  exact (@check_range_add (inlineCheck 14) 50 5 20 inlineBatch_14_50_part_50 (@check_range_add (inlineCheck 14) 55 5 15 inlineBatch_14_50_part_55 (@check_range_add (inlineCheck 14) 60 5 10 inlineBatch_14_50_part_60 (@check_range_add (inlineCheck 14) 65 5 5 inlineBatch_14_50_part_65 inlineBatch_14_50_part_70))))
theorem inlineGroupCheck_14_50 : inlineGroupCheck 14 50 25=true := by
  exact inlineBatch_14_50
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_14_75_part_75 : (List.range' 75 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_75_part_80 : (List.range' 80 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_75_part_85 : (List.range' 85 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_75_part_90 : (List.range' 90 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_75_part_95 : (List.range' 95 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_75 : (List.range' 75 25).all (inlineCheck 14) = true := by
  exact (@check_range_add (inlineCheck 14) 75 5 20 inlineBatch_14_75_part_75 (@check_range_add (inlineCheck 14) 80 5 15 inlineBatch_14_75_part_80 (@check_range_add (inlineCheck 14) 85 5 10 inlineBatch_14_75_part_85 (@check_range_add (inlineCheck 14) 90 5 5 inlineBatch_14_75_part_90 inlineBatch_14_75_part_95))))
theorem inlineGroupCheck_14_75 : inlineGroupCheck 14 75 25=true := by
  exact inlineBatch_14_75
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_14_100_part_100 : (List.range' 100 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_100_part_105 : (List.range' 105 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_100_part_110 : (List.range' 110 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_100_part_115 : (List.range' 115 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_100_part_120 : (List.range' 120 5).all (inlineCheck 14) = true := by decide +kernel
private theorem inlineBatch_14_100 : (List.range' 100 25).all (inlineCheck 14) = true := by
  exact (@check_range_add (inlineCheck 14) 100 5 20 inlineBatch_14_100_part_100 (@check_range_add (inlineCheck 14) 105 5 15 inlineBatch_14_100_part_105 (@check_range_add (inlineCheck 14) 110 5 10 inlineBatch_14_100_part_110 (@check_range_add (inlineCheck 14) 115 5 5 inlineBatch_14_100_part_115 inlineBatch_14_100_part_120))))
theorem inlineGroupCheck_14_100 : inlineGroupCheck 14 100 25=true := by
  exact inlineBatch_14_100
end ShrincsGolfCandidate.T3M.Nonbinary
end
end
end
-- ==== merged from T3M_Verify_Nonbinary_ChainsGoodChecksPart10 ====
section

section

section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_15_0_part_0 : (List.range' 0 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_0_part_5 : (List.range' 5 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_0_part_10 : (List.range' 10 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_0_part_15 : (List.range' 15 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_0_part_20 : (List.range' 20 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_0 : (List.range' 0 25).all (inlineCheck 15) = true := by
  exact (@check_range_add (inlineCheck 15) 0 5 20 inlineBatch_15_0_part_0 (@check_range_add (inlineCheck 15) 5 5 15 inlineBatch_15_0_part_5 (@check_range_add (inlineCheck 15) 10 5 10 inlineBatch_15_0_part_10 (@check_range_add (inlineCheck 15) 15 5 5 inlineBatch_15_0_part_15 inlineBatch_15_0_part_20))))
theorem inlineGroupCheck_15_0 : inlineGroupCheck 15 0 25=true := by
  exact inlineBatch_15_0
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_15_25_part_25 : (List.range' 25 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_25_part_30 : (List.range' 30 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_25_part_35 : (List.range' 35 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_25_part_40 : (List.range' 40 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_25_part_45 : (List.range' 45 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_25 : (List.range' 25 25).all (inlineCheck 15) = true := by
  exact (@check_range_add (inlineCheck 15) 25 5 20 inlineBatch_15_25_part_25 (@check_range_add (inlineCheck 15) 30 5 15 inlineBatch_15_25_part_30 (@check_range_add (inlineCheck 15) 35 5 10 inlineBatch_15_25_part_35 (@check_range_add (inlineCheck 15) 40 5 5 inlineBatch_15_25_part_40 inlineBatch_15_25_part_45))))
theorem inlineGroupCheck_15_25 : inlineGroupCheck 15 25 25=true := by
  exact inlineBatch_15_25
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_15_50_part_50 : (List.range' 50 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_50_part_55 : (List.range' 55 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_50_part_60 : (List.range' 60 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_50_part_65 : (List.range' 65 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_50_part_70 : (List.range' 70 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_50 : (List.range' 50 25).all (inlineCheck 15) = true := by
  exact (@check_range_add (inlineCheck 15) 50 5 20 inlineBatch_15_50_part_50 (@check_range_add (inlineCheck 15) 55 5 15 inlineBatch_15_50_part_55 (@check_range_add (inlineCheck 15) 60 5 10 inlineBatch_15_50_part_60 (@check_range_add (inlineCheck 15) 65 5 5 inlineBatch_15_50_part_65 inlineBatch_15_50_part_70))))
theorem inlineGroupCheck_15_50 : inlineGroupCheck 15 50 25=true := by
  exact inlineBatch_15_50
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_15_75_part_75 : (List.range' 75 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_75_part_80 : (List.range' 80 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_75_part_85 : (List.range' 85 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_75_part_90 : (List.range' 90 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_75_part_95 : (List.range' 95 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_75 : (List.range' 75 25).all (inlineCheck 15) = true := by
  exact (@check_range_add (inlineCheck 15) 75 5 20 inlineBatch_15_75_part_75 (@check_range_add (inlineCheck 15) 80 5 15 inlineBatch_15_75_part_80 (@check_range_add (inlineCheck 15) 85 5 10 inlineBatch_15_75_part_85 (@check_range_add (inlineCheck 15) 90 5 5 inlineBatch_15_75_part_90 inlineBatch_15_75_part_95))))
theorem inlineGroupCheck_15_75 : inlineGroupCheck 15 75 25=true := by
  exact inlineBatch_15_75
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
private theorem inlineBatch_15_100_part_100 : (List.range' 100 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_100_part_105 : (List.range' 105 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_100_part_110 : (List.range' 110 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_100_part_115 : (List.range' 115 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_100_part_120 : (List.range' 120 5).all (inlineCheck 15) = true := by decide +kernel
private theorem inlineBatch_15_100 : (List.range' 100 25).all (inlineCheck 15) = true := by
  exact (@check_range_add (inlineCheck 15) 100 5 20 inlineBatch_15_100_part_100 (@check_range_add (inlineCheck 15) 105 5 15 inlineBatch_15_100_part_105 (@check_range_add (inlineCheck 15) 110 5 10 inlineBatch_15_100_part_110 (@check_range_add (inlineCheck 15) 115 5 5 inlineBatch_15_100_part_115 inlineBatch_15_100_part_120))))
theorem inlineGroupCheck_15_100 : inlineGroupCheck 15 100 25=true := by
  exact inlineBatch_15_100
end ShrincsGolfCandidate.T3M.Nonbinary
end
end
end
-- ==== merged from T3M_Verify_Nonbinary_ChainsGoodChecksPart11 ====
section

section

section
namespace ShrincsGolfCandidate.T3M.Nonbinary
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
/-- T51: the r5 groups' (9 <= q < 16) invalid ranks 125 / 126 land on zero words (127: below the code). -/
theorem fault_top_word (q : Nat) (hq : q<16) (h9 : 9≤q) : (lcode (entOff q)).head?=some 0 := by
  interval_cases q <;> decide +kernel
theorem fault_top126_word (q : Nat) (hq : q<16) (h9 : 9≤q) (he : 1024≤entOff q) :
    (lcode (entOff q-1024)).head?=some 0 := by
  interval_cases q <;> first | (norm_num [entOff] at he; done) | decide +kernel
end ShrincsGolfCandidate.T3M.Nonbinary
end
section
namespace ShrincsGolfCandidate.T3M.Nonbinary
open ShrincsGolfCandidate.Legacy ShrincsGolfCandidate.Legacy.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.Rv
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000
theorem tripleCheck_at (q : Nat) (hq : q<17) (hn : inl q=false) : tripleCheck q=true := by
  interval_cases q
  all_goals first | (simp [inl] at hn) | skip
  exacts [tripleCheck_0, tripleCheck_1, tripleCheck_2, tripleCheck_3, tripleCheck_4, tripleCheck_5,
    tripleCheck_6, tripleCheck_7, tripleCheck_8, tripleCheck_10, tripleCheck_11, tripleCheck_12, tripleCheck_16]
theorem inlineGroupCheck_at (q : Nat) (hq : inl q=true) :
    inlineGroupCheck q 0 25=true ∧ inlineGroupCheck q 25 25=true ∧ inlineGroupCheck q 50 25=true ∧
      inlineGroupCheck q 75 25=true ∧ inlineGroupCheck q 100 25=true := by
  have h : q=9 ∨ q=13 ∨ q=14 ∨ q=15 := by simp [inl] at hq; omega
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨inlineGroupCheck_9_0,inlineGroupCheck_9_25,inlineGroupCheck_9_50,inlineGroupCheck_9_75,inlineGroupCheck_9_100⟩
  · exact ⟨inlineGroupCheck_13_0,inlineGroupCheck_13_25,inlineGroupCheck_13_50,inlineGroupCheck_13_75,inlineGroupCheck_13_100⟩
  · exact ⟨inlineGroupCheck_14_0,inlineGroupCheck_14_25,inlineGroupCheck_14_50,inlineGroupCheck_14_75,
      inlineGroupCheck_14_100⟩
  · exact ⟨inlineGroupCheck_15_0,inlineGroupCheck_15_25,inlineGroupCheck_15_50,inlineGroupCheck_15_75,
      inlineGroupCheck_15_100⟩
theorem inlineCheck_static_at (q k : Nat) (hq : inl q=true) (hk : k<125) : inlineCheck q k=true := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := inlineGroupCheck_at q hq
  have pick : ∀ lo, inlineGroupCheck q lo 25=true → lo ≤ k → k<lo+25 → inlineCheck q k=true := by
    intro lo h hl hh
    exact List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨hl,by omega⟩)
  by_cases a : k<25
  · exact pick 0 h0 (by omega) (by omega)
  by_cases b : k<50
  · exact pick 25 h1 (by omega) (by omega)
  by_cases d : k<75
  · exact pick 50 h2 (by omega) (by omega)
  by_cases e : k<100
  · exact pick 75 h3 (by omega) (by omega)
  · exact pick 100 h4 (by omega) (by omega)
theorem entCheck_at (q k : Nat) (hq : q<17) (hn : inl q=false) (hk : k<nRank q) : entCheck q k=true := by
  have h := tripleCheck_at q hq hn
  simp only [tripleCheck,Bool.and_eq_true] at h
  exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1 k (List.mem_range.mpr hk))).1
theorem static_false_of_row_false (q k : Nat) (h : rowInl q k=false) : inl q=false := by
  simp [rowInl, Bool.or_eq_false_iff] at h
  exact h.1
theorem rowInl_lt (q k : Nat) (h : rowInl q k=true) : q<16 := by
  simp [rowInl, inl] at h
  omega
theorem rowInl_ge (q k : Nat) (h : rowInl q k=true) : 9≤q := by
  simp [rowInl, inl] at h
  omega
theorem mx_inl (q : Nat) (hq : inl q=true) : mx q=4 := by
  simp [inl] at hq; unfold mx; rw [if_neg (by omega), if_pos (by omega)]
theorem mx_rowInl (q k : Nat) (hq : rowInl q k=true) : mx q=4 := by
  have h1 := rowInl_lt q k hq
  have h2 := rowInl_ge q k hq
  unfold mx; rw [if_neg (by omega), if_pos h1]
theorem nRank_rowInl (q k : Nat) (hq : rowInl q k=true) : nRank q=125 := by
  have h1 := rowInl_lt q k hq
  unfold nRank; rw [if_neg (by omega), mx_rowInl q k hq]; norm_num
theorem inlineCheck_at (q k : Nat) (hq : rowInl q k=true) (hk : k<125) : inlineCheck q k=true := by
  cases hn : inl q
  · have hq16 := rowInl_lt q k hq
    have h := entCheck_at q k (by omega) hn (by rw [nRank_rowInl q k hq]; exact hk)
    simpa only [entCheck,hq,if_true] using h
  · exact inlineCheck_static_at q k hn hk
theorem s8Check_at (q k : Nat) (hq : q<17) (hk : k<nRank q) : s8Check q k=true := by
  cases hn : inl q
  · have h := tripleCheck_at q hq hn
    simp only [tripleCheck,Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.1 k (List.mem_range.mpr hk))).2
  · have hm := mx_inl q hn
    have h16 : q ≠ 16 := by rintro rfl; simp [inl] at hn
    unfold nRank at hk; rw [if_neg h16, hm] at hk
    have h := inlineCheck_static_at q k hn (by norm_num at hk; omega)
    simp only [inlineCheck,Bool.and_eq_true] at h
    exact h.1.1.1.1
/-- Shared bodies of the r6 groups (all `dB, dC ≤ 5`) and of #938's non-inline r5 groups (`dB + dC < 3`). -/
theorem blockCheck_at (q dB dC : Nat) (hq : q<16) (hn : inl q=false) (hB : dB ≤ mx q) (hC : dC ≤ mx q)
    (hBC : q<9 ∨ dB+dC < 3) : blockCheck q dB dC=true := by
  have h := tripleCheck_at q (by omega) hn
  simp only [tripleCheck,Bool.and_eq_true] at h
  have h16 : q ≠ 16 := by omega
  have hh : (mx q+1)*dB+dC<nBlock q := by
    unfold nBlock; rw [if_neg h16]
    unfold mx at *
    split_ifs at * <;> nlinarith
  have e1 : ((mx q+1)*dB+dC)/(mx q+1)=dB := by
    unfold mx at *
    split_ifs at * <;> omega
  have e2 : ((mx q+1)*dB+dC)%(mx q+1)=dC := by
    unfold mx at *
    split_ifs at * <;> omega
  have hb := List.all_eq_true.mp h.2 ((mx q+1)*dB+dC) (List.mem_range.mpr hh)
  unfold liveBlock at hb
  rw [if_neg h16, e1, e2, if_pos (by omega)] at hb
  exact hb
/-- The r7 pair's 7 bodies (ladder of chain 48, chain 49 with digit `dB`, checksum dispatch). -/
theorem pairBlockCheck_at (dB : Nat) (hB : dB ≤ 6) : blockCheck 16 dB 0=true := by
  have h := tripleCheck_16
  simp only [tripleCheck,Bool.and_eq_true] at h
  have hb := List.all_eq_true.mp h.2 dB (List.mem_range.mpr (by unfold nBlock; simp; omega))
  unfold liveBlock at hb
  rw [if_pos rfl] at hb
  exact hb
theorem s8Run_at (q k : Nat) (hq : q<17) (hk : k<nRank q) :
    (if q=0 then rOK (vrun (entW 0 k) 1) (guardR k) else rOK (vrun (entW q k) 1) (s8R (kss q k) (entW q k)))=true := by
  exact s8Check_at q k hq hk
/-! ### T51: guards, checksum landings and arms (Part5) -/
theorem guard6Check_at (g raw : Nat) (hg : g<9) (hr : raw<256) : guard6Check g raw=true := by
  have h : guard6All g=true := by
    interval_cases g
    exacts [guard6All_0, guard6All_1, guard6All_2, guard6All_3, guard6All_4, guard6All_5, guard6All_6, guard6All_7,
      guard6All_8]
  exact List.all_eq_true.mp h raw (List.mem_range.mpr hr)
theorem r7GuardCheck_at (k : Nat) (hk : k<126) : r7GuardCheck k=true :=
  List.all_eq_true.mp r7GuardAll_ok k (List.mem_range.mpr hk)
theorem ckGuardCheck_at (ds : Nat) (hd : ds<232) : ckGuardCheck ds=true :=
  List.all_eq_true.mp ckGuardAll_ok ds (List.mem_range.mpr hd)
theorem ckArmCheck_at (d : Nat) (hd : d<6) : ckArmCheck d=true :=
  List.all_eq_true.mp ckArmAll_ok d (List.mem_range.mpr hd)
end ShrincsGolfCandidate.T3M.Nonbinary
end
end
end
