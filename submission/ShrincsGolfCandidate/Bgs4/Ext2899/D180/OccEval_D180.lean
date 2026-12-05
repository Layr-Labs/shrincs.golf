import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert1_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert2_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert3_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert4_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert5_D180

/-! EXT-4 `D180`: `evalBgsTot160` from the 100 per-load certificates (`= wel.eval_tot(inst_cov)`). -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem tailUb160_val : tailUb160 = 1 := by decide +kernel

set_option maxRecDepth 400000 in
theorem evalBgsTotLit_val : evalBgsTotLit = 178242296707329 := by
  rw [evalBgsTot160_eq_sum, tailUb160_val, Q_MAX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    clampedC160_1, clampedC160_2, clampedC160_3, clampedC160_4, clampedC160_5, clampedC160_6, clampedC160_7, clampedC160_8, clampedC160_9, clampedC160_10, clampedC160_11, clampedC160_12, clampedC160_13, clampedC160_14, clampedC160_15, clampedC160_16, clampedC160_17, clampedC160_18, clampedC160_19, clampedC160_20, clampedC160_21, clampedC160_22, clampedC160_23, clampedC160_24, clampedC160_25, clampedC160_26, clampedC160_27, clampedC160_28, clampedC160_29, clampedC160_30, clampedC160_31, clampedC160_32, clampedC160_33, clampedC160_34, clampedC160_35, clampedC160_36, clampedC160_37, clampedC160_38, clampedC160_39, clampedC160_40, clampedC160_41, clampedC160_42, clampedC160_43, clampedC160_44, clampedC160_45, clampedC160_46, clampedC160_47, clampedC160_48, clampedC160_49, clampedC160_50, clampedC160_51, clampedC160_52, clampedC160_53, clampedC160_54, clampedC160_55, clampedC160_56, clampedC160_57, clampedC160_58, clampedC160_59, clampedC160_60, clampedC160_61, clampedC160_62, clampedC160_63, clampedC160_64, clampedC160_65, clampedC160_66, clampedC160_67, clampedC160_68, clampedC160_69, clampedC160_70, clampedC160_71, clampedC160_72, clampedC160_73, clampedC160_74, clampedC160_75, clampedC160_76, clampedC160_77, clampedC160_78, clampedC160_79, clampedC160_80, clampedC160_81, clampedC160_82, clampedC160_83, clampedC160_84, clampedC160_85, clampedC160_86, clampedC160_87, clampedC160_88, clampedC160_89, clampedC160_90, clampedC160_91, clampedC160_92, clampedC160_93, clampedC160_94, clampedC160_95, clampedC160_96, clampedC160_97, clampedC160_98, clampedC160_99, clampedC160_100,
    pmfUb160_1, pmfUb160_2, pmfUb160_3, pmfUb160_4, pmfUb160_5, pmfUb160_6, pmfUb160_7, pmfUb160_8, pmfUb160_9, pmfUb160_10, pmfUb160_11, pmfUb160_12, pmfUb160_13, pmfUb160_14, pmfUb160_15, pmfUb160_16, pmfUb160_17, pmfUb160_18, pmfUb160_19, pmfUb160_20, pmfUb160_21, pmfUb160_22, pmfUb160_23, pmfUb160_24, pmfUb160_25, pmfUb160_26, pmfUb160_27, pmfUb160_28, pmfUb160_29, pmfUb160_30, pmfUb160_31, pmfUb160_32, pmfUb160_33, pmfUb160_34, pmfUb160_35, pmfUb160_36, pmfUb160_37, pmfUb160_38, pmfUb160_39, pmfUb160_40, pmfUb160_41, pmfUb160_42, pmfUb160_43, pmfUb160_44, pmfUb160_45, pmfUb160_46, pmfUb160_47, pmfUb160_48, pmfUb160_49, pmfUb160_50, pmfUb160_51, pmfUb160_52, pmfUb160_53, pmfUb160_54, pmfUb160_55, pmfUb160_56, pmfUb160_57, pmfUb160_58, pmfUb160_59, pmfUb160_60, pmfUb160_61, pmfUb160_62, pmfUb160_63, pmfUb160_64, pmfUb160_65, pmfUb160_66, pmfUb160_67, pmfUb160_68, pmfUb160_69, pmfUb160_70, pmfUb160_71, pmfUb160_72, pmfUb160_73, pmfUb160_74, pmfUb160_75, pmfUb160_76, pmfUb160_77, pmfUb160_78, pmfUb160_79, pmfUb160_80, pmfUb160_81, pmfUb160_82, pmfUb160_83, pmfUb160_84, pmfUb160_85, pmfUb160_86, pmfUb160_87, pmfUb160_88, pmfUb160_89, pmfUb160_90, pmfUb160_91, pmfUb160_92, pmfUb160_93, pmfUb160_94, pmfUb160_95, pmfUb160_96, pmfUb160_97, pmfUb160_98, pmfUb160_99, pmfUb160_100]
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
