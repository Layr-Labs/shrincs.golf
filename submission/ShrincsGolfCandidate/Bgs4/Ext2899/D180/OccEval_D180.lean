import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert1_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert2_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert3_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert4_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCert5_D180
-- Build-order edge only (memory): `OccLayer2899` (peak ~14 GiB) must never compile alongside this module.
import ShrincsGolfCandidate.Bgs4.Ext2899.OccLayer2899

/-! EXT-4 `D180` (`9L5-2883`): `evalBgsTotLit = 227900240042730` from the 100 per-load certificates (`INST = 112206020190`). -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc (fuD180 clampedC160)

theorem tailUb160_val : tailUb160 = 1 := by decide +kernel

private theorem yPow40_val : yPow 40 = 81120190246867006751251952385713750400651037 := by
  decide +kernel

set_option maxRecDepth 400000 in
theorem evalBgsTotLit_val : evalBgsTotLit = 227900240042730 := by
  rw [evalBgsTot160_eq_sum, tailUb160_val, Q_MAX]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    clampedC160_1, clampedC160_2, clampedC160_3, clampedC160_4, clampedC160_5, clampedC160_6, clampedC160_7, clampedC160_8, clampedC160_9, clampedC160_10, clampedC160_11, clampedC160_12, clampedC160_13, clampedC160_14, clampedC160_15, clampedC160_16, clampedC160_17, clampedC160_18, clampedC160_19, clampedC160_20, clampedC160_21, clampedC160_22, clampedC160_23, clampedC160_24, clampedC160_25, clampedC160_26, clampedC160_27, clampedC160_28, clampedC160_29, clampedC160_30, clampedC160_31, clampedC160_32, clampedC160_33, clampedC160_34, clampedC160_35, clampedC160_36, clampedC160_37, clampedC160_38, clampedC160_39, clampedC160_40, clampedC160_41, clampedC160_42, clampedC160_43, clampedC160_44, clampedC160_45, clampedC160_46, clampedC160_47, clampedC160_48, clampedC160_49, clampedC160_50, clampedC160_51, clampedC160_52, clampedC160_53, clampedC160_54, clampedC160_55, clampedC160_56, clampedC160_57, clampedC160_58, clampedC160_59, clampedC160_60, clampedC160_61, clampedC160_62, clampedC160_63, clampedC160_64, clampedC160_65, clampedC160_66, clampedC160_67, clampedC160_68, clampedC160_69, clampedC160_70, clampedC160_71, clampedC160_72, clampedC160_73, clampedC160_74, clampedC160_75, clampedC160_76, clampedC160_77, clampedC160_78, clampedC160_79, clampedC160_80, clampedC160_81, clampedC160_82, clampedC160_83, clampedC160_84, clampedC160_85, clampedC160_86, clampedC160_87, clampedC160_88, clampedC160_89, clampedC160_90, clampedC160_91, clampedC160_92, clampedC160_93, clampedC160_94, clampedC160_95, clampedC160_96, clampedC160_97, clampedC160_98, clampedC160_99, clampedC160_100,
    pmfUb160, yPow40_val]
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
