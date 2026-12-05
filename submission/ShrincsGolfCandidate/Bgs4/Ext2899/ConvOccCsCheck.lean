import ShrincsGolfCandidate.Bgs4.Ext2899.ConvOccCsD180s1
import Mathlib.Tactic.IntervalCases

/-! EXT-2: the `Vec12` evaluator reproduces the `Cs` literal table for `q = 1..100` (`D180`). -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc

theorem clampedC160_D180_eq (q : Nat) (h1 : 1 ≤ q) (h2 : q ≤ 100) :
    clampedC160 fuD180 q = CsD180 q := by
  interval_cases q
  exacts [clampedD180_1, clampedD180_2, clampedD180_3, clampedD180_4, clampedD180_5, clampedD180_6, clampedD180_7, clampedD180_8, clampedD180_9, clampedD180_10, clampedD180_11, clampedD180_12, clampedD180_13, clampedD180_14, clampedD180_15, clampedD180_16, clampedD180_17, clampedD180_18, clampedD180_19, clampedD180_20, clampedD180_21, clampedD180_22, clampedD180_23, clampedD180_24, clampedD180_25, clampedD180_26, clampedD180_27, clampedD180_28, clampedD180_29, clampedD180_30, clampedD180_31, clampedD180_32, clampedD180_33, clampedD180_34, clampedD180_35, clampedD180_36, clampedD180_37, clampedD180_38, clampedD180_39, clampedD180_40, clampedD180_41, clampedD180_42, clampedD180_43, clampedD180_44, clampedD180_45, clampedD180_46, clampedD180_47, clampedD180_48, clampedD180_49, clampedD180_50, clampedD180_51, clampedD180_52, clampedD180_53, clampedD180_54, clampedD180_55, clampedD180_56, clampedD180_57, clampedD180_58, clampedD180_59, clampedD180_60, clampedD180_61, clampedD180_62, clampedD180_63, clampedD180_64, clampedD180_65, clampedD180_66, clampedD180_67, clampedD180_68, clampedD180_69, clampedD180_70, clampedD180_71, clampedD180_72, clampedD180_73, clampedD180_74, clampedD180_75, clampedD180_76, clampedD180_77, clampedD180_78, clampedD180_79, clampedD180_80, clampedD180_81, clampedD180_82, clampedD180_83, clampedD180_84, clampedD180_85, clampedD180_86, clampedD180_87, clampedD180_88, clampedD180_89, clampedD180_90, clampedD180_91, clampedD180_92, clampedD180_93, clampedD180_94, clampedD180_95, clampedD180_96, clampedD180_97, clampedD180_98, clampedD180_99, clampedD180_100]

end ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc
