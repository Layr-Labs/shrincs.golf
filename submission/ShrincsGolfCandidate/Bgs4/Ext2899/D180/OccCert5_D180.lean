import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Fixed-point occupancy and load certificates. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem clampedC160_81 : clampedC160 81 = 235467807560125990469010 := by decide +kernel
theorem clampedC160_82 : clampedC160 82 = 290109190590440464592773 := by decide +kernel
theorem clampedC160_83 : clampedC160 83 = 356974943057908724043935 := by decide +kernel
theorem clampedC160_84 : clampedC160 84 = 438687995320672511256986 := by decide +kernel
theorem clampedC160_85 : clampedC160 85 = 538411298559354707677046 := by decide +kernel
theorem clampedC160_86 : clampedC160 86 = 659955654031383673173950 := by decide +kernel
theorem clampedC160_87 : clampedC160 87 = 807908971663825236574232 := by decide +kernel
theorem clampedC160_88 : clampedC160 88 = 987791381516516487798529 := by decide +kernel
theorem clampedC160_89 : clampedC160 89 = 1206241618225061141793607 := by decide +kernel
theorem clampedC160_90 : clampedC160 90 = 1471241348821621261954019 := by decide +kernel
theorem clampedC160_91 : clampedC160 91 = 1792385691939569953511657 := by decide +kernel
theorem clampedC160_92 : clampedC160 92 = 2181210179102943251974013 := by decide +kernel
theorem clampedC160_93 : clampedC160 93 = 2651586967381620084316232 := by decide +kernel
theorem clampedC160_94 : clampedC160 94 = 3220206403467595912869726 := by decide +kernel
theorem clampedC160_95 : clampedC160 95 = 3907164301700931320475590 := by decide +kernel
theorem clampedC160_96 : clampedC160 96 = 4736680860691927287584775 := by decide +kernel
theorem clampedC160_97 : clampedC160 97 = 5737984457643123003906531 := by decide +kernel
theorem clampedC160_98 : clampedC160 98 = 6946403256292410045191804 := by decide +kernel
theorem clampedC160_99 : clampedC160 99 = 8404720527576719521257176 := by decide +kernel
theorem clampedC160_100 : clampedC160 100 = 10164867062068449702490495 := by decide +kernel

theorem pmfUb160_81 : pmfUb160 81 = 3803 := by decide +kernel
theorem pmfUb160_82 : pmfUb160 82 = 457 := by decide +kernel
theorem pmfUb160_83 : pmfUb160 83 = 55 := by decide +kernel
theorem pmfUb160_84 : pmfUb160 84 = 7 := by decide +kernel
theorem pmfUb160_85 : pmfUb160 85 = 1 := by decide +kernel
theorem pmfUb160_86 : pmfUb160 86 = 1 := by decide +kernel
theorem pmfUb160_87 : pmfUb160 87 = 1 := by decide +kernel
theorem pmfUb160_88 : pmfUb160 88 = 1 := by decide +kernel
theorem pmfUb160_89 : pmfUb160 89 = 1 := by decide +kernel
theorem pmfUb160_90 : pmfUb160 90 = 1 := by decide +kernel
theorem pmfUb160_91 : pmfUb160 91 = 1 := by decide +kernel
theorem pmfUb160_92 : pmfUb160 92 = 1 := by decide +kernel
theorem pmfUb160_93 : pmfUb160 93 = 1 := by decide +kernel
theorem pmfUb160_94 : pmfUb160 94 = 1 := by decide +kernel
theorem pmfUb160_95 : pmfUb160 95 = 1 := by decide +kernel
theorem pmfUb160_96 : pmfUb160 96 = 1 := by decide +kernel
theorem pmfUb160_97 : pmfUb160 97 = 1 := by decide +kernel
theorem pmfUb160_98 : pmfUb160 98 = 1 := by decide +kernel
theorem pmfUb160_99 : pmfUb160 99 = 1 := by decide +kernel
theorem pmfUb160_100 : pmfUb160 100 = 1 := by decide +kernel

theorem clampedVec_block_5 :
    (List.range' 81 20).all (fun q => checkClampedVec q BGS_R) = true := by
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
