import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Fixed-point occupancy and load certificates. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem clampedC160_61 : clampedC160 61 = 2956145647272767265657 := by decide +kernel
theorem clampedC160_62 : clampedC160 62 = 3702472407795005837475 := by decide +kernel
theorem clampedC160_63 : clampedC160 63 = 4634846482447050718015 := by decide +kernel
theorem clampedC160_64 : clampedC160 64 = 5799192466104456373333 := by decide +kernel
theorem clampedC160_65 : clampedC160 65 = 7252567368885790922220 := by decide +kernel
theorem clampedC160_66 : clampedC160 66 = 9065766514396444474598 := by decide +kernel
theorem clampedC160_67 : clampedC160 67 = 11326507595695099313061 := by decide +kernel
theorem clampedC160_68 : clampedC160 68 = 14143312850790836917918 := by decide +kernel
theorem clampedC160_69 : clampedC160 69 = 17650232579457696639927 := by decide +kernel
theorem clampedC160_70 : clampedC160 70 = 22012580790401532243185 := by decide +kernel
theorem clampedC160_71 : clampedC160 71 = 27433886446210423565950 := by decide +kernel
theorem clampedC160_72 : clampedC160 72 = 34164302529553330239234 := by decide +kernel
theorem clampedC160_73 : clampedC160 73 = 42510761153996619192494 := by decide +kernel
theorem clampedC160_74 : clampedC160 74 = 52849217599151867180109 := by decide +kernel
theorem clampedC160_75 : clampedC160 75 = 65639391180212827612147 := by decide +kernel
theorem clampedC160_76 : clampedC160 76 = 81442488362996228630108 := by decide +kernel
theorem clampedC160_77 : clampedC160 77 = 100942486077354966711785 := by decide +kernel
theorem clampedC160_78 : clampedC160 78 = 124971663927521785045231 := by decide +kernel
theorem clampedC160_79 : clampedC160 79 = 154541206857684701767758 := by decide +kernel
theorem clampedC160_80 : clampedC160 80 = 190877859659519084262113 := by decide +kernel

theorem pmfUb160_61 : pmfUb160 61 = 592145017398579436039 := by decide +kernel
theorem pmfUb160_62 : pmfUb160 62 = 94037918746964836714 := by decide +kernel
theorem pmfUb160_63 : pmfUb160 63 = 14697012997020834589 := by decide +kernel
theorem pmfUb160_64 : pmfUb160 64 = 2261078931062013361 := by decide +kernel
theorem pmfUb160_65 : pmfUb160 65 = 342506632256444867 := by decide +kernel
theorem pmfUb160_66 : pmfUb160 66 = 51096560713913087 := by decide +kernel
theorem pmfUb160_67 : pmfUb160 67 = 7509023875779774 := by decide +kernel
theorem pmfUb160_68 : pmfUb160 68 = 1087279479286199 := by decide +kernel
theorem pmfUb160_69 : pmfUb160 69 = 155152479228914 := by decide +kernel
theorem pmfUb160_70 : pmfUb160 70 = 21823645511496 := by decide +kernel
theorem pmfUb160_71 : pmfUb160 71 = 3026464394261 := by decide +kernel
theorem pmfUb160_72 : pmfUb160 72 = 413875474265 := by decide +kernel
theorem pmfUb160_73 : pmfUb160 73 = 55823035726 := by decide +kernel
theorem pmfUb160_74 : pmfUb160 74 = 7427597297 := by decide +kernel
theorem pmfUb160_75 : pmfUb160 75 = 975110213 := by decide +kernel
theorem pmfUb160_76 : pmfUb160 76 = 126330069 := by decide +kernel
theorem pmfUb160_77 : pmfUb160 77 = 16154095 := by decide +kernel
theorem pmfUb160_78 : pmfUb160 78 = 2039176 := by decide +kernel
theorem pmfUb160_79 : pmfUb160 79 = 254153 := by decide +kernel
theorem pmfUb160_80 : pmfUb160 80 = 31281 := by decide +kernel

theorem clampedVec_block_4 :
    (List.range' 61 20).all (fun q => checkClampedVec q BGS_R) = true := by
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
