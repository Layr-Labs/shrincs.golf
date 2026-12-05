import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Fixed-point occupancy and load certificates. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem clampedC160_41 : clampedC160 41 = 24073223409078218011 := by decide +kernel
theorem clampedC160_42 : clampedC160 42 = 31455973243461929401 := by decide +kernel
theorem clampedC160_43 : clampedC160 43 = 40924550369062058946 := by decide +kernel
theorem clampedC160_44 : clampedC160 44 = 53027114934199769937 := by decide +kernel
theorem clampedC160_45 : clampedC160 45 = 68448552267129938485 := by decide +kernel
theorem clampedC160_46 : clampedC160 46 = 88043908414767657330 := by decide +kernel
theorem clampedC160_47 : clampedC160 47 = 112880126830394505774 := by decide +kernel
theorem clampedC160_48 : clampedC160 48 = 144288204081513914440 := by decide +kernel
theorem clampedC160_49 : clampedC160 49 = 183928422920658272812 := by decide +kernel
theorem clampedC160_50 : clampedC160 50 = 233871992618672632563 := by decide +kernel
theorem clampedC160_51 : clampedC160 51 = 296703257840091269428 := by decide +kernel
theorem clampedC160_52 : clampedC160 52 = 375647662777357578313 := by decide +kernel
theorem clampedC160_53 : clampedC160 53 = 474731917394938865582 := by decide +kernel
theorem clampedC160_54 : clampedC160 54 = 598984355564986812266 := by decide +kernel
theorem clampedC160_55 : clampedC160 55 = 754685357381036553733 := by decide +kernel
theorem clampedC160_56 : clampedC160 56 = 949679996891064311123 := by decide +kernel
theorem clampedC160_57 : clampedC160 57 = 1193767850527426345782 := by decide +kernel
theorem clampedC160_58 : clampedC160 58 = 1499188252961968098877 := by decide +kernel
theorem clampedC160_59 : clampedC160 59 = 1881223324310956337186 := by decide +kernel
theorem clampedC160_60 : clampedC160 60 = 2358945942608124611328 := by decide +kernel

theorem pmfUb160_41 : pmfUb160 41 = 122509977339033580166516722862172178 := by decide +kernel
theorem pmfUb160_42 : pmfUb160 42 = 28720287835080648627264854817183136 := by decide +kernel
theorem pmfUb160_43 : pmfUb160 43 = 6576380781070024943370842232059817 := by decide +kernel
theorem pmfUb160_44 : pmfUb160 44 = 1471637662797839263885010027485868 := by decide +kernel
theorem pmfUb160_45 : pmfUb160 45 = 321999353062464622316404735887281 := by decide +kernel
theorem pmfUb160_46 : pmfUb160 46 = 68922938705528124159835003425696 := by decide +kernel
theorem pmfUb160_47 : pmfUb160 47 = 14438848096974829280677646317791 := by decide +kernel
theorem pmfUb160_48 : pmfUb160 48 = 2961815005311390863754336116261 := by decide +kernel
theorem pmfUb160_49 : pmfUb160 49 = 595152781939649052307910650593 := by decide +kernel
theorem pmfUb160_50 : pmfUb160 50 = 117199317496535739700241297653 := by decide +kernel
theorem pmfUb160_51 : pmfUb160 51 = 22626715981260789300570342690 := by decide +kernel
theorem pmfUb160_52 : pmfUb160 52 = 4284348604166532156003192951 := by decide +kernel
theorem pmfUb160_53 : pmfUb160 53 = 795931238579337651811277034 := by decide +kernel
theorem pmfUb160_54 : pmfUb160 54 = 145127063986605614710532844 := by decide +kernel
theorem pmfUb160_55 : pmfUb160 55 = 25980789174341044220166637 := by decide +kernel
theorem pmfUb160_56 : pmfUb160 56 = 4568050860898406162681243 := by decide +kernel
theorem pmfUb160_57 : pmfUb160 57 = 789083012656475688405834 := by decide +kernel
theorem pmfUb160_58 : pmfUb160 58 = 133955737396813623181302 := by decide +kernel
theorem pmfUb160_59 : pmfUb160 59 = 22355064473038804433524 := by decide +kernel
theorem pmfUb160_60 : pmfUb160 60 = 3668523414402970207826 := by decide +kernel

theorem clampedVec_block_3 :
    (List.range' 41 20).all (fun q => checkClampedVec q BGS_R) = true := by
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
