import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Fixed-point occupancy and load certificates. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem clampedC160_1 : clampedC160 1 = 936198 := by decide +kernel
theorem clampedC160_2 : clampedC160 2 = 1408487609 := by decide +kernel
theorem clampedC160_3 : clampedC160 3 = 14628732990 := by decide +kernel
theorem clampedC160_4 : clampedC160 4 = 82270445978 := by decide +kernel
theorem clampedC160_5 : clampedC160 5 = 337122779094 := by decide +kernel
theorem clampedC160_6 : clampedC160 6 = 1129207964011 := by decide +kernel
theorem clampedC160_7 : clampedC160 7 = 3279932861608 := by decide +kernel
theorem clampedC160_8 : clampedC160 8 = 8556893034788 := by decide +kernel
theorem clampedC160_9 : clampedC160 9 = 20514532864757 := by decide +kernel
theorem clampedC160_10 : clampedC160 10 = 45919080733307 := by decide +kernel
theorem clampedC160_11 : clampedC160 11 = 97077769032618 := by decide +kernel
theorem clampedC160_12 : clampedC160 12 = 195530738169979 := by decide +kernel
theorem clampedC160_13 : clampedC160 13 = 377749531844019 := by decide +kernel
theorem clampedC160_14 : clampedC160 14 = 703731253425375 := by decide +kernel
theorem clampedC160_15 : clampedC160 15 = 1269697381745112 := by decide +kernel
theorem clampedC160_16 : clampedC160 16 = 2226519033647545 := by decide +kernel
theorem clampedC160_17 : clampedC160 17 = 3806017653076820 := by decide +kernel
theorem clampedC160_18 : clampedC160 18 = 6357957230981154 := by decide +kernel
theorem clampedC160_19 : clampedC160 19 = 10401381366607589 := by decide +kernel
theorem clampedC160_20 : clampedC160 20 = 16694991308432418 := by decide +kernel

theorem pmfUb160_1 : pmfUb160 1 = 761966057823578550893277531875016140875272549 := by decide +kernel
theorem pmfUb160_2 : pmfUb160 2 = 3751217529447122458569879967678600740816003870 := by decide +kernel
theorem pmfUb160_3 : pmfUb160 3 = 12311688347750035779576553403607345390495918754 := by decide +kernel
theorem pmfUb160_4 : pmfUb160 4 = 30305694507630524516329913127080252019366729335 := by decide +kernel
theorem pmfUb160_5 : pmfUb160 5 = 59678906330189632828884618937147331223376111859 := by decide +kernel
theorem pmfUb160_6 : pmfUb160 6 = 97934615881920509570212273546171335216702933561 := by decide +kernel
theorem pmfUb160_7 : pmfUb160 7 = 137754185491175233088797045875201520625693297414 := by decide +kernel
theorem pmfUb160_8 : pmfUb160 8 = 169543613545333117457015744446888178678754931496 := by decide +kernel
theorem pmfUb160_9 : pmfUb160 9 = 185483612092663866840990963851946992574059478907 := by decide +kernel
theorem pmfUb160_10 : pmfUb160 10 = 182630018742454331488555447639966983142733575338 := by decide +kernel
theorem pmfUb160_11 : pmfUb160 11 = 163473024379917988165326736483018063365168207004 := by decide +kernel
theorem pmfUb160_12 : pmfUb160 12 = 134131712812608301298768524901671793926606384900 := by decide +kernel
theorem pmfUb160_13 : pmfUb160 13 = 101590883456370385370781495570556486568220611816 := by decide +kernel
theorem pmfUb160_14 : pmfUb160 14 = 71448533686671239184839365620784288089910705578 := by decide +kernel
theorem pmfUb160_15 : pmfUb160 15 = 46899550492539137937318434576240388252585337242 := by decide +kernel
theorem pmfUb160_16 : pmfUb160 16 = 28861261949337578879443817412104253797886997105 := by decide +kernel
theorem pmfUb160_17 : pmfUb160 17 = 16716025082852553405035066340712662484956502087 := by decide +kernel
theorem pmfUb160_18 : pmfUb160 18 = 9143808626474826462395774111694871149037357475 := by decide +kernel
theorem pmfUb160_19 : pmfUb160 19 = 4738491937487313976856309542046781017057270737 := by decide +kernel
theorem pmfUb160_20 : pmfUb160 20 = 2332796039474218042880017029842988363904242478 := by decide +kernel

theorem clampedVec_block_1 :
    (List.range' 1 20).all (fun q => checkClampedVec q BGS_R) = true := by
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
