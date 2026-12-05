import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! Fixed-point occupancy and load certificates. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem clampedC160_21 : clampedC160 21 = 26332551449789977 := by decide +kernel
theorem clampedC160_22 : clampedC160 22 = 40870896063862150 := by decide +kernel
theorem clampedC160_23 : clampedC160 23 = 62500053995698487 := by decide +kernel
theorem clampedC160_24 : clampedC160 24 = 94267376575079367 := by decide +kernel
theorem clampedC160_25 : clampedC160 25 = 140370432408364730 := by decide +kernel
theorem clampedC160_26 : clampedC160 26 = 206536923372746715 := by decide +kernel
theorem clampedC160_27 : clampedC160 27 = 300514105027426296 := by decide +kernel
theorem clampedC160_28 : clampedC160 28 = 432695318472551224 := by decide +kernel
theorem clampedC160_29 : clampedC160 29 = 616917456535746555 := by decide +kernel
theorem clampedC160_30 : clampedC160 30 = 871470745396398766 := by decide +kernel
theorem clampedC160_31 : clampedC160 31 = 1220371443833820984 := by decide +kernel
theorem clampedC160_32 : clampedC160 32 = 1694959358745918542 := by decide +kernel
theorem clampedC160_33 : clampedC160 33 = 2335895980319044101 := by decide +kernel
theorem clampedC160_34 : clampedC160 34 = 3195656242506500595 := by decide +kernel
theorem clampedC160_35 : clampedC160 35 = 4341628305384753922 := by decide +kernel
theorem clampedC160_36 : clampedC160 36 = 5859962485167942719 := by decide +kernel
theorem clampedC160_37 : clampedC160 37 = 7860344003609955566 := by decide +kernel
theorem clampedC160_38 : clampedC160 38 = 10481906484470082066 := by decide +kernel
theorem clampedC160_39 : clampedC160 39 = 13900556503327956314 := by decide +kernel
theorem clampedC160_40 : clampedC160 40 = 18338047056448786103 := by decide +kernel

theorem pmfUb160_21 : pmfUb160 21 = 1093765180101603294165603936998447610553170837 := by decide +kernel
theorem pmfUb160_22 : pmfUb160 22 = 489517285230093792631331314299857534222019727 := by decide +kernel
theorem pmfUb160_23 : pmfUb160 23 = 209559239944592452692854830794675117362100458 := by decide +kernel
theorem pmfUb160_24 : pmfUb160 24 = 85973021836774591719076928243844075801659337 := by decide +kernel
theorem pmfUb160_25 : pmfUb160 25 = 33860144111387154760788829519620629664461005 := by decide +kernel
theorem pmfUb160_26 : pmfUb160 26 = 12822776516101013973731179523991709854550141 := by decide +kernel
theorem pmfUb160_27 : pmfUb160 27 = 4676112251253573064736519923792221835918743 := by decide +kernel
theorem pmfUb160_28 : pmfUb160 28 = 1644347171416377471658283306343421197502910 := by decide +kernel
theorem pmfUb160_29 : pmfUb160 29 = 558292940921132555270826421513023981000719 := by decide +kernel
theorem pmfUb160_30 : pmfUb160 30 = 183234606935281351114259778952370498290112 := by decide +kernel
theorem pmfUb160_31 : pmfUb160 31 = 58198585050370009780763647686938089710818 := by decide +kernel
theorem pmfUb160_32 : pmfUb160 32 = 17907257005445478349094892040155569326261 := by decide +kernel
theorem pmfUb160_33 : pmfUb160 33 = 5342957821110472898252309312002038664745 := by decide +kernel
theorem pmfUb160_34 : pmfUb160 34 = 1547281908723949532203316638170594920963 := by decide +kernel
theorem pmfUb160_35 : pmfUb160 35 = 435279307815913434058969968006639505814 := by decide +kernel
theorem pmfUb160_36 : pmfUb160 36 = 119050751300199154771645966268740577134 := by decide +kernel
theorem pmfUb160_37 : pmfUb160 37 = 31680865329167931529339903792569862173 := by decide +kernel
theorem pmfUb160_38 : pmfUb160 38 = 8208807241450249110816087631208820627 := by decide +kernel
theorem pmfUb160_39 : pmfUb160 39 = 2072440494732358002585698592182979596 := by decide +kernel
theorem pmfUb160_40 : pmfUb160 40 = 510139200608334586236698081586452516 := by decide +kernel

theorem clampedVec_block_2 :
    (List.range' 21 20).all (fun q => checkClampedVec q BGS_R) = true := by
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
