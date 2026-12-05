import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180

/-! EXT-4 `D180` per-load kernel certificates, part 1 (`q = 1..35`): `clampedC160 q` (Vec12,
  `u = 3`) and `pmfUb160 q` (`Bin(2^40, 1/111669149280)`), one `decide +kernel` per declaration.
  Values: `runs/designs.json` (= `wave_e_linear/tables/cq_*_m10_u3.pkl`, = `wel.eval_tot` terms). -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

theorem clampedC160_1 : clampedC160 1 = 965 := by decide +kernel
theorem clampedC160_2 : clampedC160 2 = 32255987 := by decide +kernel
theorem clampedC160_3 : clampedC160 3 = 588847824 := by decide +kernel
theorem clampedC160_4 : clampedC160 4 = 4980435577 := by decide +kernel
theorem clampedC160_5 : clampedC160 5 = 28122391062 := by decide +kernel
theorem clampedC160_6 : clampedC160 6 = 122587136159 := by decide +kernel
theorem clampedC160_7 : clampedC160 7 = 444951071950 := by decide +kernel
theorem clampedC160_8 : clampedC160 8 = 1407167122678 := by decide +kernel
theorem clampedC160_9 : clampedC160 9 = 3994167399437 := by decide +kernel
theorem clampedC160_10 : clampedC160 10 = 10387475992818 := by decide +kernel
theorem clampedC160_11 : clampedC160 11 = 25125275570290 := by decide +kernel
theorem clampedC160_12 : clampedC160 12 = 57165465880464 := by decide +kernel
theorem clampedC160_13 : clampedC160 13 = 123417335876035 := by decide +kernel
theorem clampedC160_14 : clampedC160 14 = 254592418701886 := by decide +kernel
theorem clampedC160_15 : clampedC160 15 = 504625615880196 := by decide +kernel
theorem clampedC160_16 : clampedC160 16 = 965472555030913 := by decide +kernel
theorem clampedC160_17 : clampedC160 17 = 1789849815861678 := by decide +kernel
theorem clampedC160_18 : clampedC160 18 = 3225520927870251 := by decide +kernel
theorem clampedC160_19 : clampedC160 19 = 5666140292267415 := by decide +kernel
theorem clampedC160_20 : clampedC160 20 = 9725588799508595 := by decide +kernel
theorem clampedC160_21 : clampedC160 21 = 16345372233348796 := by decide +kernel
theorem clampedC160_22 : clampedC160 22 = 26948306053776369 := by decide +kernel
theorem clampedC160_23 : clampedC160 23 = 43656819152959728 := by decide +kernel
theorem clampedC160_24 : clampedC160 24 = 69601420499268990 := by decide +kernel
theorem clampedC160_25 : clampedC160 25 = 109355119780394660 := by decide +kernel
theorem clampedC160_26 : clampedC160 26 = 169544204769555062 := by decide +kernel
theorem clampedC160_27 : clampedC160 27 = 259706611938413545 := by decide +kernel
theorem clampedC160_28 : clampedC160 28 = 393498733253680179 := by decide +kernel
theorem clampedC160_29 : clampedC160 29 = 590393317907182035 := by decide +kernel
theorem clampedC160_30 : clampedC160 30 = 878069699726613458 := by decide +kernel
theorem clampedC160_31 : clampedC160 31 = 1295778817561846111 := by decide +kernel
theorem clampedC160_32 : clampedC160 32 = 1899076942664751399 := by decide +kernel
theorem clampedC160_33 : clampedC160 33 = 2766473160877221506 := by decide +kernel
theorem clampedC160_34 : clampedC160 34 = 4008738191181500507 := by decide +kernel
theorem clampedC160_35 : clampedC160 35 = 5781890310689924415 := by decide +kernel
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

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
