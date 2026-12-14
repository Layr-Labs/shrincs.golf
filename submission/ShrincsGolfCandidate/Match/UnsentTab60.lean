import ShrincsGolfCandidate.Match.UnsentTab60D
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000
def keyTop13hl := Hull.fork 97 keyTop13hll keyTop13hlr
theorem keyTop13hl_ok : keyTop13hl.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hll_ok, keyTop13hlr_ok⟩

def keyTop13hrl : Hull :=
  (.fork 117 (.ray 18492070208854190773 14608298420695 252480538955744)
    (.fork 124 (.ray 18494122398829880804 13519906037584 230709717293471)
    (.ray 18495018322768926037 13078638869241 203715498884977)))
theorem keyTop13hrl_ok : keyTop13hrl.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hrr : Hull :=
  (.fork 143 (.ray 18495927908853283674 12651773924797 190169250580710)
    (.fork 153 (.ray 18496847600278130172 12238841139702 208624378401527)
    (.ray 18497816820302525423 11839385791528 210295639015278)))
theorem keyTop13hrr_ok : keyTop13hrr.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hr := Hull.fork 132 keyTop13hrl keyTop13hrr
theorem keyTop13hr_ok : keyTop13hr.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hrl_ok, keyTop13hrr_ok⟩

def keyTop13h := Hull.fork 114 keyTop13hl keyTop13hr
theorem keyTop13h_ok : keyTop13h.valid 4 keyTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop13hl_ok, keyTop13hr_ok⟩

def keyTop13face := curve 4 80 keyTop13f keyTop13h

def keyTop13 := row keyTop13face 158
theorem keyTop13cdf1 : segment (cdf 4 keyTop13g) keyTop13f 32 1 = true := by decide +kernel
theorem keyTop13cdf33 : segment (cdf 4 keyTop13g) keyTop13f 32 33 = true := by decide +kernel
theorem keyTop13cdf65 : segment (cdf 4 keyTop13g) keyTop13f 16 65 = true := by decide +kernel

def keyTop14g := grid Nat.mul 18447261662779191468 158 keyTop13 keyTop13

def keyTop14f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 288101335210080438252546663 + x*(0 + x*(788004014525350488787460750 + x*(0 + x*(129713022110745088976580398 + x*(0 + x*(2352842386342241844808076 + x*(0 + x*(6426427222866177293731 + x*(0 + x*(1618573252709543348))))))))))
  let v := 0 + x*(686416580962568540120278146 + x*(0 + x*(251625378998234237058034947 + x*(0 + x*(13003681492398375270948290 + x*(0 + x*(135934254866058490393036 + x*(0 + x*(154579598417288778845)))))))))
  S + 2524111399174 + (a - v) / d

def keyTop14f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 669234156881029613108065387568962 + x*(159884611899103923866908185817585 + x*(15896020891223182980109203810082 + x*(857465381521475578225581051356 + x*(27409965193122567261419622161 + x*(530196921640206158868676673 + x*(8014192591992480612513456 + x*(9422672785115553966216 + x*(783880648540451956147 + x*(0 + x*(11796830436360231))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3790446548123155848)))))))))
  S + 601193238377 + (a - v) / d

def keyTop14f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1094208656351966313043701958333934 + x*(249456611945548995750088057052554 + x*(23599998275268962617160623816880 + x*(1186264802584755110521371874901 + x*(39770524945934169732523580141 + x*(401296073625240753454991489 + x*(22418857503682037684841142 + x*(0 + x*(0 + x*(133458106438120090527)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(256887640222408606026494 + x*(62939086292478887141 + x*(0 + x*(1486608292765733809))))))))))
  S + 2861688474166 + (a - v) / d

def keyTop14f (x : ℕ) := cond (Nat.ble x 20) (keyTop14f0 (x-0)) (cond (Nat.ble x 120) (keyTop14f1 (x-20)) (keyTop14f2 (x-120)))

def keyTop14h : Hull :=
  (.fork 175 (.ray 18576255671346192608 12575234639585 314520406987074)
    (.fork 200 (.ray 18577760679713953378 12300101080905 340784208127479)
    (.ray 18580277876032820278 11898646310493 372404112829141)))
theorem keyTop14h_ok : keyTop14h.valid 5 keyTop14g = true := by decide +kernel

def keyTop14face := curve 5 160 keyTop14f keyTop14h

def keyTop14 := row keyTop14face 208
theorem keyTop14cdf1 : segment (cdf 5 keyTop14g) keyTop14f 32 1 = true := by decide +kernel
theorem keyTop14cdf33 : segment (cdf 5 keyTop14g) keyTop14f 32 33 = true := by decide +kernel
theorem keyTop14cdf65 : segment (cdf 5 keyTop14g) keyTop14f 32 65 = true := by decide +kernel
theorem keyTop14cdf97 : segment (cdf 5 keyTop14g) keyTop14f 32 97 = true := by decide +kernel
theorem keyTop14cdf129 : segment (cdf 5 keyTop14g) keyTop14f 32 129 = true := by decide +kernel

def keyTop15g := grid Nat.mul 18447261662779191468 208 keyTop14 keyTop14

def keyTop15f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 579366439094594044310716083 + x*(0 + x*(1687709395448286966941579995 + x*(0 + x*(284632563470974888286612024 + x*(0 + x*(5007429851913557952501449 + x*(0 + x*(14374082761286389515352 + x*(0 + x*(3864762641175615534))))))))))
  let v := 0 + x*(1334301647980197929860288391 + x*(0 + x*(436623204667314335474443906 + x*(0 + x*(24090118530271991052926801 + x*(0 + x*(294338204085145446835973 + x*(0 + x*(358406042490953505820)))))))))
  S + 5279300327658 + (a - v) / d

def keyTop15f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1595023926867968905041029908880810 + x*(373557527591432077704674869630043 + x*(36313508257927883629220097902062 + x*(1905117981502895820113359747159 + x*(60406197223123174550522163682 + x*(1115137433409386921674801323 + x*(15094964522001244955354393 + x*(63396227767170561140420 + x*(792888561725024585773 + x*(0 + x*(9151459466332924))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2431923717734092012)))))))))
  S + 772857997125 + (a - v) / d

def keyTop15f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2227170164000062068531548959154731 + x*(506126102243050980520648033438501 + x*(47570267747139468016710123000576 + x*(2408202967501875811765005018088 + x*(73327982326002560858722018937 + x*(1389069139499956497498278992 + x*(6325329253166048652821686 + x*(830835778004765421710623 + x*(0 + x*(538369720775477099229)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(27436623516517525279428 + x*(0 + x*(3987876253692284405))))))))))
  S + 3918096107926 + (a - v) / d

def keyTop15f (x : ℕ) := cond (Nat.ble x 20) (keyTop15f0 (x-0)) (cond (Nat.ble x 120) (keyTop15f1 (x-20)) (keyTop15f2 (x-120)))

def keyTop15hlll : Hull :=
  (.fork 171 (.ray 18750565317494507077 15296743764012 365750309503983)
    (.ray 18754160913720794023 14634711258464 374901610467343))
theorem keyTop15hlll_ok : keyTop15hlll.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hllr : Hull :=
  (.fork 196 (.ray 18757825535446990876 14001331062529 408861575948448)
    (.fork 207 (.ray 18760632764853306285 13544350984870 440698663869063)
    (.ray 18764545789369206486 12958160828529 399623335487882)))
theorem keyTop15hllr_ok : keyTop15hllr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hll := Hull.fork 183 keyTop15hlll keyTop15hllr
theorem keyTop15hll_ok : keyTop15hll.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hlll_ok, keyTop15hllr_ok⟩

def keyTop15hlrl : Hull :=
  (.fork 236 (.ray 18768573518758411440 12397340577307 333023340371396)
    (.fork 249 (.ray 18771633268538084010 11992712072025 306569836683523)
    (.ray 18774735239495007887 11601289965831 294631607086127)))
theorem keyTop15hlrl_ok : keyTop15hlrl.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hlrr : Hull :=
  (.fork 276 (.ray 18777881160505251599 11222643223899 298531035575591)
    (.fork 291 (.ray 18781088757227725253 10856354879663 303432282536484)
    (.ray 18784355949908632179 10502021575647 313209122597396)))
theorem keyTop15hlrr_ok : keyTop15hlrr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hlr := Hull.fork 262 keyTop15hlrl keyTop15hlrr
theorem keyTop15hlr_ok : keyTop15hlr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hlrl_ok, keyTop15hlrr_ok⟩

def keyTop15hl := Hull.fork 221 keyTop15hll keyTop15hlr
theorem keyTop15hl_ok : keyTop15hl.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hll_ok, keyTop15hlr_ok⟩

def keyTop15hrll : Hull :=
  (.fork 324 (.ray 18787667578740573923 10159253119292 346263216296320)
    (.ray 18791085535039520238 9827672053271 342033490006568))
theorem keyTop15hrll_ok : keyTop15hrll.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrlr : Hull :=
  (.fork 359 (.ray 18794607191070285653 9506913239837 296938714783955)
    (.fork 378 (.ray 18798177124553214963 9196623458727 268669233390917)
    (.ray 18801807992638640172 8896461018199 249291084020828)))
theorem keyTop15hrlr_ok : keyTop15hrlr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrl := Hull.fork 341 keyTop15hrll keyTop15hrlr
theorem keyTop15hrl_ok : keyTop15hrl.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrll_ok, keyTop15hrlr_ok⟩

def keyTop15hrrl : Hull :=
  (.fork 421 (.ray 18805498318948325178 8606095378758 244868381544109)
    (.fork 445 (.ray 18809244272402424138 8325206789169 266524005056850)
    (.ray 18813079102026797934 8053485934341 289803796290131)))
theorem keyTop15hrrl_ok : keyTop15hrrl.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrrr : Hull :=
  (.fork 499 (.ray 18817047434634916732 7790633594712 277476697834295)
    (.fork 530 (.ray 18821144947190213850 7536360316748 233212324874228)
    (.ray 18825322273208299304 7290386094194 224896213612787)))
theorem keyTop15hrrr_ok : keyTop15hrrr.valid 5 keyTop15g = true := by decide +kernel

def keyTop15hrr := Hull.fork 472 keyTop15hrrl keyTop15hrrr
theorem keyTop15hrr_ok : keyTop15hrr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrrl_ok, keyTop15hrrr_ok⟩

def keyTop15hr := Hull.fork 399 keyTop15hrl keyTop15hrr
theorem keyTop15hr_ok : keyTop15hr.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hrl_ok, keyTop15hrr_ok⟩

def keyTop15h := Hull.fork 307 keyTop15hl keyTop15hr
theorem keyTop15h_ok : keyTop15h.valid 5 keyTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop15hl_ok, keyTop15hr_ok⟩

def keyTop15face := curve 5 160 keyTop15f keyTop15h

def keyTop15 := row keyTop15face 546
theorem keyTop15cdf1 : segment (cdf 5 keyTop15g) keyTop15f 32 1 = true := by decide +kernel
theorem keyTop15cdf33 : segment (cdf 5 keyTop15g) keyTop15f 32 33 = true := by decide +kernel
theorem keyTop15cdf65 : segment (cdf 5 keyTop15g) keyTop15f 32 65 = true := by decide +kernel
theorem keyTop15cdf97 : segment (cdf 5 keyTop15g) keyTop15f 32 97 = true := by decide +kernel
theorem keyTop15cdf129 : segment (cdf 5 keyTop15g) keyTop15f 32 129 = true := by decide +kernel

def keyTop16g := grid Nat.mul 18447261662779191468 546 keyTop12 keyTop15

def keyTop16f (_ : ℕ) := 19118585602327382361

def keyTop16hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 19136063584948021888 196939805164725 5744846320582672)
    (.ray 19149031571580709661 141326060105724 5973844981103494))
    (.fork 6 (.ray 19169984089271750950 93860970616775 6217219109378503)
    (.ray 19185284309522608175 72777938169917 6625247215935690)))
theorem keyTop16hlll_ok : keyTop16hlll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllrl : Hull :=
  (.fork 13 (.ray 19210875004322547724 52807086131051 2816223080838986)
    (.ray 19230870241722933843 40945569006211 1750931440659429))
theorem keyTop16hllrl_ok : keyTop16hllrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllrr : Hull :=
  (.fork 25 (.ray 19250369902392792466 32458543969035 1401370869190737)
    (.fork 33 (.ray 19270509207517138503 26016859176096 1446934726470648)
    (.ray 19287977934332978595 21796940152808 1660139291602461)))
theorem keyTop16hllrr_ok : keyTop16hllrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hllr := Hull.fork 18 keyTop16hllrl keyTop16hllrr
theorem keyTop16hllr_ok : keyTop16hllr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hllrl_ok, keyTop16hllrr_ok⟩

def keyTop16hll := Hull.fork 9 keyTop16hlll keyTop16hllr
theorem keyTop16hll_ok : keyTop16hll.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlll_ok, keyTop16hllr_ok⟩

def keyTop16hlrl : Hull :=
  (.fork 70 (.fork 55 (.ray 19306921020388948943 18261489475318 1888428834401879)
    (.ray 19328435141209165283 15299486786643 972755576021948))
    (.fork 88 (.ray 19349442383034210294 12960484494857 685317971639727)
    (.ray 19370255467623896647 11101184463578 722705622532985)))
theorem keyTop16hlrl_ok : keyTop16hlrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrrl : Hull :=
  (.fork 141 (.ray 19391131989339669270 9614376163872 881992368964922)
    (.ray 19411302122970375635 8512954604784 578855186741860))
theorem keyTop16hlrrl_ok : keyTop16hlrrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrrr : Hull :=
  (.fork 193 (.ray 19423420927581260061 7966325859986 691164010815516)
    (.fork 210 (.ray 19451697384666198970 6823483559104 617404481883932)
    (.ray 19465474159948159127 6315099398394 483035276657448)))
theorem keyTop16hlrrr_ok : keyTop16hlrrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hlrr := Hull.fork 175 keyTop16hlrrl keyTop16hlrrr
theorem keyTop16hlrr_ok : keyTop16hlrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlrrl_ok, keyTop16hlrrr_ok⟩

def keyTop16hlr := Hull.fork 111 keyTop16hlrl keyTop16hlrr
theorem keyTop16hlr_ok : keyTop16hlr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hlrl_ok, keyTop16hlrr_ok⟩

def keyTop16hl := Hull.fork 43 keyTop16hll keyTop16hlr
theorem keyTop16hl_ok : keyTop16hl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hll_ok, keyTop16hlr_ok⟩

def keyTop16hrll : Hull :=
  (.fork 297 (.fork 268 (.ray 19477869423546332260 5909598016362 465017981107363)
    (.ray 19490708182976150005 5530134446319 526526319420341))
    (.fork 329 (.ray 19504058309853340266 5175036763869 585949437682130)
    (.ray 19518058224732661915 4842740401226 506695462995923)))
theorem keyTop16hrll_ok : keyTop16hrll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlrl : Hull :=
  (.fork 403 (.ray 19532594263531143613 4531781253691 391034338905009)
    (.ray 19547582325573466370 4240789228782 361055329892656))
theorem keyTop16hrlrl_ok : keyTop16hrlrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlrr : Hull :=
  (.fork 487 (.ray 19560515491212207593 4012621041025 337016941995490)
    (.fork 532 (.ray 19573817869955832267 3796729040340 375819440139885)
    (.ray 19587577843579058232 3592452728125 416556310603895)))
theorem keyTop16hrlrr_ok : keyTop16hrlrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrlr := Hull.fork 446 keyTop16hrlrl keyTop16hrlrr
theorem keyTop16hrlr_ok : keyTop16hrlr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrlrl_ok, keyTop16hrlrr_ok⟩

def keyTop16hrl := Hull.fork 364 keyTop16hrll keyTop16hrlr
theorem keyTop16hrl_ok : keyTop16hrl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrll_ok, keyTop16hrlr_ok⟩

def keyTop16hrrll : Hull :=
  (.fork 634 (.ray 19601885012415349168 3399167142740 388081448199735)
    (.ray 19616713682997985977 3216280947506 316511007188594))
theorem keyTop16hrrll_ok : keyTop16hrrll.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrlr : Hull :=
  (.fork 758 (.ray 19632028085897115605 3043234621570 269630443832215)
    (.fork 829 (.ray 19647834922821893983 2879498748113 271808948227044)
    (.ray 19664184934735767339 2724572394653 307946025899771)))
theorem keyTop16hrrlr_ok : keyTop16hrrlr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrl := Hull.fork 693 keyTop16hrrll keyTop16hrrlr
theorem keyTop16hrrl_ok : keyTop16hrrl.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrll_ok, keyTop16hrrlr_ok⟩

def keyTop16hrrrl : Hull :=
  (.fork 993 (.ray 19681127022025375570 2577981580500 347921061567569)
    (.ray 19698796577924368123 2439277826656 271329188972294))
theorem keyTop16hrrrl_ok : keyTop16hrrrl.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrrr : Hull :=
  (.fork 1229 (.ray 19717073342268116586 2308036783747 228623067794867)
    (.fork 1424 (.ray 19747656979521205510 2112579488307 266977825905661)
    (.ray 19780279183692018342 1933674595588 230113682806255)))
theorem keyTop16hrrrr_ok : keyTop16hrrrr.valid 7 keyTop16g = true := by decide +kernel

def keyTop16hrrr := Hull.fork 1086 keyTop16hrrrl keyTop16hrrrr
theorem keyTop16hrrr_ok : keyTop16hrrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrrl_ok, keyTop16hrrrr_ok⟩

def keyTop16hrr := Hull.fork 907 keyTop16hrrl keyTop16hrrr
theorem keyTop16hrr_ok : keyTop16hrr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrrl_ok, keyTop16hrrr_ok⟩

def keyTop16hr := Hull.fork 581 keyTop16hrl keyTop16hrr
theorem keyTop16hr_ok : keyTop16hr.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hrl_ok, keyTop16hrr_ok⟩

def keyTop16h := Hull.fork 240 keyTop16hl keyTop16hr
theorem keyTop16h_ok : keyTop16h.valid 7 keyTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop16hl_ok, keyTop16hr_ok⟩

def keyTop16face := curve 7 1 keyTop16f keyTop16h

def keyTop16 := row keyTop16face 1501
theorem keyTop16cdf1 : segment (cdf 7 keyTop16g) keyTop16f 1 1 = true := by decide +kernel

def keyTop17g := grid Nat.mul 18447261662779191468 546 keyTop15 keyTop15

def keyTop17f (_ : ℕ) := 18922007367954012303

def keyTop17hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18937270582589382206 180050127610006 5307845359742668)
    (.ray 18949275764344178475 129205851175549 5388961623627789))
    (.fork 6 (.ray 18968340172302537884 85811396649926 5798425708931884)
    (.ray 18982437067026800446 66536457897511 6221445416020722)))
theorem keyTop17hlll_ok : keyTop17hlll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllrl : Hull :=
  (.fork 13 (.ray 19005575770343393223 48815286435177 2488158979455702)
    (.ray 19024911378939110330 37434052087470 1484875995894968))
theorem keyTop17hllrl_ok : keyTop17hllrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllrr : Hull :=
  (.fork 25 (.ray 19041194580896875634 30338659003288 1326326358439206)
    (.fork 34 (.ray 19059959170734350977 24317684109094 1356310240049826)
    (.ray 19078461757279038941 19927621298997 1568284718298198)))
theorem keyTop17hllrr_ok : keyTop17hllrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hllr := Hull.fork 18 keyTop17hllrl keyTop17hllrr
theorem keyTop17hllr_ok : keyTop17hllr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hllrl_ok, keyTop17hllrr_ok⟩

def keyTop17hll := Hull.fork 9 keyTop17hlll keyTop17hllr
theorem keyTop17hll_ok : keyTop17hll.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlll_ok, keyTop17hllr_ok⟩

def keyTop17hlrl : Hull :=
  (.fork 74 (.fork 58 (.ray 19097917761912690351 16511723920137 1514360100403568)
    (.ray 19118270998145449617 13833532159700 856930895196669))
    (.fork 95 (.ray 19138411664636112807 11718646616397 670390994065986)
    (.ray 19158592893972614580 10037499586048 711950511600875)))
theorem keyTop17hlrl_ok : keyTop17hlrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrrl : Hull :=
  (.fork 150 (.ray 19177343378016203580 8789841412445 959312119157586)
    (.ray 19189982457682011753 8134953610557 547594755981232))
theorem keyTop17hlrrl_ok : keyTop17hlrrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrrr : Hull :=
  (.fork 191 (.ray 19199471028556209279 7697266773822 677837654421287)
    (.fork 204 (.ray 19222849337707412721 6740498833516 603207073709409)
    (.ray 19237787882521385763 6169676184071 494317912344448)))
theorem keyTop17hlrrr_ok : keyTop17hlrrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hlrr := Hull.fork 173 keyTop17hlrrl keyTop17hlrrr
theorem keyTop17hlrr_ok : keyTop17hlrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlrrl_ok, keyTop17hlrrr_ok⟩

def keyTop17hlr := Hull.fork 120 keyTop17hlrl keyTop17hlrr
theorem keyTop17hlr_ok : keyTop17hlr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hlrl_ok, keyTop17hlrr_ok⟩

def keyTop17hl := Hull.fork 45 keyTop17hll keyTop17hlr
theorem keyTop17hl_ok : keyTop17hl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hll_ok, keyTop17hlr_ok⟩

def keyTop17hrll : Hull :=
  (.fork 294 (.fork 261 (.ray 19249490105026009367 5773512630419 447716799563573)
    (.ray 19263754526937262809 5343356633479 508381967236680))
    (.fork 327 (.ray 19276498888189530306 5000252216133 592031621759398)
    (.ray 19289935789475399298 4679179014234 493417507673138)))
theorem keyTop17hrll_ok : keyTop17hrll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlrl : Hull :=
  (.fork 401 (.ray 19303880055953481476 4378722372565 389930294822502)
    (.ray 19318316772348491345 4097558472902 325548267396161))
theorem keyTop17hrlrl_ok : keyTop17hrlrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlrr : Hull :=
  (.fork 495 (.ray 19333279869059296198 3834448501245 329598077072014)
    (.fork 542 (.ray 19346189174994128518 3628142759937 366778927526491)
    (.ray 19359540314057215813 3432936935314 432459286280850)))
theorem keyTop17hrlrr_ok : keyTop17hrlrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrlr := Hull.fork 445 keyTop17hrlrl keyTop17hrlrr
theorem keyTop17hrlr_ok : keyTop17hrlr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrlrl_ok, keyTop17hrlrr_ok⟩

def keyTop17hrl := Hull.fork 362 keyTop17hrll keyTop17hrlr
theorem keyTop17hrl_ok : keyTop17hrl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrll_ok, keyTop17hrlr_ok⟩

def keyTop17hrrll : Hull :=
  (.fork 647 (.ray 19373515204681839552 3248233815928 354237600994740)
    (.ray 19387954403756114850 3073468322241 294266452346624))
theorem keyTop17hrrll_ok : keyTop17hrrll.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrlr : Hull :=
  (.fork 775 (.ray 19402878267953101856 2908105777822 271127899949481)
    (.fork 848 (.ray 19418332623138115065 2751640273565 269402388157766)
    (.ray 19434331539410964072 2603593119909 294828035732938)))
theorem keyTop17hrrlr_ok : keyTop17hrrlr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrl := Hull.fork 708 keyTop17hrrll keyTop17hrrlr
theorem keyTop17hrrl_ok : keyTop17hrrl.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrll_ok, keyTop17hrrlr_ok⟩

def keyTop17hrrrl : Hull :=
  (.fork 1019 (.ray 19450934753846649851 2463511382341 323162007825517)
    (.ray 19468267694345688938 2330966495693 232809479323811))
theorem keyTop17hrrrl_ok : keyTop17hrrrl.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrrr : Hull :=
  (.fork 1265 (.ray 19486170956266219038 2205552952989 224704939630057)
    (.fork 1468 (.ray 19516270005359038285 2018774554058 245483100737295)
    (.ray 19548396205647704077 1847813580984 207241550996535)))
theorem keyTop17hrrrr_ok : keyTop17hrrrr.valid 7 keyTop17g = true := by decide +kernel

def keyTop17hrrr := Hull.fork 1116 keyTop17hrrrl keyTop17hrrrr
theorem keyTop17hrrr_ok : keyTop17hrrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrrl_ok, keyTop17hrrrr_ok⟩

def keyTop17hrr := Hull.fork 930 keyTop17hrrl keyTop17hrrr
theorem keyTop17hrr_ok : keyTop17hrr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrrl_ok, keyTop17hrrr_ok⟩

def keyTop17hr := Hull.fork 592 keyTop17hrl keyTop17hrr
theorem keyTop17hr_ok : keyTop17hr.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hrl_ok, keyTop17hrr_ok⟩

def keyTop17h := Hull.fork 231 keyTop17hl keyTop17hr
theorem keyTop17h_ok : keyTop17h.valid 7 keyTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop17hl_ok, keyTop17hr_ok⟩

def keyTop17face := curve 7 1 keyTop17f keyTop17h

def keyTop17 := row keyTop17face 1501
theorem keyTop17cdf1 : segment (cdf 7 keyTop17g) keyTop17f 1 1 = true := by decide +kernel

def keyTop18g := grid Nat.mul 18447261662779191468 1501 keyTop16 keyTop17

def keyTop18f (_ : ℕ) := 19999706390539708773

def keyTop18hllll : Hull :=
  (.fork 2 (.ray 20033901766046430079 179676992706321 8891647225843297)
    (.ray 20060234799280446069 127519766730979 8295587855441028))
theorem keyTop18hllll_ok : keyTop18hllll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllrl : Hull :=
  (.ray 20100526108241670495 84691592401575 9009318865978925)
theorem keyTop18hlllrl_ok : keyTop18hlllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllrr : Hull :=
  (.fork 11 (.ray 20143240644504456683 59445862116602 9763371349006686)
    (.ray 20192315997279990624 43133439059469 5426045719179408))
theorem keyTop18hlllrr_ok : keyTop18hlllrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlllr := Hull.fork 7 keyTop18hlllrl keyTop18hlllrr
theorem keyTop18hlllr_ok : keyTop18hlllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlllrl_ok, keyTop18hlllrr_ok⟩

def keyTop18hlll := Hull.fork 4 keyTop18hllll keyTop18hlllr
theorem keyTop18hlll_ok : keyTop18hlll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllll_ok, keyTop18hlllr_ok⟩

def keyTop18hllrl : Hull :=
  (.fork 23 (.ray 20236840508519576219 32713075506284 2940665314375142)
    (.ray 20280622425496404970 25365071028987 1851688753202368))
theorem keyTop18hllrl_ok : keyTop18hllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrrl : Hull :=
  (.ray 20328079671079932181 19667573847710 1907523612487512)
theorem keyTop18hllrrl_ok : keyTop18hllrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrrr : Hull :=
  (.fork 65 (.ray 20376703908678855552 15590962001366 2076327415582670)
    (.ray 20422747099607714505 12776331210507 2510557373904046))
theorem keyTop18hllrrr_ok : keyTop18hllrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hllrr := Hull.fork 47 keyTop18hllrrl keyTop18hllrrr
theorem keyTop18hllrr_ok : keyTop18hllrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllrrl_ok, keyTop18hllrrr_ok⟩

def keyTop18hllr := Hull.fork 33 keyTop18hllrl keyTop18hllrr
theorem keyTop18hllr_ok : keyTop18hllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hllrl_ok, keyTop18hllrr_ok⟩

def keyTop18hll := Hull.fork 16 keyTop18hlll keyTop18hllr
theorem keyTop18hll_ok : keyTop18hll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlll_ok, keyTop18hllr_ok⟩

def keyTop18hlrll : Hull :=
  (.fork 117 (.ray 20472427709864106413 10586273720022 1108959738065999)
    (.ray 20526816137873539015 8771625392982 894295358679961))
theorem keyTop18hlrll_ok : keyTop18hlrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlrl : Hull :=
  (.ray 20593125379829210577 7030818844259 872669229944082)
theorem keyTop18hlrlrl_ok : keyTop18hlrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlrr : Hull :=
  (.fork 248 (.ray 20645636082454217662 5955939561104 1092565125629141)
    (.ray 20703654690454138195 5045388999675 831729286248836))
theorem keyTop18hlrlrr_ok : keyTop18hlrlrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrlr := Hull.fork 192 keyTop18hlrlrl keyTop18hlrlrr
theorem keyTop18hlrlr_ok : keyTop18hlrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrlrl_ok, keyTop18hlrlrr_ok⟩

def keyTop18hlrl := Hull.fork 149 keyTop18hlrll keyTop18hlrlr
theorem keyTop18hlrl_ok : keyTop18hlrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrll_ok, keyTop18hlrlr_ok⟩

def keyTop18hlrrll : Hull :=
  (.ray 20762344076070181328 4321581804918 556212095003021)
theorem keyTop18hlrrll_ok : keyTop18hlrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrlr : Hull :=
  (.fork 504 (.ray 20825638751719136604 3701611371849 692832040146168)
    (.ray 20889708122543447423 3205845669729 550133172063857))
theorem keyTop18hlrrlr_ok : keyTop18hlrrlr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrl := Hull.fork 400 keyTop18hlrrll keyTop18hlrrlr
theorem keyTop18hlrrl_ok : keyTop18hlrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrll_ok, keyTop18hlrrlr_ok⟩

def keyTop18hlrrrl : Hull :=
  (.ray 20959016858597050311 2776479058899 416308741267462)
theorem keyTop18hlrrrl_ok : keyTop18hlrrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrrr : Hull :=
  (.fork 841 (.ray 20998844106453435623 2569617275784 404938056288871)
    (.ray 21034270918450748792 2404618549574 473071085003785))
theorem keyTop18hlrrrr_ok : keyTop18hlrrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hlrrr := Hull.fork 752 keyTop18hlrrrl keyTop18hlrrrr
theorem keyTop18hlrrr_ok : keyTop18hlrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrrl_ok, keyTop18hlrrrr_ok⟩

def keyTop18hlrr := Hull.fork 630 keyTop18hlrrl keyTop18hlrrr
theorem keyTop18hlrr_ok : keyTop18hlrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrrl_ok, keyTop18hlrrr_ok⟩

def keyTop18hlr := Hull.fork 316 keyTop18hlrl keyTop18hlrr
theorem keyTop18hlr_ok : keyTop18hlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hlrl_ok, keyTop18hlrr_ok⟩

def keyTop18hl := Hull.fork 87 keyTop18hll keyTop18hlr
theorem keyTop18hl_ok : keyTop18hl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hll_ok, keyTop18hlr_ok⟩

def keyTop18hrlll : Hull :=
  (.fork 1065 (.ray 21077581623504158046 2225462261944 441292760799916)
    (.ray 21116487037517396264 2082562211454 462968618287854))
theorem keyTop18hrlll_ok : keyTop18hrlll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllrl : Hull :=
  (.ray 21156979347529429080 1948837973459 331766370233002)
theorem keyTop18hrllrl_ok : keyTop18hrllrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllrr : Hull :=
  (.fork 1458 (.ray 21199211182897812284 1823700356180 336075003623569)
    (.ray 21235790446427379823 1725579373780 369710249947344))
theorem keyTop18hrllrr_ok : keyTop18hrllrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrllr := Hull.fork 1319 keyTop18hrllrl keyTop18hrllrr
theorem keyTop18hrllr_ok : keyTop18hrllr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrllrl_ok, keyTop18hrllrr_ok⟩

def keyTop18hrll := Hull.fork 1179 keyTop18hrlll keyTop18hrllr
theorem keyTop18hrll_ok : keyTop18hrll.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlll_ok, keyTop18hrllr_ok⟩

def keyTop18hrlrl : Hull :=
  (.fork 1789 (.ray 21281464284679014010 1614777504050 322958160387340)
    (.ray 21321228295054236707 1527897247368 328551369105697))
theorem keyTop18hrlrl_ok : keyTop18hrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrrl : Hull :=
  (.ray 21362290831425584859 1445691429723 278567187312624)
theorem keyTop18hrlrrl_ok : keyTop18hrlrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrrr : Hull :=
  (.fork 2352 (.ray 21405190551155377187 1367908551165 287280977143170)
    (.ray 21449461584270741488 1294310643252 323407720973050))
theorem keyTop18hrlrrr_ok : keyTop18hrlrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrlrr := Hull.fork 2155 keyTop18hrlrrl keyTop18hrlrrr
theorem keyTop18hrlrr_ok : keyTop18hrlrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlrrl_ok, keyTop18hrlrrr_ok⟩

def keyTop18hrlr := Hull.fork 1949 keyTop18hrlrl keyTop18hrlrr
theorem keyTop18hrlr_ok : keyTop18hrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrlrl_ok, keyTop18hrlrr_ok⟩

def keyTop18hrl := Hull.fork 1609 keyTop18hrll keyTop18hrlr
theorem keyTop18hrl_ok : keyTop18hrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrll_ok, keyTop18hrlr_ok⟩

def keyTop18hrrll : Hull :=
  (.fork 2842 (.ray 21495901648223745733 1224672541018 279589185626856)
    (.ray 21543870430963073895 1158781194100 242637206306837))
theorem keyTop18hrrll_ok : keyTop18hrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlrl : Hull :=
  (.ray 21594121658896089360 1096435014934 260953677805593)
theorem keyTop18hrrlrl_ok : keyTop18hrrlrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlrr : Hull :=
  (.fork 3712 (.ray 21635552416410143778 1048982064731 265210229230243)
    (.ray 21678700067042286483 1003582845439 257750458613033))
theorem keyTop18hrrlrr_ok : keyTop18hrrlrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrlr := Hull.fork 3411 keyTop18hrrlrl keyTop18hrrlrr
theorem keyTop18hrrlr_ok : keyTop18hrrlr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrlrl_ok, keyTop18hrrlrr_ok⟩

def keyTop18hrrl := Hull.fork 3150 keyTop18hrrll keyTop18hrrlr
theorem keyTop18hrrl_ok : keyTop18hrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrll_ok, keyTop18hrrlr_ok⟩

def keyTop18hrrrll : Hull :=
  (.ray 21734395095959261619 949586839801 217323134468996)
theorem keyTop18hrrrll_ok : keyTop18hrrrll.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrlr : Hull :=
  (.fork 4767 (.ray 21780924111183907476 908489377198 220128795755421)
    (.ray 21828860798528983103 869170584393 261069426382660))
theorem keyTop18hrrrlr_ok : keyTop18hrrrlr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrl := Hull.fork 4423 keyTop18hrrrll keyTop18hrrrlr
theorem keyTop18hrrrl_ok : keyTop18hrrrl.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrll_ok, keyTop18hrrrlr_ok⟩

def keyTop18hrrrrl : Hull :=
  (.ray 21878672948811212740 831553481785 188599673225629)
theorem keyTop18hrrrrl_ok : keyTop18hrrrrl.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrrr : Hull :=
  (.fork 6662 (.ray 21984266563490922925 761132942690 210263728414479)
    (.ray 22067648397551891196 712259529826 175796945821570))
theorem keyTop18hrrrrr_ok : keyTop18hrrrrr.valid 8 keyTop18g = true := by decide +kernel

def keyTop18hrrrr := Hull.fork 5859 keyTop18hrrrrl keyTop18hrrrrr
theorem keyTop18hrrrr_ok : keyTop18hrrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrrl_ok, keyTop18hrrrrr_ok⟩

def keyTop18hrrr := Hull.fork 5166 keyTop18hrrrl keyTop18hrrrr
theorem keyTop18hrrr_ok : keyTop18hrrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrrl_ok, keyTop18hrrrr_ok⟩

def keyTop18hrr := Hull.fork 4027 keyTop18hrrl keyTop18hrrr
theorem keyTop18hrr_ok : keyTop18hrr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrrl_ok, keyTop18hrrr_ok⟩

def keyTop18hr := Hull.fork 2603 keyTop18hrl keyTop18hrr
theorem keyTop18hr_ok : keyTop18hr.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hrl_ok, keyTop18hrr_ok⟩

def keyTop18h := Hull.fork 944 keyTop18hl keyTop18hr
theorem keyTop18h_ok : keyTop18h.valid 8 keyTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop18hl_ok, keyTop18hr_ok⟩

def keyTop18face := curve 8 1 keyTop18f keyTop18h

def keyTop18 := row keyTop18face 7260
theorem keyTop18cdf1 : segment (cdf 8 keyTop18g) keyTop18f 1 1 = true := by decide +kernel
theorem keyTop18mono1 : segment keyTop18face (later keyTop18face) 2500 1 = true := by decide +kernel
theorem keyTop18mono2501 : segment keyTop18face (later keyTop18face) 2500 2501 = true := by decide +kernel
theorem keyTop18mono5001 : segment keyTop18face (later keyTop18face) 2259 5001 = true := by decide +kernel
theorem troot1 : sparseTest 18447261662779191468 14520 keyTop8face keyTop18face topStep (ur (2^19)) 1441 keyLimit = true := by decide +kernel

theorem keyTop8_major : Major 7260 keyTop8 keyTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop8mono2501 i (by omega) b
  · exact segment_ok keyTop8mono5001 i (by omega) he

theorem keyTop18_major : Major 7260 keyTop18 keyTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop18mono2501 i (by omega) b
  · exact segment_ok keyTop18mono5001 i (by omega) he

theorem keyTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18447261662779191468 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ keyLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z keyTop0 keyTop0 keyTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z keyTop1 keyTop1 keyTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z keyTop2 keyTop2 keyTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 keyTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop3cdf33 i (by omega) h33
    exact segment_ok keyTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z keyTop3 keyTop3 keyTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 keyTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop4cdf33 i (by omega) h33
    exact segment_ok keyTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z keyTop4 keyTop4 keyTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 keyTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop5cdf97 i (by omega) h97
    exact segment_ok keyTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z keyTop5 keyTop5 keyTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 keyTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop6cdf97 i (by omega) h97
    exact segment_ok keyTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z keyTop6 keyTop6 keyTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 keyTop7h_ok ?_
    intro i hi he
    exact segment_ok keyTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z keyTop7 keyTop7 keyTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 keyTop8h_ok ?_
    intro i hi he
    exact segment_ok keyTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z keyTop1 keyTop1 keyTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z keyTop3 keyTop9 keyTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 keyTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop10cdf33 i (by omega) h33
    exact segment_ok keyTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z keyTop4 keyTop10 keyTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 keyTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop11cdf97 i (by omega) h97
    exact segment_ok keyTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z keyTop5 keyTop11 keyTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 keyTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop12cdf97 i (by omega) h97
    exact segment_ok keyTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z keyTop9 keyTop9 keyTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 keyTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop13cdf33 i (by omega) h33
    exact segment_ok keyTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z keyTop13 keyTop13 keyTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 keyTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop14cdf97 i (by omega) h97
    exact segment_ok keyTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z keyTop14 keyTop14 keyTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 keyTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop15cdf97 i (by omega) h97
    exact segment_ok keyTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z keyTop12 keyTop15 keyTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 keyTop16h_ok ?_
    intro i hi he
    exact segment_ok keyTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z keyTop15 keyTop15 keyTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 keyTop17h_ok ?_
    intro i hi he
    exact segment_ok keyTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z keyTop16 keyTop17 keyTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 keyTop18h_ok ?_
    intro i hi he
    exact segment_ok keyTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    keyTop8_major keyTop18_major troot1

end
end Next60.Cost.Fraction
