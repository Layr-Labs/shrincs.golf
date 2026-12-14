-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Key12

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def keyTop13g := grid Nat.mul 18447261662779191468 120 keyTop9 keyTop9

def keyTop13f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 465535179170855442675480028 + x*(0 + x*(1213942094279382519610852727 + x*(0 + x*(199829797357219237496773340 + x*(0 + x*(4265481264524765426060023 + x*(0 + x*(13066652842828956302884 + x*(0 + x*(2862824238487043232))))))))))
  let v := 0 + x*(1183831533199735614286571065 + x*(0 + x*(595277129454669904760773402 + x*(0 + x*(33983649612326199536030158 + x*(0 + x*(298415326971418329841306 + x*(0 + x*(301698251360910177932)))))))))
  S + 3969760168547 + (a - v) / d

def keyTop13f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 228586236288030514533490920278448 + x*(60193545107878171122416712530836 + x*(3549805482089751989574991018519 + x*(868890749670062969195099867097 + x*(0 + x*(4899103489079929408825425123 + x*(0 + x*(4725908443457320148832146 + x*(0 + x*(488287603435858737231)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(57573184595062787116508800086 + x*(0 + x*(189405427908807517606138738 + x*(0 + x*(66408329020280440270507 + x*(0 + x*(1379867072063802468))))))))))
  S + 15881685754252 + (a - v) / d

def keyTop13f (x : ℕ) := cond (Nat.ble x 20) (keyTop13f0 (x-0)) (keyTop13f1 (x-20))

def keyTop13hll : Hull :=
  (.fork 85 (.ray 18484832571155234743 19049721629667 253726021732973)
    (.fork 91 (.ray 18485653904384763990 18427970509660 272589595551909)
    (.ray 18486496229167026381 17826512308507 297484558809398)))
theorem keyTop13hll_ok : keyTop13hll.valid 4 keyTop13g = true := by decide +kernel

def keyTop13hlr : Hull :=
  (.fork 102 (.ray 18487378730752072592 17244684699207 312224427978441)
    (.fork 109 (.ray 18488334086539825359 16681846972003 273966452166891)
    (.ray 18489565163967269273 15959868156222 296649261364911)))
theorem keyTop13hlr_ok : keyTop13hlr.valid 4 keyTop13g = true := by decide +kernel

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

end
end Next60.Cost.Fraction
