import ShrincsGolfCandidate.Match.UnsentInteger

/-! Closed checks for HT layers zero and two. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

set_option maxRecDepth 100000 in
theorem testHT :
    line 4 18454936448960885347 2667060663689 30556788150112 nextGrid = true ∧
    line 4 18455052691037962836 2581714722451 29974878096721 nextGrid = true ∧
    line 4 18455172376514019214 2499099851333 28949010239076 nextGrid = true ∧
    line 4 18455293091894988138 2419128656090 29930030294254 nextGrid = true ∧
    line 4 18455415804950101201 2341716539095 31789152355538 nextGrid = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
theorem smooth4_ok : covers second4 quick4 = true := by decide +kernel

theorem smooth5_lo : segment tail5 smooth5 49 1 = true := by decide +kernel
theorem smooth5_mid : segment tail5 smooth5 49 50 = true := by decide +kernel
theorem smooth5_hi : segment tail5 smooth5 49 99 = true := by decide +kernel

/-! HT 0, upper joins. The five-bit CDF is checked on four short
intervals. At higher widths only the first demand uses the CDF.
The rest use the lines below, checked in small groups. -/

def g5H := grid Nat.mul rate 147 first5 first5
def start5H (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 48814290684884851199689024 + x*(0 + x*(140203136949140389682566282 + x*(17494108435483308636209248 + x*(20244787601911654124590117 + x*(1617885476063731567312565 + x*(153039453093473467385534 + x*(2216222200218750631699 + x*(37970682731066308592 + x*(0 + x*(267794929920314))))))))))
  let v := 0 + x*(84252743317568937530727888 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(10315440366401306)))))))))
  S + 29149263996838 + (a - v) / d
def hull5H : Hull :=
  (.fork 212 (.fork 181 (.ray 18495521978645040904 1785734567937 40696262001384)
    (.ray 18496589108076159047 1598747291285 47989993472590))
    (.fork 248 (.ray 18497728473005987623 1431339767558 40073422952184)
    (.fork 316 (.ray 18498923378174584858 1281461767823 33062934157484)
    (.ray 18501375419276608118 1038568614183 30210116733874))))
def out5H := row (curve 5 155 start5H hull5H) 385

theorem hull5H_ok : hull5H.valid 5 g5H = true := by decide +kernel

def g7H := grid Nat.mul rate 385 out5H out5H
def start7H (_ : ℕ) := 18526939422425371291
def hull7Hl : Hull :=
  (.fork 31 (.fork 9 (.fork 4 (.ray 18530048335643508008 16199122583640 639814168464628)
    (.ray 18533457466928222843 8816323747880 688797016770567))
    (.fork 17 (.ray 18538100788204031754 4960148658748 226323663387542)
    (.ray 18541933026122267434 3222181983819 141572999347295)))
    (.fork 83 (.fork 53 (.ray 18546028807654221530 2163797240251 178764965189200)
    (.ray 18550670891841445321 1485560956829 85505549244388))
    (.fork 105 (.ray 18553537943453302697 1203982064045 72354523749063)
    (.ray 18555840967736466203 1031259825904 87767242579366))))
def hull7Hr : Hull :=
  (.fork 315 (.fork 202 (.fork 170 (.ray 18558041872548879196 903074540329 83038883329463)
    (.ray 18560688581389967361 782123598002 65309482665826))
    (.fork 252 (.ray 18563976019848493500 655263617425 47211054573019)
    (.ray 18566991174865966610 561260058772 57696724435940)))
    (.fork 456 (.fork 374 (.ray 18569566639676959933 496962186664 53079734690825)
    (.ray 18572284014314282479 440030269594 35374608422601))
    (.fork 535 (.ray 18575206450849371882 389620464806 35499987322755)
    (.fork 723 (.ray 18577995543284799166 348822649189 36446236140046)
    (.ray 18584952147023001316 273478438318 27513523216273)))))
def hull7H := Hull.fork 135 hull7Hl hull7Hr
def out7H := row (curve 7 1 start7H hull7H) 833

theorem hull7Hl_ok : hull7Hl.valid 7 g7H = true := by decide +kernel
theorem hull7Hr_ok : hull7Hr.valid 7 g7H = true := by decide +kernel
theorem hull7H_ok : hull7H.valid 7 g7H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull7Hl_ok, hull7Hr_ok⟩

def g8H := grid Nat.mul rate 833 out7H out7H
def start8H (_ : ℕ) := 18649895433676114494
def hull8Hll : Hull :=
  (.fork 9 (.fork 4 (.ray 18655477855546429291 15070667086243 829557515422677)
    (.ray 18661727243055711126 7934460253281 1075129738795866))
    (.fork 17 (.ray 18669547249083843014 4563856376298 766456681690304)
    (.fork 30 (.ray 18676890031864930991 2932132776520 301697029509044)
    (.ray 18684236044048732344 1969020012446 176704254692236))))
def hull8Hlr : Hull :=
  (.fork 130 (.fork 84 (.ray 18691835630259808501 1382074522931 204099030031394)
    (.ray 18700001109814551209 1002822149228 139372889618386))
    (.fork 192 (.ray 18709184405581971717 727639679552 97289632409914)
    (.fork 259 (.ray 18717786729278133199 551853325346 91323930779328)
    (.ray 18723404496140418370 467485384727 60072935134603))))
def hull8Hl := Hull.fork 51 hull8Hll hull8Hlr
def hull8Hrl : Hull :=
  (.fork 487 (.fork 395 (.ray 18727911343902655123 413930325873 48692667671302)
    (.ray 18733459821259189463 358491643089 63451040853924))
    (.fork 570 (.ray 18738587344545939980 317422891698 50310362536595)
    (.fork 694 (.ray 18743856561374912273 281058970596 42477731638420)
    (.ray 18748558552325448724 254427514692 39919243185094))))
def hull8Hrr : Hull :=
  (.fork 1368 (.fork 979 (.ray 18755118352044092927 222802251292 47870167163684)
    (.fork 1145 (.ray 18760400111628444636 201690851367 43930964161572)
    (.ray 18767156567578359449 178585176264 30183087642297)))
    (.fork 1630 (.ray 18772419348397109953 163461597730 37387309626109)
    (.fork 2061 (.ray 18778195228912836973 149618767310 28659769656805)
    (.ray 18795828560165657995 116011429722 31813693218267))))
def hull8Hr := Hull.fork 817 hull8Hrl hull8Hrr
def hull8H := Hull.fork 328 hull8Hl hull8Hr
def out8H := row (curve 8 1 start8H hull8H) 2222

theorem hull8Hll_ok : hull8Hll.valid 8 g8H = true := by decide +kernel
theorem hull8Hlr_ok : hull8Hlr.valid 8 g8H = true := by decide +kernel
theorem hull8Hl_ok : hull8Hl.valid 8 g8H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Hll_ok, hull8Hlr_ok⟩
theorem hull8Hrl_ok : hull8Hrl.valid 8 g8H = true := by decide +kernel

-- Wait for each batch of ten numerical checks to reach the kernel before queuing more.
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``hull8Hrl_ok).isSome do throwError "missing checked theorem"
theorem hull8Hrr_ok : hull8Hrr.valid 8 g8H = true := by decide +kernel
theorem hull8Hr_ok : hull8Hr.valid 8 g8H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Hrl_ok, hull8Hrr_ok⟩
theorem hull8H_ok : hull8H.valid 8 g8H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Hl_ok, hull8Hr_ok⟩

def g9H := grid Nat.mul rate 2222 out8H out8H
def start9H (_ : ℕ) := 18943255401087026287
def hull9Hllll : Hull :=
  (.ray 18955359494838186750 13054321251151 1247856569670334)
def hull9Hlllr : Hull :=
  (.fork 11 (.ray 18969944137279443789 6431569369078 1503532654727193)
    (.ray 18984661297070056713 3824218193065 1108649831561941))
def hull9Hlll := Hull.fork 5 hull9Hllll hull9Hlllr
def hull9Hllrl : Hull :=
  (.ray 18998259187275352790 2539834699863 400831577073108)
def hull9Hllrr : Hull :=
  (.fork 64 (.ray 19015341455881938329 1561141549734 237506908288744)
    (.ray 19033146855749417178 1014139398196 217493362583649))
def hull9Hllr := Hull.fork 34 hull9Hllrl hull9Hllrr
def hull9Hll := Hull.fork 20 hull9Hlll hull9Hllr
def hull9Hlrll : Hull :=
  (.ray 19047701385889282973 735851384308 210907970128341)
def hull9Hlrlr : Hull :=
  (.fork 240 (.ray 19063009460080884897 545870951989 114234310633586)
    (.ray 19079747771292567254 409443108638 100388425494352))
def hull9Hlrl := Hull.fork 157 hull9Hlrll hull9Hlrlr
def hull9Hlrrl : Hull :=
  (.fork 514 (.ray 19096756412527381950 313981864594 115716983518714)
    (.ray 19116048336907153948 240777312437 88716270466159))
def hull9Hlrrr : Hull :=
  (.fork 962 (.ray 19134651525929465567 190870005526 82200564257167)
    (.ray 19146365728078082064 167144921361 47220366208786))
def hull9Hlrr := Hull.fork 728 hull9Hlrrl hull9Hlrrr
def hull9Hlr := Hull.fork 349 hull9Hlrl hull9Hlrr
def hull9Hl := Hull.fork 103 hull9Hll hull9Hlr
def hull9Hrlll : Hull :=
  (.ray 19155877230508906804 151307274929 58540802260503)
def hull9Hrllr : Hull :=
  (.fork 1586 (.ray 19167644936112536155 133973535140 50153620062790)
    (.ray 19176857235157670548 122627916638 48448454140898))
def hull9Hrll := Hull.fork 1326 hull9Hrlll hull9Hrllr
def hull9Hrlrl : Hull :=
  (.ray 19191505938284112456 107385303555 33297430285681)
def hull9Hrlrr : Hull :=
  (.fork 2581 (.ray 19201950602066329218 98291323273 36834416861941)
    (.ray 19216824962148958126 87031083328 41354045721709))
def hull9Hrlr := Hull.fork 2244 hull9Hrlrl hull9Hrlrr
def hull9Hrl := Hull.fork 1876 hull9Hrll hull9Hrlr
def hull9Hrrll : Hull :=
  (.ray 19226893242769193689 80546825856 27997648140186)
def hull9Hrrlr : Hull :=
  (.fork 4099 (.ray 19242238253963055750 72112631950 29657895317409)
    (.ray 19253509874193874461 66739874831 31494011366019))
def hull9Hrrl := Hull.fork 3554 hull9Hrrll hull9Hrrlr
def hull9Hrrrl : Hull :=
  (.fork 5346 (.ray 19265698585364387692 61767415389 33365907138065)
    (.ray 19280022862013164478 56536609691 26072969035615))
def hull9Hrrrr : Hull :=
  (.fork 7609 (.ray 19291480355599891157 52906314756 23824666886657)
    (.ray 19321043761561521329 45316420048 25625733501200))
def hull9Hrrr := Hull.fork 6164 hull9Hrrrl hull9Hrrrr
def hull9Hrr := Hull.fork 4789 hull9Hrrl hull9Hrrr
def hull9Hr := Hull.fork 3029 hull9Hrl hull9Hrr
def hull9H := Hull.fork 1175 hull9Hl hull9Hr
def out9H := row (curve 9 1 start9H hull9H) 8735

theorem hull9Hllll_ok : hull9Hllll.valid 9 g9H = true := by decide +kernel
theorem hull9Hlllr_ok : hull9Hlllr.valid 9 g9H = true := by decide +kernel
theorem hull9Hlll_ok : hull9Hlll.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hllll_ok, hull9Hlllr_ok⟩
theorem hull9Hllrl_ok : hull9Hllrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hllrr_ok : hull9Hllrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hllr_ok : hull9Hllr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hllrl_ok, hull9Hllrr_ok⟩
theorem hull9Hll_ok : hull9Hll.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlll_ok, hull9Hllr_ok⟩
theorem hull9Hlrll_ok : hull9Hlrll.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrlr_ok : hull9Hlrlr.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrl_ok : hull9Hlrl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlrll_ok, hull9Hlrlr_ok⟩
theorem hull9Hlrrl_ok : hull9Hlrrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrrr_ok : hull9Hlrrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hlrr_ok : hull9Hlrr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlrrl_ok, hull9Hlrrr_ok⟩
theorem hull9Hlr_ok : hull9Hlr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hlrl_ok, hull9Hlrr_ok⟩
theorem hull9Hl_ok : hull9Hl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hll_ok, hull9Hlr_ok⟩
theorem hull9Hrlll_ok : hull9Hrlll.valid 9 g9H = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``hull9Hrlll_ok).isSome do throwError "missing checked theorem"
theorem hull9Hrllr_ok : hull9Hrllr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrll_ok : hull9Hrll.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrlll_ok, hull9Hrllr_ok⟩
theorem hull9Hrlrl_ok : hull9Hrlrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hrlrr_ok : hull9Hrlrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrlr_ok : hull9Hrlr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrlrl_ok, hull9Hrlrr_ok⟩
theorem hull9Hrl_ok : hull9Hrl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrll_ok, hull9Hrlr_ok⟩
theorem hull9Hrrll_ok : hull9Hrrll.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrlr_ok : hull9Hrrlr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrl_ok : hull9Hrrl.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrrll_ok, hull9Hrrlr_ok⟩
theorem hull9Hrrrl_ok : hull9Hrrrl.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrrr_ok : hull9Hrrrr.valid 9 g9H = true := by decide +kernel
theorem hull9Hrrr_ok : hull9Hrrr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrrrl_ok, hull9Hrrrr_ok⟩
theorem hull9Hrr_ok : hull9Hrr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrrl_ok, hull9Hrrr_ok⟩
theorem hull9Hr_ok : hull9Hr.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hrl_ok, hull9Hrr_ok⟩
theorem hull9H_ok : hull9H.valid 9 g9H = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Hl_ok, hull9Hr_ok⟩

theorem start5Ha : segment (cdf 5 g5H) start5H 40 1 = true := by decide +kernel
theorem start5Hb : segment (cdf 5 g5H) start5H 40 41 = true := by decide +kernel
theorem start5Hc : segment (cdf 5 g5H) start5H 40 81 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``start5Hc).isSome do throwError "missing checked theorem"
theorem start5Hd : segment (cdf 5 g5H) start5H 35 121 = true := by decide +kernel
theorem start7H_ok : segment (cdf 7 g7H) start7H 1 1 = true := by decide +kernel
theorem start8H_ok : segment (cdf 8 g8H) start8H 1 1 = true := by decide +kernel
theorem start9H_ok : segment (cdf 9 g9H) start9H 1 1 = true := by decide +kernel

def face9 := curve 9 1 start9H hull9H

theorem mono9a : segment face9 (later face9) 3000 1 = true := by decide +kernel
theorem mono9b : segment face9 (later face9) 3000 3001 = true := by decide +kernel
theorem mono9c : segment face9 (later face9) 2734 6001 = true := by decide +kernel

/-! HT 2. At width three use the dense pair rows up to 80. The
six-bit join above the five-bit one uses the fractional bound. -/

def pairT := zeroRow rate 8 62 t0 t0
def fourT := tailRow rate 4 62 59 pairT pairT

def g3T := grid Nat.mul rate 59 fourT fourT
def start3T (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 12687467464839026290216474 + x*(0 + x*(23533297568426897511594308 + x*(0 + x*(2857579913750540595642056 + x*(173819606010260734841671 + x*(26171707488094675371466 + x*(253317003419950670206 + x*(10842749671023078339 + x*(0 + x*(253628099120657))))))))))
  let v := 0 + x*(24303995945098708405410971 + x*(0 + x*(1101735197909437283357867 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(40053291077902295)))))))))
  S + 5007577581543 + (a - v) / d
def hull3T : Hull :=
  (.ray 18453904507164942414 3633080812591 25563526289397)
def out3T := row (curve 3 80 start3T hull3T) 118

theorem hull3T_ok : hull3T.valid 3 g3T = true := by decide +kernel

def g5T := grid Nat.mul rate 118 out3T out3T
def start5T (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 33938945470204564472377605 + x*(0 + x*(74718154135518143239696840 + x*(0 + x*(8858538779885399320818538 + x*(407202841613643952785662 + x*(67706577353049557678952 + x*(681094159426001319973 + x*(20379041126786248469 + x*(0 + x*(198387518212984))))))))))
  let v := 0 + x*(67904135902038394900427383 + x*(0 + x*(5172331427544872314690308 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(24719929921044295)))))))))
  S + 21012531277869 + (a - v) / d
def hull5T : Hull :=
  (.ray 18465834885522826087 1364565950494 44082729411807)
def out5T := row (curve 5 155 start5T hull5T) 204

theorem hull5T_ok : hull5T.valid 5 g5T = true := by decide +kernel

def g6T := grid Nat.mul rate 204 out5T out5T
def start6T (_ : ℕ) := 18474625241158538477
def hull6Tl : Hull :=
  (.fork 7 (.fork 3 (.ray 18475815700668313792 20447557058143 484476257887882)
    (.ray 18477289638798531831 12293366863933 542818706643784))
    (.fork 14 (.ray 18479969944028549877 6840286573795 159163191919474)
    (.fork 26 (.ray 18482108277633403978 4443545885135 131235102522743)
    (.ray 18484449695494588650 3017170654601 138458100249237))))
def hull6Tr : Hull :=
  (.fork 118 (.fork 75 (.ray 18487146726535789693 2094486173512 67918080322853)
    (.ray 18489865309695243365 1519742308537 83454437938695))
    (.fork 183 (.ray 18492851160840056035 1127378705034 45774515691165)
    (.fork 280 (.ray 18495929474063298592 864531507412 36249286823026)
    (.ray 18498846188128576267 700664906372 31911979080566))))
def hull6T := Hull.fork 45 hull6Tl hull6Tr
def out6T := row (curve 6 1 start6T hull6T) 389

theorem hull6Tl_ok : hull6Tl.valid 6 g6T = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``hull6Tl_ok).isSome do throwError "missing checked theorem"
theorem hull6Tr_ok : hull6Tr.valid 6 g6T = true := by decide +kernel
theorem hull6T_ok : hull6T.valid 6 g6T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull6Tl_ok, hull6Tr_ok⟩

def g7T := grid Nat.mul rate 389 out6T out6T
def start7T (_ : ℕ) := 18523382325800208331
def hull7Tl : Hull :=
  (.fork 9 (.fork 4 (.ray 18526207337678774050 16911178514645 727552402145871)
    (.ray 18530069584923818178 9102615608332 661919540272884))
    (.fork 17 (.ray 18534468172602389318 5472624078094 309357927617734)
    (.fork 35 (.ray 18539226300638500913 3290220700160 174465072327442)
    (.ray 18544156339117229627 2185183031561 135906731189740))))
def hull7Tr : Hull :=
  (.fork 257 (.fork 100 (.ray 18548781435310361799 1533801473206 81617862524102)
    (.fork 160 (.ray 18555325261066588769 1018666301890 89982637561683)
    (.ray 18560169241143338722 781165290412 53925868792392)))
    (.fork 398 (.ray 18567780634890732219 548307604419 56050136954303)
    (.fork 601 (.ray 18573291570329264805 439491116513 43973867587757)
    (.ray 18582020456069605852 326024302295 29780649305205))))
def hull7T := Hull.fork 55 hull7Tl hull7Tr
def out7T := row (curve 7 1 start7T hull7T) 844

theorem hull7Tl_ok : hull7Tl.valid 7 g7T = true := by decide +kernel
theorem hull7Tr_ok : hull7Tr.valid 7 g7T = true := by decide +kernel
theorem hull7T_ok : hull7T.valid 7 g7T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull7Tl_ok, hull7Tr_ok⟩

def g8T := grid Nat.mul rate 844 out7T out7T
def start8T (_ : ℕ) := 18644441911299865041
def hull8Tll : Hull :=
  (.fork 5 (.ray 18650548927625120459 15271557706167 977778845053235)
    (.fork 11 (.ray 18659373770172983327 7198320280782 1138781448918991)
    (.ray 18668982738378085866 3961237779709 337693245189860)))
def hull8Tlr : Hull :=
  (.fork 79 (.fork 40 (.ray 18676014214830385894 2719598711370 203678246430437)
    (.ray 18688004425584124901 1530072429994 260478197971027))
    (.fork 121 (.ray 18697529069478851265 1062159193484 149085367259276)
    (.ray 18706755993243934629 762216525474 103904218562918)))
def hull8Tl := Hull.fork 22 hull8Tll hull8Tlr
def hull8Trl : Hull :=
  (.fork 288 (.ray 18717487149860048594 565429201133 89781923358626)
    (.fork 482 (.ray 18729252157178698510 405757897435 57081230922578)
    (.ray 18740032515515905928 318115914731 59974321400803)))
def hull8Trr : Hull :=
  (.fork 1467 (.fork 1051 (.ray 18753256319460837358 241264090350 47137895969808)
    (.ray 18765541006879284271 195533973980 34326776514429))
    (.fork 2159 (.ray 18784424309575627521 145051458486 27919229796347)
    (.ray 18798151058240172663 120187432348 26383006563530)))
def hull8Tr := Hull.fork 674 hull8Trl hull8Trr
def hull8T := Hull.fork 214 hull8Tl hull8Tr
def out8T := row (curve 8 1 start8T hull8T) 2275

theorem hull8Tll_ok : hull8Tll.valid 8 g8T = true := by decide +kernel
theorem hull8Tlr_ok : hull8Tlr.valid 8 g8T = true := by decide +kernel
theorem hull8Tl_ok : hull8Tl.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Tll_ok, hull8Tlr_ok⟩
theorem hull8Trl_ok : hull8Trl.valid 8 g8T = true := by decide +kernel
theorem hull8Trr_ok : hull8Trr.valid 8 g8T = true := by decide +kernel
theorem hull8Tr_ok : hull8Tr.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Trl_ok, hull8Trr_ok⟩
theorem hull8T_ok : hull8T.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Tl_ok, hull8Tr_ok⟩

def g9T := grid Nat.mul rate 2275 out8T out8T
def start9T (_ : ℕ) := 18937959245020685830
def hull9Tlll : Hull :=
  (.fork 3 (.ray 18948645562762256018 17175196436473 1381181408610308)
    (.ray 18960747432165482396 8461831540952 1411011480556829))
def hull9Tllrl : Hull :=
  (.ray 18973635449608779978 5259021106127 1053383183509231)
def hull9Tllrr : Hull :=
  (.fork 26 (.ray 18988309512193241156 3232523896200 539857398563784)
    (.ray 19006128357370485807 1900919565374 231206685559469))
def hull9Tllr := Hull.fork 14 hull9Tllrl hull9Tllrr
def hull9Tll := Hull.fork 8 hull9Tlll hull9Tllr
def hull9Tlrl : Hull :=
  (.fork 84 (.ray 19018104603692829293 1394632897605 301431657797402)
    (.ray 19039726139033973276 886151263250 346754121464662))
def hull9Tlrrl : Hull :=
  (.ray 19056642616959891018 642984223795 168424580378976)
def hull9Tlrrr : Hull :=
  (.fork 309 (.ray 19073682134507596846 461412191319 105625199402257)
    (.ray 19089399550970934093 361749117484 116782595405927))
def hull9Tlrr := Hull.fork 183 hull9Tlrrl hull9Tlrrr
def hull9Tlr := Hull.fork 135 hull9Tlrl hull9Tlrr
def hull9Tl := Hull.fork 47 hull9Tll hull9Tlr
def hull9Trll : Hull :=
  (.fork 715 (.ray 19114324417820355036 256739398751 62447947284199)
    (.ray 19132118734771878028 208076033372 59209014570362))
def hull9Trlrl : Hull :=
  (.ray 19157089191149399606 156072232139 42581882279612)
def hull9Trlrr : Hull :=
  (.fork 2026 (.ray 19176245756527874707 129319077777 55009415016423)
    (.ray 19205228965304188773 101386706160 33426004437321))
def hull9Trlr := Hull.fork 1400 hull9Trlrl hull9Trlrr
def hull9Trl := Hull.fork 938 hull9Trll hull9Trlr
def hull9Trrl : Hull :=
  (.fork 3687 (.ray 19226252404112216038 85886595511 31099110546138)
    (.ray 19251037853659042736 72756158749 31778056129560))
def hull9Trrrl : Hull :=
  (.ray 19282065797207017674 58965678776 22473504512037)
def hull9Trrrr : Hull :=
  (.fork 7909 (.ray 19306213017658354528 51068263785 21421619009075)
    (.ray 19331917517992698396 44720493987 21021051878041))
def hull9Trrr := Hull.fork 5972 hull9Trrrl hull9Trrrr
def hull9Trr := Hull.fork 4394 hull9Trrl hull9Trrr
def hull9Tr := Hull.fork 2649 hull9Trl hull9Trr
def hull9T := Hull.fork 463 hull9Tl hull9Tr
def out9T := row (curve 9 1 start9T hull9T) 9148

theorem hull9Tlll_ok : hull9Tlll.valid 9 g9T = true := by decide +kernel
theorem hull9Tllrl_ok : hull9Tllrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tllrr_ok : hull9Tllrr.valid 9 g9T = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``hull9Tllrr_ok).isSome do throwError "missing checked theorem"
theorem hull9Tllr_ok : hull9Tllr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tllrl_ok, hull9Tllrr_ok⟩
theorem hull9Tll_ok : hull9Tll.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlll_ok, hull9Tllr_ok⟩
theorem hull9Tlrl_ok : hull9Tlrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrrl_ok : hull9Tlrrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrrr_ok : hull9Tlrrr.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrr_ok : hull9Tlrr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlrrl_ok, hull9Tlrrr_ok⟩
theorem hull9Tlr_ok : hull9Tlr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlrl_ok, hull9Tlrr_ok⟩
theorem hull9Tl_ok : hull9Tl.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tll_ok, hull9Tlr_ok⟩
theorem hull9Trll_ok : hull9Trll.valid 9 g9T = true := by decide +kernel
theorem hull9Trlrl_ok : hull9Trlrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trlrr_ok : hull9Trlrr.valid 9 g9T = true := by decide +kernel
theorem hull9Trlr_ok : hull9Trlr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trlrl_ok, hull9Trlrr_ok⟩
theorem hull9Trl_ok : hull9Trl.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trll_ok, hull9Trlr_ok⟩
theorem hull9Trrl_ok : hull9Trrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trrrl_ok : hull9Trrrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trrrr_ok : hull9Trrrr.valid 9 g9T = true := by decide +kernel
theorem hull9Trrr_ok : hull9Trrr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trrrl_ok, hull9Trrrr_ok⟩
theorem hull9Trr_ok : hull9Trr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trrl_ok, hull9Trrr_ok⟩
theorem hull9Tr_ok : hull9Tr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trl_ok, hull9Trr_ok⟩
theorem hull9T_ok : hull9T.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tl_ok, hull9Tr_ok⟩

theorem start3Ta : segment (cdf 3 g3T) start3T 40 1 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``start3Ta).isSome do throwError "missing checked theorem"
theorem start3Tb : segment (cdf 3 g3T) start3T 40 41 = true := by decide +kernel
theorem start5Ta : segment (cdf 5 g5T) start5T 40 1 = true := by decide +kernel
theorem start5Tb : segment (cdf 5 g5T) start5T 40 41 = true := by decide +kernel
theorem start5Tc : segment (cdf 5 g5T) start5T 40 81 = true := by decide +kernel
theorem start5Td : segment (cdf 5 g5T) start5T 35 121 = true := by decide +kernel
theorem start6T_ok : segment (cdf 6 g6T) start6T 1 1 = true := by decide +kernel
theorem start7T_ok : segment (cdf 7 g7T) start7T 1 1 = true := by decide +kernel
theorem start8T_ok : segment (cdf 8 g8T) start8T 1 1 = true := by decide +kernel
theorem start9T_ok : segment (cdf 9 g9T) start9T 1 1 = true := by decide +kernel

def faceT := curve 9 1 start9T hull9T
def stepT (s : ℕ) := 9 + s/200

theorem monoTa : segment faceT (later faceT) 3100 1 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``monoTa).isSome do throwError "missing checked theorem"
theorem monoTb : segment faceT (later faceT) 3100 3101 = true := by decide +kernel
theorem monoTc : segment faceT (later faceT) 2947 6201 = true := by decide +kernel

end
end Next60.Cost.Fraction
