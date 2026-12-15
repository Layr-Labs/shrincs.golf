import ShrincsGolfCandidate.Match.UnsentTab60S1

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def signTop9 := zeroRow 18446798701602677395 12 120 signTop1 signTop1

def signTop10g := grid Nat.mul 18446798701602677395 120 signTop3 signTop9

def signTop10f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 57963033719922881095497342 + x*(0 + x*(147835509989478824178650635 + x*(0 + x*(23234550304942813049944557 + x*(0 + x*(467638580717290775957106 + x*(0 + x*(1418792176766696785365 + x*(0 + x*(338978007180303761))))))))))
  let v := 0 + x*(143738036533808478494792145 + x*(0 + x*(66247602842703923073677317 + x*(0 + x*(3587607494496870994957660 + x*(0 + x*(31801187009601497834636 + x*(0 + x*(33764623305554047945)))))))))
  S + 687253354153 + (a - v) / d

def signTop10f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 41663382157230671119005427468794 + x*(10169843647461468499911837566105 + x*(917250242675050067395867538449 + x*(73123578038154664293025697100 + x*(0 + x*(134554274102338495843994655 + x*(0 + x*(12859718182509837166177 + x*(796274636056940075155 + x*(0 + x*(92471606008693148))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(169621466946993224550155626 + x*(0 + x*(1989421274791698471344694 + x*(0 + x*(0 + x*(15623538564124701082)))))))))
  S + 837543247520 + (a - v) / d

def signTop10f (x : ℕ) := cond (Nat.ble x 20) (signTop10f0 (x-0)) (signTop10f1 (x-20))

def signTop10hll : Hull :=
  (.fork 86 (.ray 18453915447912588094 2350053034174 35412575592642)
    (.fork 92 (.ray 18454058874496274106 2248344361898 31211760774538)
    (.ray 18454205166084261352 2151037570714 27355174764579)))
theorem signTop10hll_ok : signTop10hll.valid 4 signTop10g = true := by decide +kernel

def signTop10hlr : Hull :=
  (.fork 106 (.ray 18454345653499641094 2057942150248 34487490972991)
    (.fork 112 (.ray 18454427478178855169 2012916433943 27894413337010)
    (.ray 18454577340942930879 1925798800885 33595927192085)))
theorem signTop10hlr_ok : signTop10hlr.valid 4 signTop10g = true := by decide +kernel

def signTop10hl := Hull.fork 100 signTop10hll signTop10hlr
theorem signTop10hl_ok : signTop10hl.valid 4 signTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop10hll_ok, signTop10hlr_ok⟩

def signTop10hrl : Hull :=
  (.fork 122 (.ray 18454776135986528385 1822184591671 27532246143111)
    (.fork 128 (.ray 18454928571318869687 1743321701019 28372374510551)
    (.ray 18455049539554572019 1686422590301 22541423294610)))
theorem signTop10hrl_ok : signTop10hrl.valid 4 signTop10g = true := by decide +kernel

def signTop10hrr : Hull :=
  (.fork 145 (.ray 18455164301586256639 1631380571593 26354308291148)
    (.fork 154 (.ray 18455289168578112652 1578135032511 23978641433748)
    (.ray 18455412312502167026 1526627338957 27197096945062)))
theorem signTop10hrr_ok : signTop10hrr.valid 4 signTop10g = true := by decide +kernel

def signTop10hr := Hull.fork 135 signTop10hrl signTop10hrr
theorem signTop10hr_ok : signTop10hr.valid 4 signTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop10hrl_ok, signTop10hrr_ok⟩

def signTop10h := Hull.fork 117 signTop10hl signTop10hr
theorem signTop10h_ok : signTop10h.valid 4 signTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop10hl_ok, signTop10hr_ok⟩

def signTop10face := curve 4 80 signTop10f signTop10h

def signTop10 := row signTop10face 158
theorem signTop10cdf1 : segment (cdf 4 signTop10g) signTop10f 32 1 = true := by decide +kernel
theorem signTop10cdf33 : segment (cdf 4 signTop10g) signTop10f 32 33 = true := by decide +kernel
theorem signTop10cdf65 : segment (cdf 4 signTop10g) signTop10f 16 65 = true := by decide +kernel

def signTop11g := grid Nat.mul 18446798701602677395 158 signTop4 signTop10

def signTop11f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 44041704427615459803004462 + x*(0 + x*(128962139077887410986999763 + x*(0 + x*(21712740302081360341298121 + x*(0 + x*(379731840870540597319820 + x*(0 + x*(1069337855923267883241 + x*(0 + x*(283723699241231355))))))))))
  let v := 0 + x*(101225754982353598064588999 + x*(0 + x*(32736838580117986096360524 + x*(0 + x*(1808824567494157828341111 + x*(0 + x*(21947070655746273565355 + x*(0 + x*(26445430769259593365)))))))))
  S + 397319120851 + (a - v) / d

def signTop11f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 124661468331350839680719441621319 + x*(29281462661704270258956044036053 + x*(2857996831230985941016240766988 + x*(150628788561622248890283579668 + x*(4811895219714955147831547491 + x*(88217068047520582475891783 + x*(1276640846163820338594992 + x*(3859254948846791279220 + x*(80051529406531160875 + x*(0 + x*(977367951953733))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(288747532442838674)))))))))
  S + 75040713959 + (a - v) / d

def signTop11f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 179587295081613202711827828752311 + x*(40833966920040258817151466008437 + x*(3844772232535050007388700750240 + x*(193467618843378334779515226292 + x*(6209168612119653934848046859 + x*(81810773969908893614730545 + x*(2594656153091693502215341 + x*(0 + x*(0 + x*(18560566245501888605)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(15549709943838802995304 + x*(263599863981399682600 + x*(0 + x*(187680740348459936))))))))))
  S + 318577034794 + (a - v) / d

def signTop11f (x : ℕ) := cond (Nat.ble x 20) (signTop11f0 (x-0)) (cond (Nat.ble x 120) (signTop11f1 (x-20)) (signTop11f2 (x-120)))

def signTop11h : Hull :=
  (.fork 184 (.ray 18470338219630936386 1448010438889 44217613208928)
    (.fork 200 (.ray 18470525223664969524 1416329418497 40493415737616)
    (.ray 18470914998865842154 1355031659440 42544332601510)))
theorem signTop11h_ok : signTop11h.valid 5 signTop11g = true := by decide +kernel

def signTop11face := curve 5 160 signTop11f signTop11h

def signTop11 := row signTop11face 208
theorem signTop11cdf1 : segment (cdf 5 signTop11g) signTop11f 32 1 = true := by decide +kernel
theorem signTop11cdf33 : segment (cdf 5 signTop11g) signTop11f 32 33 = true := by decide +kernel
theorem signTop11cdf65 : segment (cdf 5 signTop11g) signTop11f 32 65 = true := by decide +kernel
theorem signTop11cdf97 : segment (cdf 5 signTop11g) signTop11f 32 97 = true := by decide +kernel
theorem signTop11cdf129 : segment (cdf 5 signTop11g) signTop11f 32 129 = true := by decide +kernel

def signTop12g := grid Nat.mul 18446798701602677395 208 signTop5 signTop11

def signTop12f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 82208002000463715695398111 + x*(0 + x*(264594506600179369183681740 + x*(0 + x*(45495254564703280013121650 + x*(0 + x*(742367247873702924076297 + x*(0 + x*(2040319042297490934805 + x*(0 + x*(545659458921631757))))))))))
  let v := 0 + x*(178235832107219060726834774 + x*(0 + x*(44629765885452654617610369 + x*(0 + x*(2792760311871608772255961 + x*(0 + x*(41160568161310460405907 + x*(0 + x*(50675901974070443748)))))))))
  S + 736854400262 + (a - v) / d

def signTop12f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 296419487824390286193684555598947 + x*(68590436036957349506418477907450 + x*(6574631757890615112585408184498 + x*(340043675063558761537957959622 + x*(10558548664493882912275845529 + x*(193715488439042824666435397 + x*(2460178792010962952161123 + x*(11797147675434417159717 + x*(107624233854128144370 + x*(0 + x*(1074001372354913))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(269251321067464701)))))))))
  S + 92599816044 + (a - v) / d

def signTop12f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 374451272896261654137113384630951 + x*(84913297022809281831359366313412 + x*(7955312296081059110452970496886 + x*(401441062902979986248535249301 + x*(12111981179331211904267073215 + x*(226584763981121986829314298 + x*(1424155830840033971148508 + x*(101467104091351483162875 + x*(0 + x*(62624888734938615594)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3179777802646065670658 + x*(0 + x*(463454796395556140))))))))))
  S + 450508002919 + (a - v) / d

def signTop12f (x : ℕ) := cond (Nat.ble x 20) (signTop12f0 (x-0)) (cond (Nat.ble x 120) (signTop12f1 (x-20)) (signTop12f2 (x-120)))

def signTop12hlll : Hull :=
  (.fork 170 (.ray 18500549373220415658 1809062253581 44367859560541)
    (.ray 18500974124881207664 1730767288659 43931965429135))
theorem signTop12hlll_ok : signTop12hlll.valid 5 signTop12g = true := by decide +kernel

def signTop12hllr : Hull :=
  (.fork 193 (.ray 18501404077370289058 1655860875744 47051568835270)
    (.fork 203 (.ray 18501733733836248740 1601816340392 48069023141976)
    (.ray 18502178566643389405 1532490835460 52302811250771)))
theorem signTop12hllr_ok : signTop12hllr.valid 5 signTop12g = true := by decide +kernel

def signTop12hll := Hull.fork 181 signTop12hlll signTop12hllr
theorem signTop12hll_ok : signTop12hll.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hlll_ok, signTop12hllr_ok⟩

def signTop12hlrl : Hull :=
  (.fork 230 (.ray 18502642607197352189 1466165690502 46185563574247)
    (.fork 245 (.ray 18503117926415503448 1402711052011 37040679021580)
    (.ray 18503476432868267434 1356928904398 34029297447291)))
theorem signTop12hlrl_ok : signTop12hlrl.valid 5 signTop12g = true := by decide +kernel

def signTop12hlrr : Hull :=
  (.fork 269 (.ray 18503837962449720059 1312641009673 33271529827876)
    (.fork 283 (.ray 18504202798417126112 1269798597915 34936092072587)
    (.ray 18504576261268071492 1228354490973 33751116073516)))
theorem signTop12hlrr_ok : signTop12hlrr.valid 5 signTop12g = true := by decide +kernel

def signTop12hlr := Hull.fork 256 signTop12hlrl signTop12hlrr
theorem signTop12hlr_ok : signTop12hlr.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hlrl_ok, signTop12hlrr_ok⟩

def signTop12hl := Hull.fork 216 signTop12hll signTop12hlr
theorem signTop12hl_ok : signTop12hl.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hll_ok, signTop12hlr_ok⟩

def signTop12hrll : Hull :=
  (.fork 312 (.ray 18504950893832334088 1188263050511 37551440244120)
    (.fork 328 (.ray 18505334876457109608 1149480127754 38321756505454)
    (.ray 18505724909090962666 1111963014866 39578431061991)))
theorem signTop12hrll_ok : signTop12hrll.valid 5 signTop12g = true := by decide +kernel

def signTop12hrlr : Hull :=
  (.fork 361 (.ray 18506128395146398896 1075670397927 33351668709135)
    (.fork 379 (.ray 18506535148682760138 1040562311433 30029685708234)
    (.ray 18506946547563441130 1006600094286 28718346455738)))
theorem signTop12hrlr_ok : signTop12hrlr.valid 5 signTop12g = true := by decide +kernel

def signTop12hrl := Hull.fork 344 signTop12hrll signTop12hrlr
theorem signTop12hrl_ok : signTop12hrl.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hrll_ok, signTop12hrlr_ok⟩

def signTop12hrrl : Hull :=
  (.fork 420 (.ray 18507364880427557823 973746347224 27611549402358)
    (.fork 442 (.ray 18507789214724747246 941964891633 28407383952960)
    (.ray 18508219556364363664 911220729710 31909585780380)))
theorem signTop12hrrl_ok : signTop12hrrl.valid 5 signTop12g = true := by decide +kernel

def signTop12hrrr : Hull :=
  (.fork 494 (.ray 18508661272810720291 881480005920 33687357206283)
    (.fork 522 (.ray 18509121437615242264 852709969717 26670681168085)
    (.ray 18509587628911654905 824878939478 24602200065433)))
theorem signTop12hrrr_ok : signTop12hrrr.valid 5 signTop12g = true := by decide +kernel

def signTop12hrr := Hull.fork 467 signTop12hrrl signTop12hrrr
theorem signTop12hrr_ok : signTop12hrr.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hrrl_ok, signTop12hrrr_ok⟩

def signTop12hr := Hull.fork 399 signTop12hrl signTop12hrr
theorem signTop12hr_ok : signTop12hr.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hrl_ok, signTop12hrr_ok⟩

def signTop12h := Hull.fork 297 signTop12hl signTop12hr
theorem signTop12h_ok : signTop12h.valid 5 signTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop12hl_ok, signTop12hr_ok⟩

def signTop12face := curve 5 160 signTop12f signTop12h

def signTop12 := row signTop12face 546
theorem signTop12cdf1 : segment (cdf 5 signTop12g) signTop12f 32 1 = true := by decide +kernel
theorem signTop12cdf33 : segment (cdf 5 signTop12g) signTop12f 32 33 = true := by decide +kernel
theorem signTop12cdf65 : segment (cdf 5 signTop12g) signTop12f 32 65 = true := by decide +kernel
theorem signTop12cdf97 : segment (cdf 5 signTop12g) signTop12f 32 97 = true := by decide +kernel
theorem signTop12cdf129 : segment (cdf 5 signTop12g) signTop12f 32 129 = true := by decide +kernel

def signTop13g := grid Nat.mul 18446798701602677395 120 signTop9 signTop9

def signTop13f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 49081392666619203547668533 + x*(0 + x*(127986612985382887609112241 + x*(0 + x*(21068171525244192350679028 + x*(0 + x*(449702050295633444092532 + x*(0 + x*(1377627413183259009586 + x*(0 + x*(301867728689750195))))))))))
  let v := 0 + x*(124810083390815023573417329 + x*(0 + x*(62757095510798314978518883 + x*(0 + x*(3582734860681922444928562 + x*(0 + x*(31461494419761421840441 + x*(0 + x*(31809869024142504072)))))))))
  S + 418678036396 + (a - v) / d

def signTop13f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 24104513774905887561624098946389 + x*(6346314956970480959858109869456 + x*(374590428245817272956200303308 + x*(91522339626053073007163988002 + x*(0 + x*(515725004597569971503120499 + x*(0 + x*(497368173928986714151788 + x*(0 + x*(51373865368867520664)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(6059486337346766752126965173 + x*(0 + x*(19935273378117298931618099 + x*(0 + x*(6988104894868376830943 + x*(0 + x*(145142322836180952))))))))))
  S + 1672182855067 + (a - v) / d

def signTop13f (x : ℕ) := cond (Nat.ble x 20) (signTop13f0 (x-0)) (signTop13f1 (x-20))

def signTop13hll : Hull :=
  (.fork 85 (.ray 18450755947532165514 2009025991925 26726121522647)
    (.fork 91 (.ray 18450842567160432666 1943454736613 28236577948026)
    (.ray 18450930767633341603 1880023617636 31091991876409)))
theorem signTop13hll_ok : signTop13hll.valid 4 signTop13g = true := by decide +kernel

def signTop13hlr : Hull :=
  (.fork 104 (.ray 18451059547597159219 1798657493886 28288006470160)
    (.fork 110 (.ray 18451157354206300354 1739952315245 27784114171784)
    (.ray 18451286227186308176 1664648380723 30933545141885)))
theorem signTop13hlr_ok : signTop13hlr.valid 4 signTop13g = true := by decide +kernel

def signTop13hl := Hull.fork 97 signTop13hll signTop13hlr
theorem signTop13hl_ok : signTop13hl.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hll_ok, signTop13hlr_ok⟩

def signTop13hrl : Hull :=
  (.fork 119 (.ray 18451644535145332306 1473946500167 22129374832216)
    (.fork 126 (.ray 18451767125539669066 1410155113607 20298686714412)
    (.ray 18451857481125798857 1364130004248 21839552335701)))
theorem signTop13hrl_ok : signTop13hrl.valid 4 signTop13g = true := by decide +kernel

def signTop13hrr : Hull :=
  (.fork 145 (.ray 18451953901361335555 1319607077643 20770669514809)
    (.fork 155 (.ray 18452049838332066350 1276537305052 24357374740882)
    (.ray 18452156153427544613 1234873257956 20924012078731)))
theorem signTop13hrr_ok : signTop13hrr.valid 4 signTop13g = true := by decide +kernel

def signTop13hr := Hull.fork 135 signTop13hrl signTop13hrr
theorem signTop13hr_ok : signTop13hr.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hrl_ok, signTop13hrr_ok⟩

def signTop13h := Hull.fork 115 signTop13hl signTop13hr
theorem signTop13h_ok : signTop13h.valid 4 signTop13g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop13hl_ok, signTop13hr_ok⟩

def signTop13face := curve 4 80 signTop13f signTop13h

def signTop13 := row signTop13face 158
theorem signTop13cdf1 : segment (cdf 4 signTop13g) signTop13f 32 1 = true := by decide +kernel
theorem signTop13cdf33 : segment (cdf 4 signTop13g) signTop13f 32 33 = true := by decide +kernel
theorem signTop13cdf65 : segment (cdf 4 signTop13g) signTop13f 16 65 = true := by decide +kernel

def signTop14g := grid Nat.mul 18446798701602677395 158 signTop13 signTop13

def signTop14f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 30322321819489780294498919 + x*(0 + x*(82954797525749738610164946 + x*(0 + x*(13655827252194005463054436 + x*(0 + x*(247657298735374148381504 + x*(0 + x*(676476603753692423082 + x*(0 + x*(170400192521331293))))))))))
  let v := 0 + x*(72238701430397343934733006 + x*(0 + x*(26471619805774973045453598 + x*(0 + x*(1368332430036810556585192 + x*(0 + x*(14309383199429703807524 + x*(0 + x*(16273157631649778102)))))))))
  S + 265614119094 + (a - v) / d

def signTop14f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 70449386577347089036661908865706 + x*(16828446324845782790444135827567 + x*(1672807045814075599985240698377 + x*(90218338747391137972760210021 + x*(2882894606543123043104928885 + x*(55772263025767062011346182 + x*(841409770897821871977695 + x*(1010389125647487063573 + x*(82042385723878713025 + x*(0 + x*(1233598089593802))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(396343668612789518)))))))))
  S + 62925523495 + (a - v) / d

def signTop14f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 114997372530103587590368842822582 + x*(26215831617329866703650905963434 + x*(2479961188345236545547826073908 + x*(124659394257924471274132627041 + x*(4176130793493943856739020710 + x*(42356949626849029146301928 + x*(2343617011622836103955810 + x*(0 + x*(0 + x*(13998574509760936932)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(26682285504695681474366 + x*(10048937768708989358 + x*(0 + x*(155676271525049288))))))))))
  S + 299198366841 + (a - v) / d

def signTop14f (x : ℕ) := cond (Nat.ble x 20) (signTop14f0 (x-0)) (cond (Nat.ble x 120) (signTop14f1 (x-20)) (signTop14f2 (x-120)))

def signTop14h : Hull :=
  (.fork 182 (.ray 18460404520143588615 1309477764301 36150517059047)
    (.fork 203 (.ray 18460568487032951553 1280827700296 36497525400875)
    (.ray 18461017396691115317 1211915024037 33599030247804)))
theorem signTop14h_ok : signTop14h.valid 5 signTop14g = true := by decide +kernel

def signTop14face := curve 5 160 signTop14f signTop14h

def signTop14 := row signTop14face 208
theorem signTop14cdf1 : segment (cdf 5 signTop14g) signTop14f 32 1 = true := by decide +kernel
theorem signTop14cdf33 : segment (cdf 5 signTop14g) signTop14f 32 33 = true := by decide +kernel
theorem signTop14cdf65 : segment (cdf 5 signTop14g) signTop14f 32 65 = true := by decide +kernel
theorem signTop14cdf97 : segment (cdf 5 signTop14g) signTop14f 32 97 = true := by decide +kernel
theorem signTop14cdf129 : segment (cdf 5 signTop14g) signTop14f 32 129 = true := by decide +kernel

def signTop15g := grid Nat.mul 18446798701602677395 208 signTop14 signTop14

def signTop15f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 60654255919715109272563347 + x*(0 + x*(176834101019814791944574231 + x*(0 + x*(29827498616480788866633778 + x*(0 + x*(524356193607340234535153 + x*(0 + x*(1504715694015166725972 + x*(0 + x*(404567846139865034))))))))))
  let v := 0 + x*(139630015869612249675524579 + x*(0 + x*(45609057474094417866350321 + x*(0 + x*(2518455317249192032734378 + x*(0 + x*(30811440115639931636323 + x*(0 + x*(37518964311375726674)))))))))
  S + 552548542910 + (a - v) / d

def signTop15f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 167305193343256690946396535326223 + x*(39174406625755667514089606823530 + x*(3807069359106638978405288646002 + x*(199671639550435741946250373780 + x*(6327710897043391720938232544 + x*(116805589105145515618755940 + x*(1578194614773211174866188 + x*(6656558499164430116544 + x*(82462405316007016163 + x*(0 + x*(948144923033883))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(251743374977118657)))))))))
  S + 80190238713 + (a - v) / d

def signTop15f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 233047548551251230497850049846811 + x*(52956861647214355332960068774897 + x*(4976880989453941767674060286003 + x*(251924911494219109599632637791 + x*(7668923080798908951351643710 + x*(145199539013981276006156817 + x*(669874210793808939980572 + x*(86149041662761636711461 + x*(0 + x*(55774095386260943836)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2841908645953306863561 + x*(0 + x*(413153066261359968))))))))))
  S + 405938103531 + (a - v) / d

def signTop15f (x : ℕ) := cond (Nat.ble x 20) (signTop15f0 (x-0)) (cond (Nat.ble x 120) (signTop15f1 (x-20)) (signTop15f2 (x-120)))

def signTop15hlll : Hull :=
  (.fork 170 (.ray 18478588185686311853 1585900943124 37492439729458)
    (.ray 18478960504423190653 1517264245594 38451350181325))
theorem signTop15hlll_ok : signTop15hlll.valid 5 signTop15g = true := by decide +kernel

def signTop15hllr : Hull :=
  (.fork 196 (.ray 18479339877360940613 1451598096929 41926189245245)
    (.fork 210 (.ray 18479728193107861386 1388773933827 46491499508000)
    (.ray 18480137090771817167 1328668757115 40458523626192)))
theorem signTop15hllr_ok : signTop15hllr.valid 5 signTop15g = true := by decide +kernel

def signTop15hll := Hull.fork 183 signTop15hlll signTop15hllr
theorem signTop15hll_ok : signTop15hll.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hlll_ok, signTop15hllr_ok⟩

def signTop15hlrl : Hull :=
  (.fork 236 (.ray 18480450709217826389 1285303226431 34915722843132)
    (.fork 252 (.ray 18480872600517129863 1229676190474 32286542474195)
    (.ray 18481195889887057958 1189541611947 30208263191020)))
theorem signTop15hlrl_ok : signTop15hlrl.valid 5 signTop15g = true := by decide +kernel

def signTop15hlrr : Hull :=
  (.fork 280 (.ray 18481522504257192659 1150716959078 30948908561361)
    (.fork 295 (.ray 18481856462881413048 1113159478080 30735525832804)
    (.ray 18482194490845006203 1076827810579 33081203369238)))
theorem signTop15hlrr_ok : signTop15hlrr.valid 5 signTop15g = true := by decide +kernel

def signTop15hlr := Hull.fork 266 signTop15hlrl signTop15hlrr
theorem signTop15hlr_ok : signTop15hlr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hlrl_ok, signTop15hlrr_ok⟩

def signTop15hl := Hull.fork 224 signTop15hll signTop15hlr
theorem signTop15hl_ok : signTop15hl.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hll_ok, signTop15hlr_ok⟩

def signTop15hrll : Hull :=
  (.fork 328 (.ray 18482538509787966795 1041681948067 36354435251722)
    (.ray 18482896137211692380 1007683187849 32921346352253))
theorem signTop15hrll_ok : signTop15hrll.valid 5 signTop15g = true := by decide +kernel

def signTop15hrlr : Hull :=
  (.fork 363 (.ray 18483261052868146542 974794090421 28521230855512)
    (.fork 382 (.ray 18483629969750593539 942978438241 26773600570695)
    (.ray 18484005869652437239 912201195848 25178482860105)))
theorem signTop15hrlr_ok : signTop15hrlr.valid 5 signTop15g = true := by decide +kernel

def signTop15hrl := Hull.fork 345 signTop15hrll signTop15hrlr
theorem signTop15hrl_ok : signTop15hrl.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrll_ok, signTop15hrlr_ok⟩

def signTop15hrrl : Hull :=
  (.fork 425 (.ray 18484386989194194701 882428471279 26011652670290)
    (.fork 450 (.ray 18484776089677008676 853627478750 27250715147327)
    (.ray 18485172459292425631 825766502548 30508338162146)))
theorem signTop15hrrl_ok : signTop15hrrl.valid 5 signTop15g = true := by decide +kernel

def signTop15hrrr : Hull :=
  (.fork 504 (.ray 18485586047900131563 798814862109 26434593491379)
    (.fork 535 (.ray 18486008421371463666 772742878232 23570372512564)
    (.ray 18486441114255554050 747521840394 22321393546495)))
theorem signTop15hrrr_ok : signTop15hrrr.valid 5 signTop15g = true := by decide +kernel

def signTop15hrr := Hull.fork 477 signTop15hrrl signTop15hrrr
theorem signTop15hrr_ok : signTop15hrr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrrl_ok, signTop15hrrr_ok⟩

def signTop15hr := Hull.fork 403 signTop15hrl signTop15hrr
theorem signTop15hr_ok : signTop15hr.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hrl_ok, signTop15hrr_ok⟩

def signTop15h := Hull.fork 311 signTop15hl signTop15hr
theorem signTop15h_ok : signTop15h.valid 5 signTop15g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop15hl_ok, signTop15hr_ok⟩

def signTop15face := curve 5 160 signTop15f signTop15h

def signTop15 := row signTop15face 546
theorem signTop15cdf1 : segment (cdf 5 signTop15g) signTop15f 32 1 = true := by decide +kernel
theorem signTop15cdf33 : segment (cdf 5 signTop15g) signTop15f 32 33 = true := by decide +kernel
theorem signTop15cdf65 : segment (cdf 5 signTop15g) signTop15f 32 65 = true := by decide +kernel
theorem signTop15cdf97 : segment (cdf 5 signTop15g) signTop15f 32 97 = true := by decide +kernel
theorem signTop15cdf129 : segment (cdf 5 signTop15g) signTop15f 32 129 = true := by decide +kernel


end
end Next60.Cost.Fraction
