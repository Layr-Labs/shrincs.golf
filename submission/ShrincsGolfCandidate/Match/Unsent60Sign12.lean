-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Sign7

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def signTop8g := grid Nat.mul 18446798701602677395 1501 signTop7 signTop7

def signTop8f (_ : ℕ) := 18682310959336106428

def signTop8hllll : Hull :=
  (.fork 2 (.ray 18686253666860365993 19145942145887 951512957993550)
    (.ray 18688909849705749286 13892141511312 885167102415407))
theorem signTop8hllll_ok : signTop8hllll.valid 8 signTop8g = true := by decide +kernel

def signTop8hlllrl : Hull :=
  (.ray 18693247022266924604 9124903478413 925335874598191)
theorem signTop8hlllrl_ok : signTop8hlllrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlllrr : Hull :=
  (.fork 11 (.ray 18697951135111202705 6264727623368 1016592390229089)
    (.ray 18703238440186443490 4495633942085 554374480154953))
theorem signTop8hlllrr_ok : signTop8hlllrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hlllr := Hull.fork 7 signTop8hlllrl signTop8hlllrr
theorem signTop8hlllr_ok : signTop8hlllr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlllrl_ok, signTop8hlllrr_ok⟩

def signTop8hlll := Hull.fork 4 signTop8hllll signTop8hlllr
theorem signTop8hlll_ok : signTop8hlll.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hllll_ok, signTop8hlllr_ok⟩

def signTop8hllrl : Hull :=
  (.fork 23 (.ray 18707995213425144817 3372054017231 295216150755888)
    (.ray 18712461654433882724 2614623918323 227175168449666))
theorem signTop8hllrl_ok : signTop8hllrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hllrrl : Hull :=
  (.ray 18716869260557777711 2072675688119 185287821680294)
theorem signTop8hllrrl_ok : signTop8hllrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hllrrr : Hull :=
  (.fork 64 (.ray 18722121870448406173 1607111689609 244286364934778)
    (.ray 18727300819288958323 1288166177408 232046726884662))
theorem signTop8hllrrr_ok : signTop8hllrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hllrr := Hull.fork 45 signTop8hllrrl signTop8hllrrr
theorem signTop8hllrr_ok : signTop8hllrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hllrrl_ok, signTop8hllrrr_ok⟩

def signTop8hllr := Hull.fork 32 signTop8hllrl signTop8hllrr
theorem signTop8hllr_ok : signTop8hllr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hllrl_ok, signTop8hllrr_ok⟩

def signTop8hll := Hull.fork 16 signTop8hlll signTop8hllr
theorem signTop8hll_ok : signTop8hll.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlll_ok, signTop8hllr_ok⟩

def signTop8hlrll : Hull :=
  (.fork 115 (.ray 18732215844775434622 1067354902298 131470095672942)
    (.ray 18737607163052626701 884394038160 103898854915978))
theorem signTop8hlrll_ok : signTop8hlrll.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrlrl : Hull :=
  (.ray 18744471967259449341 701080567942 90814710898448)
theorem signTop8hlrlrl_ok : signTop8hlrlrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrlrr : Hull :=
  (.fork 245 (.ray 18749920259855759043 587365718448 114877912724462)
    (.ray 18755922163758840308 492095349641 85923055317287))
theorem signTop8hlrlrr_ok : signTop8hlrlrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrlr := Hull.fork 188 signTop8hlrlrl signTop8hlrlrr
theorem signTop8hlrlr_ok : signTop8hlrlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrlrl_ok, signTop8hlrlrr_ok⟩

def signTop8hlrl := Hull.fork 147 signTop8hlrll signTop8hlrlr
theorem signTop8hlrl_ok : signTop8hlrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrll_ok, signTop8hlrlr_ok⟩

def signTop8hlrrl : Hull :=
  (.fork 398 (.ray 18761998983799167059 416863273778 57880233625085)
    (.ray 18768080872201177103 357060424720 60143578593783))
theorem signTop8hlrrl_ok : signTop8hlrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrrrl : Hull :=
  (.ray 18774646340907389871 305836841287 56685997248208)
theorem signTop8hlrrrl_ok : signTop8hlrrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrrrr : Hull :=
  (.fork 759 (.ray 18781742973484263235 261961749365 39856463388709)
    (.ray 18786050250820231336 239777382374 39806639627470))
theorem signTop8hlrrrr_ok : signTop8hlrrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hlrrr := Hull.fork 631 signTop8hlrrrl signTop8hlrrrr
theorem signTop8hlrrr_ok : signTop8hlrrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrrrl_ok, signTop8hlrrrr_ok⟩

def signTop8hlrr := Hull.fork 501 signTop8hlrrl signTop8hlrrr
theorem signTop8hlrr_ok : signTop8hlrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrrl_ok, signTop8hlrrr_ok⟩

def signTop8hlr := Hull.fork 315 signTop8hlrl signTop8hlrr
theorem signTop8hlr_ok : signTop8hlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hlrl_ok, signTop8hlrr_ok⟩

def signTop8hl := Hull.fork 86 signTop8hll signTop8hlr
theorem signTop8hl_ok : signTop8hl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hll_ok, signTop8hlr_ok⟩

def signTop8hrlll : Hull :=
  (.fork 951 (.ray 18789412254145713175 224380940639 45130653487286)
    (.ray 18793482062780371875 207663421619 45178262468721))
theorem signTop8hrlll_ok : signTop8hrlll.valid 8 signTop8g = true := by decide +kernel

def signTop8hrllrl : Hull :=
  (.ray 18797123085239804414 194329062308 46177528476031)
theorem signTop8hrllrl_ok : signTop8hrllrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrllrr : Hull :=
  (.fork 1326 (.ray 18800889636489216028 181850920894 31002307771681)
    (.ray 18805487225031582661 168302104224 30488195481863))
theorem signTop8hrllrr_ok : signTop8hrllrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrllr := Hull.fork 1175 signTop8hrllrl signTop8hrllrr
theorem signTop8hrllr_ok : signTop8hrllr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrllrl_ok, signTop8hrllrr_ok⟩

def signTop8hrll := Hull.fork 1067 signTop8hrlll signTop8hrllr
theorem signTop8hrll_ok : signTop8hrll.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrlll_ok, signTop8hrllr_ok⟩

def signTop8hrlrl : Hull :=
  (.fork 1653 (.ray 18809539169154007324 157495190262 40826175305913)
    (.ray 18814515689431502010 145760999152 27850354905995))
theorem signTop8hrlrl_ok : signTop8hrlrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrlrrl : Hull :=
  (.ray 18818210062784992855 137918585575 26919948389516)
theorem signTop8hrlrrl_ok : signTop8hrlrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrlrrr : Hull :=
  (.fork 2256 (.ray 18822772393889510422 129062639924 26412041557653)
    (.ray 18827556360998641001 120775346952 28280969843047))
theorem signTop8hrlrrr_ok : signTop8hrlrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrlrr := Hull.fork 2013 signTop8hrlrrl signTop8hrlrrr
theorem signTop8hrlrr_ok : signTop8hrlrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrlrrl_ok, signTop8hrlrrr_ok⟩

def signTop8hrlr := Hull.fork 1840 signTop8hrlrl signTop8hrlrr
theorem signTop8hrlr_ok : signTop8hrlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrlrl_ok, signTop8hrlrr_ok⟩

def signTop8hrl := Hull.fork 1469 signTop8hrll signTop8hrlr
theorem signTop8hrl_ok : signTop8hrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrll_ok, signTop8hrlr_ok⟩

def signTop8hrrll : Hull :=
  (.fork 2739 (.ray 18831656225444005313 114277242342 25084058510105)
    (.ray 18836801907688483716 106939340469 23827136562801))
theorem signTop8hrrll_ok : signTop8hrrll.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrlrl : Hull :=
  (.ray 18841228243589233788 101185657793 23045719562913)
theorem signTop8hrrlrl_ok : signTop8hrrlrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrlrr : Hull :=
  (.fork 3680 (.ray 18846757008567361949 94688384910 26170960872425)
    (.ray 18851561026233367615 89593843300 20478938040077))
theorem signTop8hrrlrr_ok : signTop8hrrlrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrlr := Hull.fork 3326 signTop8hrrlrl signTop8hrrlrr
theorem signTop8hrrlr_ok : signTop8hrrlr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrlrl_ok, signTop8hrrlrr_ok⟩

def signTop8hrrl := Hull.fork 3005 signTop8hrrll signTop8hrrlr
theorem signTop8hrrl_ok : signTop8hrrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrll_ok, signTop8hrrlr_ok⟩

def signTop8hrrrll : Hull :=
  (.ray 18856507026951421896 84773404519 18584834681768)
theorem signTop8hrrrll_ok : signTop8hrrrll.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrlr : Hull :=
  (.fork 4732 (.ray 18860606357683915690 81104470119 21491719992647)
    (.ray 18865891972095921816 76740787095 21095802632095))
theorem signTop8hrrrlr_ok : signTop8hrrrlr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrl := Hull.fork 4368 signTop8hrrrll signTop8hrrrlr
theorem signTop8hrrrl_ok : signTop8hrrrl.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrrll_ok, signTop8hrrrlr_ok⟩

def signTop8hrrrrl : Hull :=
  (.ray 18870261264777942154 73419498830 16886317429144)
theorem signTop8hrrrrl_ok : signTop8hrrrrl.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrrr : Hull :=
  (.fork 6681 (.ray 18880624133042495536 66462709152 17093184740649)
    (.ray 18889094433750680217 61510899960 15090660014102))
theorem signTop8hrrrrr_ok : signTop8hrrrrr.valid 8 signTop8g = true := by decide +kernel

def signTop8hrrrr := Hull.fork 5819 signTop8hrrrrl signTop8hrrrrr
theorem signTop8hrrrr_ok : signTop8hrrrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrrrl_ok, signTop8hrrrrr_ok⟩

def signTop8hrrr := Hull.fork 5134 signTop8hrrrl signTop8hrrrr
theorem signTop8hrrr_ok : signTop8hrrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrrl_ok, signTop8hrrrr_ok⟩

def signTop8hrr := Hull.fork 4007 signTop8hrrl signTop8hrrr
theorem signTop8hrr_ok : signTop8hrr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrrl_ok, signTop8hrrr_ok⟩

def signTop8hr := Hull.fork 2463 signTop8hrl signTop8hrr
theorem signTop8hr_ok : signTop8hr.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hrl_ok, signTop8hrr_ok⟩

def signTop8h := Hull.fork 855 signTop8hl signTop8hr
theorem signTop8h_ok : signTop8h.valid 8 signTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop8hl_ok, signTop8hr_ok⟩

def signTop8face := curve 8 1 signTop8f signTop8h

def signTop8 := row signTop8face 7260
theorem signTop8cdf1 : segment (cdf 8 signTop8g) signTop8f 1 1 = true := by decide +kernel
theorem signTop8mono1 : segment signTop8face (later signTop8face) 2500 1 = true := by decide +kernel
theorem signTop8mono2501 : segment signTop8face (later signTop8face) 2500 2501 = true := by decide +kernel
theorem signTop8mono5001 : segment signTop8face (later signTop8face) 2259 5001 = true := by decide +kernel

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

end
end Next60.Cost.Fraction
