import ShrincsGolfCandidate.Match.UnsentTab60S1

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


end
end Next60.Cost.Fraction
