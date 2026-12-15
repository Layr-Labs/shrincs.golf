import ShrincsGolfCandidate.Match.UnsentTab60Base

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost Mart Finset
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000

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
theorem start5Hd : segment (cdf 5 g5H) start5H 35 121 = true := by decide +kernel
theorem start7H_ok : segment (cdf 7 g7H) start7H 1 1 = true := by decide +kernel
theorem start8H_ok : segment (cdf 8 g8H) start8H 1 1 = true := by decide +kernel
theorem start9H_ok : segment (cdf 9 g9H) start9H 1 1 = true := by decide +kernel

def face9 := curve 9 1 start9H hull9H

theorem mono9a : segment face9 (later face9) 3000 1 = true := by decide +kernel
theorem mono9b : segment face9 (later face9) 3000 3001 = true := by decide +kernel
theorem mono9c : segment face9 (later face9) 2734 6001 = true := by decide +kernel

theorem major9 : Major 8735 out9H face9 := by
  refine major_row (by decide) ?_
  intro j hj hu
  by_cases a : j < 3001
  · exact segment_ok mono9a j hj a
  by_cases b : j < 6001
  · exact segment_ok mono9b j (by omega) b
  · exact segment_ok mono9c j (by omega) hu
theorem rootHT0 : sparseTest rate (2*8735) face9 face9 rootStep
    (tilt (params 0)) 1146 (params 0).R0 = true := by decide +kernel

theorem upper0 {z : ℝ} (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S)
    (hu : z * S ≤ rate) :
    Bounds 5 147 385 z first5 first5 out5H ∧
    Bounds 7 385 833 z out5H out5H out7H ∧
    Bounds 8 833 2222 z out7H out7H out8H ∧
    Bounds 9 2222 8735 z out8H out8H out9H ∧
    RootPay (params 0) z out9H out9H := by
  have t : Tb first5 := (row_ok _ _).1
  have l : 147 < first5.length := by rw [first5, (row_ok _ _).2.1]; decide
  have p : Bounds 5 147 385 z first5 first5 out5H := by
    refine curve_ok hz hu t t (by decide) l l hull5H_ok ?_
    intro i hi he
    by_cases a : i < 41
    · exact segment_ok start5Ha i hi a
    by_cases b : i < 81
    · exact segment_ok start5Hb i (by omega) b
    by_cases c : i < 121
    · exact segment_ok start5Hc i (by omega) c
    · exact segment_ok start5Hd i (by omega) (by omega)
  have q : Bounds 7 385 833 z out5H out5H out7H :=
    curve_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1 hull7H_ok
      (fun i a b => segment_ok start7H_ok i a (by omega))
  have r : Bounds 8 833 2222 z out7H out7H out8H :=
    curve_ok hz hu q.1 q.1 (by decide) q.2.1 q.2.1 hull8H_ok
      (fun i a b => segment_ok start8H_ok i a (by omega))
  have u : Bounds 9 2222 8735 z out8H out8H out9H :=
    curve_ok hz hu r.1 r.1 (by decide) r.2.1 r.2.1 hull9H_ok
      (fun i a b => segment_ok start9H_ok i a (by omega))
  exact ⟨p,q,r,u,sparse_pay (params_ok 0 (by decide)).1 hz lo hu major9 major9
    (by decide) (by decide) u.1.1 u.1.1 u.2.1 u.2.1 rootHT0⟩

end
end Next60.Cost.Fraction
