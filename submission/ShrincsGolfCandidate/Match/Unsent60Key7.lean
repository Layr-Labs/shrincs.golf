-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Sign

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

/-! Top tree at the key generation rate. -/

def keyTop0 := t0

def keyTop1 := zeroRow 18447261662779191468 5 12 keyTop0 keyTop0

def keyTop2 := zeroRow 18447261662779191468 12 114 keyTop1 keyTop1

def keyTop3g := grid Nat.mul 18447261662779191468 114 keyTop2 keyTop2

def keyTop3f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 465535179170843405351434195 + x*(0 + x*(1213942082230816178379309966 + x*(0 + x*(199829794855081774623779432 + x*(0 + x*(4265481247555125191366173 + x*(0 + x*(13066652840193761702900 + x*(0 + x*(2862824238486902243))))))))))
  let v := 0 + x*(1183831539027192368225124222 + x*(0 + x*(595277137873766979013568878 + x*(0 + x*(33983649933007081799895426 + x*(0 + x*(298415327324926322908610 + x*(0 + x*(301698251366871285804)))))))))
  S + 3969760168547 + (a - v) / d

def keyTop3f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 228586359424994548571272273588338 + x*(60193243699047185434682426031646 + x*(3549983899866714219654771765617 + x*(868839939717040167106241947309 + x*(0 + x*(4898428073412293550651277515 + x*(0 + x*(4724765701287959529332120 + x*(0 + x*(488066238414495492252)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(57565486890753357500695942147 + x*(0 + x*(189369769896080422011967166 + x*(0 + x*(66386695645357550031260 + x*(0 + x*(1378927729476331595))))))))))
  S + 15880712712425 + (a - v) / d

def keyTop3f (x : ℕ) := cond (Nat.ble x 20) (keyTop3f0 (x-0)) (keyTop3f1 (x-20))

def keyTop3hl : Hull :=
  (.fork 91 (.fork 85 (.ray 18484841735032912116 19042784553454 253634511745687)
    (.ray 18485662769168767973 18421259848037 273194135189229))
    (.fork 97 (.ray 18486505725640358743 17820020671679 297712585511306)
    (.ray 18487390600178236862 17238404938570 310310470607448)))
theorem keyTop3hl_ok : keyTop3hl.valid 4 keyTop3g = true := by decide +kernel

def keyTop3hr : Hull :=
  (.fork 114 (.fork 109 (.ray 18488345197448687542 16675772172273 273144408536563)
    (.ray 18489575631152320584 15954056269629 296514968838544))
    (.fork 117 (.ray 18492080790583298436 14602978716740 251701949647476)
    (.ray 18494134215664492030 13514982678577 228356279987014)))
theorem keyTop3hr_ok : keyTop3hr.valid 4 keyTop3g = true := by decide +kernel

def keyTop3h := Hull.fork 102 keyTop3hl keyTop3hr
theorem keyTop3h_ok : keyTop3h.valid 4 keyTop3g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop3hl_ok, keyTop3hr_ok⟩

def keyTop3face := curve 4 80 keyTop3f keyTop3h

def keyTop3 := row keyTop3face 120
theorem keyTop3cdf1 : segment (cdf 4 keyTop3g) keyTop3f 32 1 = true := by decide +kernel
theorem keyTop3cdf33 : segment (cdf 4 keyTop3g) keyTop3f 32 33 = true := by decide +kernel
theorem keyTop3cdf65 : segment (cdf 4 keyTop3g) keyTop3f 16 65 = true := by decide +kernel

def keyTop4g := grid Nat.mul 18447261662779191468 120 keyTop3 keyTop3

def keyTop4f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 696514419155353004157518400 + x*(0 + x*(1764052580358675481432144167 + x*(0 + x*(275407475502512098538975735 + x*(0 + x*(5643943409346704122150854 + x*(0 + x*(18440515064006865397506 + x*(0 + x*(5054960273012939923))))))))))
  let v := 0 + x*(1709470190932620639564652976 + x*(0 + x*(761799891561657819307859350 + x*(0 + x*(41629634672511678883826540 + x*(0 + x*(394108592394267350725091 + x*(0 + x*(467102007491217861015)))))))))
  S + 8558803894757 + (a - v) / d

def keyTop4f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 560416971238971950977210053558922 + x*(133466372679681010427640883853650 + x*(13230339488232396971488863681045 + x*(708907739580364119312116127632 + x*(24202233220932212804736437569 + x*(274471758796048624320376412 + x*(18054335262493386702406268 + x*(0 + x*(8381522852344133143958 + x*(0 + x*(307912189074203513))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(400263883640427522904186 + x*(0 + x*(78617766194640932720)))))))))
  S + 347743595513 + (a - v) / d

def keyTop4f (x : ℕ) := cond (Nat.ble x 20) (keyTop4f0 (x-0)) (keyTop4f1 (x-20))

def keyTop4hll : Hull :=
  (.fork 85 (.ray 18544713840246015709 25847864430872 321055411208714)
    (.fork 91 (.ray 18546249987853809637 24729186709899 297503400961946)
    (.ray 18547398880494742857 23922067328700 309586273059706)))
theorem keyTop4hll_ok : keyTop4hll.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hlr : Hull :=
  (.fork 101 (.ray 18548600022617516445 23141290977022 290637596731269)
    (.fork 106 (.ray 18549811623433747903 22385997862347 285259555121262)
    (.ray 18551029904261068685 21655356254350 298415486412421)))
theorem keyTop4hlr_ok : keyTop4hlr.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hl := Hull.fork 95 keyTop4hll keyTop4hlr
theorem keyTop4hl_ok : keyTop4hl.valid 4 keyTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop4hll_ok, keyTop4hlr_ok⟩

def keyTop4hrl : Hull :=
  (.fork 118 (.ray 18552273187170229646 20948561568998 312801725475351)
    (.fork 125 (.ray 18553529940423504598 20264835482535 341636964098517)
    (.ray 18554841025767290331 19603425074395 345142547157708)))
theorem keyTop4hrl_ok : keyTop4hrl.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hrr : Hull :=
  (.fork 146 (.fork 138 (.ray 18556245251547465715 18963601998083 277815113758470)
    (.ray 18557616473109160685 18344661679118 270958960162022))
    (.fork 155 (.ray 18559047967483251441 17745922539152 233059624549670)
    (.ray 18560475178615613399 17166725245418 234316356636914)))
theorem keyTop4hrr_ok : keyTop4hrr.valid 4 keyTop4g = true := by decide +kernel

def keyTop4hr := Hull.fork 131 keyTop4hrl keyTop4hrr
theorem keyTop4hr_ok : keyTop4hr.valid 4 keyTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop4hrl_ok, keyTop4hrr_ok⟩

def keyTop4h := Hull.fork 112 keyTop4hl keyTop4hr
theorem keyTop4h_ok : keyTop4h.valid 4 keyTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop4hl_ok, keyTop4hr_ok⟩

def keyTop4face := curve 4 80 keyTop4f keyTop4h

def keyTop4 := row keyTop4face 158
theorem keyTop4cdf1 : segment (cdf 4 keyTop4g) keyTop4f 32 1 = true := by decide +kernel
theorem keyTop4cdf33 : segment (cdf 4 keyTop4g) keyTop4f 32 33 = true := by decide +kernel
theorem keyTop4cdf65 : segment (cdf 4 keyTop4g) keyTop4f 16 65 = true := by decide +kernel

def keyTop5g := grid Nat.mul 18447261662779191468 158 keyTop4 keyTop4

def keyTop5f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 469396741891294630445641427 + x*(0 + x*(1390364701044229643086504370 + x*(0 + x*(235201707007053965820956656 + x*(0 + x*(4112108350134550647266469 + x*(0 + x*(11694926864922359673577 + x*(0 + x*(3124279717144648714))))))))))
  let v := 0 + x*(1074100955535125819498008763 + x*(0 + x*(341990268478640820673741164 + x*(0 + x*(19252442733313763759755470 + x*(0 + x*(239124210000561755816451 + x*(0 + x*(290475724860290629155)))))))))
  S + 4221925708820 + (a - v) / d

def keyTop5f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1358244278066748556756121003531119 + x*(318230973771886812745442964573510 + x*(30970687491760067992271496109641 + x*(1626705082320762269296700376055 + x*(51857114280231835376677921425 + x*(952131618589200152506717436 + x*(13330302515975498892929598 + x*(48964950953268283167340 + x*(746273393541572835915 + x*(0 + x*(8907136824437853))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2465761630804594830)))))))))
  S + 750199252956 + (a - v) / d

def keyTop5f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1918844952055043761698482921330449 + x*(436104815408066259319708769044032 + x*(41033884442613688168583903370194 + x*(2063953794621687024036260899482 + x*(65938325107484591697391659266 + x*(891037886472047613489020084 + x*(26125944472155904931560843 + x*(0 + x*(0 + x*(210538110090818540948)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(111530053857592162278166 + x*(4003449550220628452365 + x*(0 + x*(2057786224678866711))))))))))
  S + 3409680411425 + (a - v) / d

def keyTop5f (x : ℕ) := cond (Nat.ble x 20) (keyTop5f0 (x-0)) (cond (Nat.ble x 120) (keyTop5f1 (x-20)) (keyTop5f2 (x-120)))

def keyTop5hl : Hull :=
  (.fork 173 (.ray 18702025297165492067 14593705180362 371776613145297)
    (.ray 18702823694149032296 14433174423378 426775876318963))
theorem keyTop5hl_ok : keyTop5hl.valid 5 keyTop5g = true := by decide +kernel

def keyTop5hr : Hull :=
  (.fork 200 (.ray 18704685720218533765 14117391000169 403915881129292)
    (.fork 207 (.ray 18708571324996591196 13506400067730 420467268683915)
    (.ray 18717033965780837181 12226614914237 430677306987820)))
theorem keyTop5hr_ok : keyTop5hr.valid 5 keyTop5g = true := by decide +kernel

def keyTop5h := Hull.fork 186 keyTop5hl keyTop5hr
theorem keyTop5h_ok : keyTop5h.valid 5 keyTop5g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop5hl_ok, keyTop5hr_ok⟩

def keyTop5face := curve 5 160 keyTop5f keyTop5h

def keyTop5 := row keyTop5face 208
theorem keyTop5cdf1 : segment (cdf 5 keyTop5g) keyTop5f 32 1 = true := by decide +kernel
theorem keyTop5cdf33 : segment (cdf 5 keyTop5g) keyTop5f 32 33 = true := by decide +kernel
theorem keyTop5cdf65 : segment (cdf 5 keyTop5g) keyTop5f 32 65 = true := by decide +kernel
theorem keyTop5cdf97 : segment (cdf 5 keyTop5g) keyTop5f 32 97 = true := by decide +kernel
theorem keyTop5cdf129 : segment (cdf 5 keyTop5g) keyTop5f 32 129 = true := by decide +kernel

def keyTop6g := grid Nat.mul 18447261662779191468 208 keyTop5 keyTop5

def keyTop6f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 825266017958875970053783138 + x*(0 + x*(2671711291044780308457258835 + x*(0 + x*(459808110837299813282830683 + x*(0 + x*(7469198868374782983008446 + x*(0 + x*(20470760100854553628309 + x*(0 + x*(5472068325283644694))))))))))
  let v := 0 + x*(1782636032516062747201755558 + x*(0 + x*(437259746265383729054372088 + x*(0 + x*(27653200699964759276201107 + x*(0 + x*(412661503645989520346915 + x*(0 + x*(508265356681162067610)))))))))
  S + 7383414406581 + (a - v) / d

def keyTop6f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3017012594561875369383680621653096 + x*(697699501281718693166909606180541 + x*(66829548498421864577078943291002 + x*(3453977857568905635960990788269 + x*(107143152459118538697303441194 + x*(1965166547741826228892621670 + x*(24884559774626612691838307 + x*(119997277439084044680988 + x*(1078779008583312469624 + x*(0 + x*(10673651094340801))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2664718232827507782)))))))))
  S + 921232214342 + (a - v) / d

def keyTop6f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3793123337615800208025092746446649 + x*(860070290129493882524071985374970 + x*(80568264447197865948197720326406 + x*(4064453943022605508613298827909 + x*(122663166602737328803518732840 + x*(2287640273983683024936703153 + x*(14668012182746621239599877 + x*(1017329028726645631542564 + x*(0 + x*(631354689980441945407)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(31991588713653816786511 + x*(0 + x*(4678264159388086940))))))))))
  S + 4599579102856 + (a - v) / d

def keyTop6f (x : ℕ) := cond (Nat.ble x 20) (keyTop6f0 (x-0)) (cond (Nat.ble x 120) (keyTop6f1 (x-20)) (keyTop6f2 (x-120)))

def keyTop6hlll : Hull :=
  (.fork 169 (.ray 18992908466923659581 18003553575896 432339690699011)
    (.fork 178 (.ray 18996079567594210835 17415947635110 417021675378216)
    (.ray 19000338946139342311 16662197449630 439306806404301)))
theorem keyTop6hlll_ok : keyTop6hlll.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hllr : Hull :=
  (.fork 202 (.ray 19004668655621757268 15941069051607 480105482449990)
    (.fork 212 (.ray 19007973925709477740 15420779163407 514214101477590)
    (.ray 19011384786616904123 14917470668793 492996397922422)))
theorem keyTop6hllr_ok : keyTop6hllr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hll := Hull.fork 190 keyTop6hlll keyTop6hllr
theorem keyTop6hll_ok : keyTop6hll.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hlll_ok, keyTop6hllr_ok⟩

def keyTop6hlrl : Hull :=
  (.fork 233 (.ray 19014871733615486017 14430589323423 441087905375916)
    (.fork 244 (.ray 19018401103310244506 13959598972560 393253406999279)
    (.ray 19021975821454007673 13503980960666 349861073623858)))
theorem keyTop6hlrl_ok : keyTop6hlrl.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hlrr : Hull :=
  (.fork 268 (.ray 19025582692708573994 13063233560254 327460677039724)
    (.fork 282 (.ray 19029211360630411261 12636871419384 338448014603455)
    (.ray 19032897936234756367 12224425027194 349102800175411)))
theorem keyTop6hlrr_ok : keyTop6hlrr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hlr := Hull.fork 256 keyTop6hlrl keyTop6hlrr
theorem keyTop6hlr_ok : keyTop6hlr.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hlrl_ok, keyTop6hlrr_ok⟩

def keyTop6hl := Hull.fork 222 keyTop6hll keyTop6hlr
theorem keyTop6hl_ok : keyTop6hl.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hll_ok, keyTop6hlr_ok⟩

def keyTop6hrll : Hull :=
  (.fork 311 (.ray 19036647522055812419 11825440196872 357577503639010)
    (.fork 327 (.ray 19040438379805891427 11439477565505 387526050361963)
    (.ray 19044309016087020318 11066112110255 402791717690930)))
theorem keyTop6hrll_ok : keyTop6hrll.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrlr : Hull :=
  (.fork 360 (.ray 19048332097021163116 10704932680318 325064491884275)
    (.fork 378 (.ray 19052374404855773904 10355541544165 289352520331750)
    (.ray 19056443828174684987 10017553951562 292433602715834)))
theorem keyTop6hrlr_ok : keyTop6hrlr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrl := Hull.fork 343 keyTop6hrll keyTop6hrlr
theorem keyTop6hrl_ok : keyTop6hrl.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hrll_ok, keyTop6hrlr_ok⟩

def keyTop6hrrl : Hull :=
  (.fork 419 (.ray 19060600090216022701 9690597709881 279671011872323)
    (.fork 441 (.ray 19064820392814627119 9374312774238 281448317626658)
    (.ray 19069095321968386013 9068350851015 315588133379670)))
theorem keyTop6hrrl_ok : keyTop6hrrl.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrrr : Hull :=
  (.fork 493 (.ray 19073494774709132229 8772375014315 322572548357742)
    (.fork 521 (.ray 19078051502844663269 8486059334942 269026786897780)
    (.ray 19082690170633770462 8209088521482 243440986434321)))
theorem keyTop6hrrr_ok : keyTop6hrrr.valid 5 keyTop6g = true := by decide +kernel

def keyTop6hrr := Hull.fork 466 keyTop6hrrl keyTop6hrrr
theorem keyTop6hrr_ok : keyTop6hrr.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hrrl_ok, keyTop6hrrr_ok⟩

def keyTop6hr := Hull.fork 398 keyTop6hrl keyTop6hrr
theorem keyTop6hr_ok : keyTop6hr.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hrl_ok, keyTop6hrr_ok⟩

def keyTop6h := Hull.fork 296 keyTop6hl keyTop6hr
theorem keyTop6h_ok : keyTop6h.valid 5 keyTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop6hl_ok, keyTop6hr_ok⟩

def keyTop6face := curve 5 160 keyTop6f keyTop6h

def keyTop6 := row keyTop6face 546
theorem keyTop6cdf1 : segment (cdf 5 keyTop6g) keyTop6f 32 1 = true := by decide +kernel
theorem keyTop6cdf33 : segment (cdf 5 keyTop6g) keyTop6f 32 33 = true := by decide +kernel
theorem keyTop6cdf65 : segment (cdf 5 keyTop6g) keyTop6f 32 65 = true := by decide +kernel
theorem keyTop6cdf97 : segment (cdf 5 keyTop6g) keyTop6f 32 97 = true := by decide +kernel
theorem keyTop6cdf129 : segment (cdf 5 keyTop6g) keyTop6f 32 129 = true := by decide +kernel

def keyTop7g := grid Nat.mul 18447261662779191468 546 keyTop6 keyTop6

def keyTop7f (_ : ℕ) := 19373220656161449464

def keyTop7hlll : Hull :=
  (.fork 3 (.fork 2 (.ray 19393490881028278052 221113704859292 6486157195126239)
    (.ray 19408144044461437022 158673502885850 6425660660300979))
    (.fork 5 (.ray 19420477056935855354 125784327709794 6648954838353878)
    (.ray 19440267510125178042 91268095721528 7134413408246456)))
theorem keyTop7hlll_ok : keyTop7hlll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hllrl : Hull :=
  (.fork 10 (.ray 19458266559499717190 72350429358986 5808666874269677)
    (.ray 19483284845453174173 54268109706286 2788409077877033))
theorem keyTop7hllrl_ok : keyTop7hllrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hllrr : Hull :=
  (.fork 19 (.ray 19504750427092456776 42546428471381 1691331258798559)
    (.fork 25 (.ray 19524223796478330351 34482016058129 1500775755096703)
    (.ray 19542971952456227144 28571274053178 1518490923106669)))
theorem keyTop7hllrr_ok : keyTop7hllrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hllr := Hull.fork 14 keyTop7hllrl keyTop7hllrr
theorem keyTop7hllr_ok : keyTop7hllr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hllrl_ok, keyTop7hllrr_ok⟩

def keyTop7hll := Hull.fork 7 keyTop7hlll keyTop7hllr
theorem keyTop7hll_ok : keyTop7hll.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlll_ok, keyTop7hllr_ok⟩

def keyTop7hlrll : Hull :=
  (.fork 42 (.ray 19563084180021629211 23673723127025 1742172899158353)
    (.ray 19582165336002080875 20054458414331 2027158945664817))
theorem keyTop7hlrll_ok : keyTop7hlrll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrlr : Hull :=
  (.fork 66 (.ray 19603667783198254849 16988510853749 1178688057788545)
    (.fork 82 (.ray 19624465019200480772 14551353602854 836004001073763)
    (.ray 19646419118961674087 12463828848694 734095044304524)))
theorem keyTop7hlrlr_ok : keyTop7hlrlr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrl := Hull.fork 53 keyTop7hlrll keyTop7hlrlr
theorem keyTop7hlrl_ok : keyTop7hlrl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlrll_ok, keyTop7hlrlr_ok⟩

def keyTop7hlrrl : Hull :=
  (.fork 128 (.ray 19668133059742557465 10794518313484 838908064483386)
    (.ray 19688194880631740698 9557899838422 917573064396175))
theorem keyTop7hlrrl_ok : keyTop7hlrrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrrr : Hull :=
  (.fork 176 (.ray 19698488826493713919 9043653888613 610136791255343)
    (.fork 193 (.ray 19711417529742866863 8462948199105 731098611521404)
    (.ray 19741419276096728735 7248860881803 690712348450496)))
theorem keyTop7hlrrr_ok : keyTop7hlrrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hlrr := Hull.fork 154 keyTop7hlrrl keyTop7hlrrr
theorem keyTop7hlrr_ok : keyTop7hlrr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlrrl_ok, keyTop7hlrrr_ok⟩

def keyTop7hlr := Hull.fork 103 keyTop7hlrl keyTop7hlrr
theorem keyTop7hlr_ok : keyTop7hlr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hlrl_ok, keyTop7hlrr_ok⟩

def keyTop7hl := Hull.fork 33 keyTop7hll keyTop7hlr
theorem keyTop7hl_ok : keyTop7hl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hll_ok, keyTop7hlr_ok⟩

def keyTop7hrlll : Hull :=
  (.fork 237 (.ray 19755964926203418270 6708783951364 518839163114705)
    (.ray 19769002602391891808 6278003532496 494949644317880))
theorem keyTop7hrlll_ok : keyTop7hrlll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrllr : Hull :=
  (.fork 292 (.ray 19782517873173390026 5874884127997 527705908658489)
    (.fork 324 (.ray 19796459315266136184 5497649585372 623926499774620)
    (.ray 19811096327789885242 5144637801366 546422021241588)))
theorem keyTop7hrllr_ok : keyTop7hrllr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrll := Hull.fork 264 keyTop7hrlll keyTop7hrllr
theorem keyTop7hrll_ok : keyTop7hrll.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrlll_ok, keyTop7hrllr_ok⟩

def keyTop7hrlrl : Hull :=
  (.fork 395 (.ray 19826269757795423730 4814293398705 431260777871367)
    (.ray 19841915257882559379 4505160873066 375433648436267))
theorem keyTop7hrlrl_ok : keyTop7hrlrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrlrr : Hull :=
  (.fork 483 (.ray 19858086323959638722 4215878180102 362770558795434)
    (.fork 527 (.ray 19872012997125785069 3989050287400 368192467050380)
    (.ray 19886343675151871379 3774426469557 417843726941163)))
theorem keyTop7hrlrr_ok : keyTop7hrlrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrlr := Hull.fork 437 keyTop7hrlrl keyTop7hrlrr
theorem keyTop7hrlr_ok : keyTop7hrlr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrlrl_ok, keyTop7hrlrr_ok⟩

def keyTop7hrl := Hull.fork 358 keyTop7hrll keyTop7hrlr
theorem keyTop7hrl_ok : keyTop7hrl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrll_ok, keyTop7hrlr_ok⟩

def keyTop7hrrll : Hull :=
  (.fork 627 (.ray 19901199632065652110 3571350107842 424739926503493)
    (.ray 19916652960083108615 3379199911737 310748369496800))
theorem keyTop7hrrll_ok : keyTop7hrrll.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrlr : Hull :=
  (.fork 747 (.ray 19932514513353712860 3197388018164 286836455561567)
    (.fork 817 (.ray 19948900016714237927 3025358192982 281605682122971)
    (.ray 19965830710422452820 2862584129248 303174097034528)))
theorem keyTop7hrrlr_ok : keyTop7hrrlr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrl := Hull.fork 684 keyTop7hrrll keyTop7hrrlr
theorem keyTop7hrrl_ok : keyTop7hrrl.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrrll_ok, keyTop7hrrlr_ok⟩

def keyTop7hrrrl : Hull :=
  (.fork 975 (.ray 19983334959605445496 2708567837036 344133443566917)
    (.ray 20001532155647814008 2562838119888 304513451186612))
theorem keyTop7hrrrl_ok : keyTop7hrrrl.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrrr : Hull :=
  (.fork 1202 (.ray 20020378919267793729 2424949133244 249208999341031)
    (.fork 1390 (.ray 20051852806867268351 2219591054681 266079764101841)
    (.ray 20081009267283048177 2054220254608 259613249115678)))
theorem keyTop7hrrrr_ok : keyTop7hrrrr.valid 7 keyTop7g = true := by decide +kernel

def keyTop7hrrr := Hull.fork 1065 keyTop7hrrrl keyTop7hrrrr
theorem keyTop7hrrr_ok : keyTop7hrrr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrrrl_ok, keyTop7hrrrr_ok⟩

def keyTop7hrr := Hull.fork 892 keyTop7hrrl keyTop7hrrr
theorem keyTop7hrr_ok : keyTop7hrr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrrl_ok, keyTop7hrrr_ok⟩

def keyTop7hr := Hull.fork 576 keyTop7hrl keyTop7hrr
theorem keyTop7hr_ok : keyTop7hr.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hrl_ok, keyTop7hrr_ok⟩

def keyTop7h := Hull.fork 208 keyTop7hl keyTop7hr
theorem keyTop7h_ok : keyTop7h.valid 7 keyTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop7hl_ok, keyTop7hr_ok⟩

def keyTop7face := curve 7 1 keyTop7f keyTop7h

def keyTop7 := row keyTop7face 1501
theorem keyTop7cdf1 : segment (cdf 7 keyTop7g) keyTop7f 1 1 = true := by decide +kernel

end
end Next60.Cost.Fraction
