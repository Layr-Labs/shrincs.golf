import ShrincsGolfCandidate.Match.UnsentInteger

/-! Top tree at the key generation rate. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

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

-- Wait for each batch of ten numerical checks to reach the kernel before queuing more.
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop4cdf1).isSome do throwError "missing checked theorem"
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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop6hlll_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop6cdf65).isSome do throwError "missing checked theorem"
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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop7hrlll_ok).isSome do throwError "missing checked theorem"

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

def keyTop8g := grid Nat.mul 18447261662779191468 1501 keyTop7 keyTop7

def keyTop8f (_ : ℕ) := 20803840482347257985

def keyTop8hllll : Hull :=
  (.fork 2 (.ray 20844403863772136785 204772434395133 9891840028592987)
    (.ray 20874377705256879921 145330421406165 9302817461076738))
theorem keyTop8hllll_ok : keyTop8hllll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllrl : Hull :=
  (.ray 20919572110136062542 96520446428090 9934115082486924)
theorem keyTop8hlllrl_ok : keyTop8hlllrl.valid 8 keyTop8g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop8hlllrl_ok).isSome do throwError "missing checked theorem"

def keyTop8hlllrr : Hull :=
  (.fork 11 (.ray 20968538240047378556 67003415997215 10811847847626921)
    (.ray 21022633698670606493 48617139322891 6603281066110135))
theorem keyTop8hlllrr_ok : keyTop8hlllrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllr := Hull.fork 7 keyTop8hlllrl keyTop8hlllrr
theorem keyTop8hlllr_ok : keyTop8hlllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlllrl_ok, keyTop8hlllrr_ok⟩

def keyTop8hlll := Hull.fork 4 keyTop8hllll keyTop8hlllr
theorem keyTop8hlll_ok : keyTop8hlll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllll_ok, keyTop8hlllr_ok⟩

def keyTop8hllrll : Hull :=
  (.ray 21074659172468880762 36466407646173 2765642079696055)
theorem keyTop8hllrll_ok : keyTop8hllrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrlr : Hull :=
  (.fork 32 (.ray 21122390612273774781 28275330454316 2336706018886898)
    (.ray 21167782416790603002 22663841338333 1983966338640583))
theorem keyTop8hllrlr_ok : keyTop8hllrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrl := Hull.fork 23 keyTop8hllrll keyTop8hllrlr
theorem keyTop8hllrl_ok : keyTop8hllrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrll_ok, keyTop8hllrlr_ok⟩

def keyTop8hllrrl : Hull :=
  (.ray 21216411885793166443 18166001809918 2562590974507684)
theorem keyTop8hllrrl_ok : keyTop8hllrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrrr : Hull :=
  (.fork 80 (.ray 21268488691289892529 14722748503860 2633637096203298)
    (.ray 21320768864950213821 12199045485353 1622774997170564))
theorem keyTop8hllrrr_ok : keyTop8hllrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrr := Hull.fork 60 keyTop8hllrrl keyTop8hllrrr
theorem keyTop8hllrr_ok : keyTop8hllrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrrl_ok, keyTop8hllrrr_ok⟩

def keyTop8hllr := Hull.fork 43 keyTop8hllrl keyTop8hllrr
theorem keyTop8hllr_ok : keyTop8hllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrl_ok, keyTop8hllrr_ok⟩

def keyTop8hll := Hull.fork 16 keyTop8hlll keyTop8hllr
theorem keyTop8hll_ok : keyTop8hll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlll_ok, keyTop8hllr_ok⟩

def keyTop8hlrll : Hull :=
  (.fork 136 (.ray 21371481205342315233 10334042054469 1197024219963504)
    (.ray 21439734827228304592 8375288287883 982624714637823))
theorem keyTop8hlrll_ok : keyTop8hlrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlrl : Hull :=
  (.ray 21501370915820545526 6939636491790 1234767026380620)
theorem keyTop8hlrlrl_ok : keyTop8hlrlrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlrr : Hull :=
  (.fork 280 (.ray 21561293016037288529 5878697266519 1047360909811887)
    (.ray 21621968541318337008 5035344379838 675889915214591))
theorem keyTop8hlrlrr_ok : keyTop8hlrlrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlr := Hull.fork 220 keyTop8hlrlrl keyTop8hlrlrr
theorem keyTop8hlrlr_ok : keyTop8hlrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrlrl_ok, keyTop8hlrlrr_ok⟩

def keyTop8hlrl := Hull.fork 169 keyTop8hlrll keyTop8hlrlr
theorem keyTop8hlrl_ok : keyTop8hlrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrll_ok, keyTop8hlrlr_ok⟩

def keyTop8hlrrll : Hull :=
  (.ray 21682391395163417388 4360948612397 574718583996815)
theorem keyTop8hlrrll_ok : keyTop8hlrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrlr : Hull :=
  (.fork 538 (.ray 21747337200049941559 3776876289955 645250512892498)
    (.ray 21811817852534941954 3307411705329 717348849884326))
theorem keyTop8hlrrlr_ok : keyTop8hlrrlr.valid 8 keyTop8g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop8hlrrlr_ok).isSome do throwError "missing checked theorem"

def keyTop8hlrrl := Hull.fork 435 keyTop8hlrrll keyTop8hlrrlr
theorem keyTop8hlrrl_ok : keyTop8hlrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrll_ok, keyTop8hlrrlr_ok⟩

def keyTop8hlrrrl : Hull :=
  (.ray 21875440283001827621 2928515093116 453174142637299)
theorem keyTop8hlrrrl_ok : keyTop8hlrrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrrr : Hull :=
  (.fork 859 (.ray 21917875199667764329 2710325853728 483504017232685)
    (.ray 21956122866734600145 2536292032546 469277670524947))
theorem keyTop8hlrrrr_ok : keyTop8hlrrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrr := Hull.fork 761 keyTop8hlrrrl keyTop8hlrrrr
theorem keyTop8hlrrr_ok : keyTop8hlrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrrl_ok, keyTop8hlrrrr_ok⟩

def keyTop8hlrr := Hull.fork 654 keyTop8hlrrl keyTop8hlrrr
theorem keyTop8hlrr_ok : keyTop8hlrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrl_ok, keyTop8hlrrr_ok⟩

def keyTop8hlr := Hull.fork 350 keyTop8hlrl keyTop8hlrr
theorem keyTop8hlr_ok : keyTop8hlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrl_ok, keyTop8hlrr_ok⟩

def keyTop8hl := Hull.fork 106 keyTop8hll keyTop8hlr
theorem keyTop8hl_ok : keyTop8hl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hll_ok, keyTop8hlr_ok⟩

def keyTop8hrlll : Hull :=
  (.fork 1059 (.ray 21995620487379864920 2373433166904 501165056042708)
    (.ray 22036959292851638125 2221031697248 446801389878398))
theorem keyTop8hrlll_ok : keyTop8hrlll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllrl : Hull :=
  (.ray 22072690105091831698 2101533002554 353844246399960)
theorem keyTop8hrllrl_ok : keyTop8hrllrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllrr : Hull :=
  (.fork 1425 (.ray 22117056933890899928 1966590623478 371487258764387)
    (.ray 22155680124777259079 1860781682167 347094740311986))
theorem keyTop8hrllrr_ok : keyTop8hrllrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllr := Hull.fork 1285 keyTop8hrllrl keyTop8hrllrr
theorem keyTop8hrllr_ok : keyTop8hrllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrllrl_ok, keyTop8hrllrr_ok⟩

def keyTop8hrll := Hull.fork 1165 keyTop8hrlll keyTop8hrllr
theorem keyTop8hrll_ok : keyTop8hrll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlll_ok, keyTop8hrllr_ok⟩

def keyTop8hrlrll : Hull :=
  (.ray 22203495821336416894 1741298282750 377330819011112)
theorem keyTop8hrlrll_ok : keyTop8hrlrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrlr : Hull :=
  (.fork 1892 (.ray 22245299179359456782 1647610798632 369206232532497)
    (.ray 22288288305291948108 1558964004422 295471541754867))
theorem keyTop8hrlrlr_ok : keyTop8hrlrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrl := Hull.fork 1743 keyTop8hrlrll keyTop8hrlrlr
theorem keyTop8hrlrl_ok : keyTop8hrlrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrll_ok, keyTop8hrlrlr_ok⟩

def keyTop8hrlrrl : Hull :=
  (.ray 22333285256483112947 1475086694686 309611884132203)
theorem keyTop8hrlrrl_ok : keyTop8hrlrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrrr : Hull :=
  (.fork 2525 (.ray 22379493305918621963 1395722255721 377429569012424)
    (.ray 22428104672667614331 1320627880472 306591662147621))
theorem keyTop8hrlrrr_ok : keyTop8hrlrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrr := Hull.fork 2278 keyTop8hrlrrl keyTop8hrlrrr
theorem keyTop8hrlrr_ok : keyTop8hrlrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrrl_ok, keyTop8hrlrrr_ok⟩

def keyTop8hrlr := Hull.fork 2097 keyTop8hrlrl keyTop8hrlrr
theorem keyTop8hrlr_ok : keyTop8hrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrl_ok, keyTop8hrlrr_ok⟩

def keyTop8hrl := Hull.fork 1565 keyTop8hrll keyTop8hrlr
theorem keyTop8hrl_ok : keyTop8hrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrll_ok, keyTop8hrlr_ok⟩

def keyTop8hrrll : Hull :=
  (.fork 2996 (.ray 22467951340130921147 1263472017884 250774482770816)
    (.ray 22520055199100668220 1195493133519 275627441680473))
theorem keyTop8hrrll_ok : keyTop8hrrll.valid 8 keyTop8g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop8hrrll_ok).isSome do throwError "missing checked theorem"

def keyTop8hrrlrl : Hull :=
  (.ray 22562727132289929255 1143753016357 318179666388854)
theorem keyTop8hrrlrl_ok : keyTop8hrrlrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlrr : Hull :=
  (.fork 3804 (.ray 22607464169344594308 1094252175732 272312801502641)
    (.ray 22664843937390561765 1035377866631 222557641270688))
theorem keyTop8hrrlrr_ok : keyTop8hrrlrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlr := Hull.fork 3527 keyTop8hrrlrl keyTop8hrrlrr
theorem keyTop8hrrlr_ok : keyTop8hrrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrlrl_ok, keyTop8hrrlrr_ok⟩

def keyTop8hrrl := Hull.fork 3225 keyTop8hrrll keyTop8hrrlr
theorem keyTop8hrrl_ok : keyTop8hrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrll_ok, keyTop8hrrlr_ok⟩

def keyTop8hrrrll : Hull :=
  (.ray 22712960270242397399 990567427638 222262714709739)
theorem keyTop8hrrrll_ok : keyTop8hrrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrlr : Hull :=
  (.fork 4885 (.ray 22762175993871415661 947696353496 279787983442661)
    (.ray 22813533404869441099 906680709835 212687709832269))
theorem keyTop8hrrrlr_ok : keyTop8hrrrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrl := Hull.fork 4490 keyTop8hrrrll keyTop8hrrrlr
theorem keyTop8hrrrl_ok : keyTop8hrrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrll_ok, keyTop8hrrrlr_ok⟩

def keyTop8hrrrrl : Hull :=
  (.ray 22867418448203591741 867440194904 252093431693588)
theorem keyTop8hrrrrl_ok : keyTop8hrrrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrrr : Hull :=
  (.fork 6762 (.ray 22963854233525838604 802811497314 236426890911501)
    (.ray 23053135759780175505 751261846052 186883384162159))
theorem keyTop8hrrrrr_ok : keyTop8hrrrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrr := Hull.fork 5828 keyTop8hrrrrl keyTop8hrrrrr
theorem keyTop8hrrrr_ok : keyTop8hrrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrrl_ok, keyTop8hrrrrr_ok⟩

def keyTop8hrrr := Hull.fork 5368 keyTop8hrrrl keyTop8hrrrr
theorem keyTop8hrrr_ok : keyTop8hrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrl_ok, keyTop8hrrrr_ok⟩

def keyTop8hrr := Hull.fork 4195 keyTop8hrrl keyTop8hrrr
theorem keyTop8hrr_ok : keyTop8hrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrl_ok, keyTop8hrrr_ok⟩

def keyTop8hr := Hull.fork 2720 keyTop8hrl keyTop8hrr
theorem keyTop8hr_ok : keyTop8hr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrl_ok, keyTop8hrr_ok⟩

def keyTop8h := Hull.fork 949 keyTop8hl keyTop8hr
theorem keyTop8h_ok : keyTop8h.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hl_ok, keyTop8hr_ok⟩

def keyTop8face := curve 8 1 keyTop8f keyTop8h

def keyTop8 := row keyTop8face 7260
theorem keyTop8cdf1 : segment (cdf 8 keyTop8g) keyTop8f 1 1 = true := by decide +kernel
theorem keyTop8mono1 : segment keyTop8face (later keyTop8face) 2500 1 = true := by decide +kernel
theorem keyTop8mono2501 : segment keyTop8face (later keyTop8face) 2500 2501 = true := by decide +kernel
theorem keyTop8mono5001 : segment keyTop8face (later keyTop8face) 2259 5001 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop8mono5001).isSome do throwError "missing checked theorem"

def keyTop9 := zeroRow 18447261662779191468 12 120 keyTop1 keyTop1

def keyTop10g := grid Nat.mul 18447261662779191468 120 keyTop3 keyTop9

def keyTop10f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 550175633953121424320960137 + x*(0 + x*(1403169319544841465223975350 + x*(0 + x*(220524899506635963170815747 + x*(0 + x*(4438594215494540331989961 + x*(0 + x*(13465695595735240003973 + x*(0 + x*(3216690949229620506))))))))))
  let v := 0 + x*(1364363374807747996884435924 + x*(0 + x*(628863376298055575745596469 + x*(0 + x*(34054356906727037002247636 + x*(0 + x*(301834938884007117846583 + x*(0 + x*(320434599471686702989)))))))))
  S + 6523420087075 + (a - v) / d

def keyTop10f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 395358562665640483496657264101906 + x*(96518023200306850959196167053558 + x*(8704120572106781608926481102255 + x*(694542253975962631249054771076 + x*(0 + x*(1280191963211747987503421293 + x*(0 + x*(123705151502997136158406 + x*(7549756329786182132029 + x*(0 + x*(878793946391432069))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(1653236953003194899137052911 + x*(0 + x*(18975464648917667705493565 + x*(0 + x*(0 + x*(148391329451654856703)))))))))
  S + 7966900725591 + (a - v) / d

def keyTop10f (x : ℕ) := cond (Nat.ble x 20) (keyTop10f0 (x-0)) (keyTop10f1 (x-20))

def keyTop10hll : Hull :=
  (.fork 86 (.ray 18514891803877006161 22301776539492 320314667085730)
    (.fork 91 (.ray 18515924421300687233 21573883774909 280192249299821)
    (.ray 18517273614514791743 20640180984939 280703904709855)))
theorem keyTop10hll_ok : keyTop10hll.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hlr : Hull :=
  (.fork 102 (.ray 18518305656073466242 19966519926053 297647527310314)
    (.fork 111 (.ray 18519379222661900795 19314846039788 282915242263173)
    (.ray 18520868762688716700 18478912842811 270862072467779)))
theorem keyTop10hlr_ok : keyTop10hlr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hl := Hull.fork 98 keyTop10hll keyTop10hlr
theorem keyTop10hl_ok : keyTop10hl.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hll_ok, keyTop10hlr_ok⟩

def keyTop10hrl : Hull :=
  (.fork 121 (.ray 18522724752442582767 17484687516439 252781434251081)
    (.fork 127 (.ray 18524188026678135867 16727962316369 248276660097829)
    (.ray 18525687689318420554 16003987660334 214146888374784)))
theorem keyTop10hrl_ok : keyTop10hrl.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hrr : Hull :=
  (.fork 143 (.ray 18526404093931359306 15653836414313 248795694081140)
    (.fork 152 (.ray 18527611708539772667 15142921320003 202856421822246)
    (.ray 18528738941233755233 14648681641654 273355228098046)))
theorem keyTop10hrr_ok : keyTop10hrr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hr := Hull.fork 136 keyTop10hrl keyTop10hrr
theorem keyTop10hr_ok : keyTop10hr.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hrl_ok, keyTop10hrr_ok⟩

def keyTop10h := Hull.fork 116 keyTop10hl keyTop10hr
theorem keyTop10h_ok : keyTop10h.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hl_ok, keyTop10hr_ok⟩

def keyTop10face := curve 4 80 keyTop10f keyTop10h

def keyTop10 := row keyTop10face 158
theorem keyTop10cdf1 : segment (cdf 4 keyTop10g) keyTop10f 32 1 = true := by decide +kernel
theorem keyTop10cdf33 : segment (cdf 4 keyTop10g) keyTop10f 32 33 = true := by decide +kernel
theorem keyTop10cdf65 : segment (cdf 4 keyTop10g) keyTop10f 16 65 = true := by decide +kernel

def keyTop11g := grid Nat.mul 18447261662779191468 158 keyTop4 keyTop10

def keyTop11f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 419789423103128826468642524 + x*(0 + x*(1228451888376827438951964208 + x*(0 + x*(206804578446376952126313986 + x*(0 + x*(3618705849946708567503267 + x*(0 + x*(10192479982601032041249 + x*(0 + x*(2704286329822029311))))))))))
  let v := 0 + x*(965151628307436139467264187 + x*(0 + x*(312556840314850378415217589 + x*(0 + x*(17259009967398506030242374 + x*(0 + x*(209193467136020208585624 + x*(0 + x*(252061037871963680291)))))))))
  S + 3787883963821 + (a - v) / d

def keyTop11f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1186600046795532024725263712067296 + x*(278768271039500157318181554463792 + x*(27215307932880365237828227593749 + x*(1434702437372360973968061561678 + x*(45853603990951739256638607108 + x*(840576829665231099091943350 + x*(12187995875827300222219132 + x*(36589606476221666367422 + x*(767548829614279762972 + x*(0 + x*(9395255719538176))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2776493780933062080)))))))))
  S + 720049858117 + (a - v) / d

def keyTop11f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1712874347335781708274408976263791 + x*(389488324184185939058020081120469 + x*(36676001671029209682806957556065 + x*(1845559995059114472751660199710 + x*(59271397034930619935022527251 + x*(778359570696268536228846460 + x*(24893859648539676686437385 + x*(0 + x*(0 + x*(177941381084950800940)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(151423194680517308247530 + x*(2500392835665467311753 + x*(0 + x*(1801380325404059927))))))))))
  S + 3062083067758 + (a - v) / d

def keyTop11f (x : ℕ) := cond (Nat.ble x 20) (keyTop11f0 (x-0)) (cond (Nat.ble x 120) (keyTop11f1 (x-20)) (keyTop11f2 (x-120)))

def keyTop11h : Hull :=
  (.fork 182 (.ray 18671246455734752410 13946971063626 407922549391061)
    (.fork 200 (.ray 18673020482376831122 13641825283725 381271301322974)
    (.ray 18676748644679830549 13051416507049 415364989796961)))
theorem keyTop11h_ok : keyTop11h.valid 5 keyTop11g = true := by decide +kernel

def keyTop11face := curve 5 160 keyTop11f keyTop11h

def keyTop11 := row keyTop11face 208
theorem keyTop11cdf1 : segment (cdf 5 keyTop11g) keyTop11f 32 1 = true := by decide +kernel
theorem keyTop11cdf33 : segment (cdf 5 keyTop11g) keyTop11f 32 33 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop11cdf33).isSome do throwError "missing checked theorem"
theorem keyTop11cdf65 : segment (cdf 5 keyTop11g) keyTop11f 32 65 = true := by decide +kernel
theorem keyTop11cdf97 : segment (cdf 5 keyTop11g) keyTop11f 32 97 = true := by decide +kernel
theorem keyTop11cdf129 : segment (cdf 5 keyTop11g) keyTop11f 32 129 = true := by decide +kernel

def keyTop12g := grid Nat.mul 18447261662779191468 208 keyTop5 keyTop11

def keyTop12f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 791860787658688574623440716 + x*(0 + x*(2542867479586988153943797814 + x*(0 + x*(437051489076844453605393853 + x*(0 + x*(7143890189075337855345451 + x*(0 + x*(19653927647159687895537 + x*(0 + x*(5256467189342947510))))))))))
  let v := 0 + x*(1719379164676636998659555034 + x*(0 + x*(433884674886522263730406681 + x*(0 + x*(27047873755430312610272543 + x*(0 + x*(396622384214823134465563 + x*(0 + x*(488167478347595505618)))))))))
  S + 7100040666499 + (a - v) / d

def keyTop12f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2839483380251184241486097116070636 + x*(657226901621757897821751464184031 + x*(63019094183172763784163186076876 + x*(3260581219988820358986184505471 + x*(101306207269874064418719829761 + x*(1858910174077673261280906245 + x*(23658771319987313917433636 + x*(112947832126164696466563 + x*(1042665408700351665852 + x*(0 + x*(10477771470351933))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2633970493253338943)))))))))
  S + 901883877952 + (a - v) / d

def keyTop12f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3597309057411436794970536112036906 + x*(815812299496141095364241993966107 + x*(76439887427814874230222021727988 + x*(3857770595944717004137961128844 + x*(116428081336411016364214343915 + x*(2179393554132435536287726631 + x*(13548959175550063144760171 + x*(987912291679593753456434 + x*(0 + x*(610947857938866612680)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(31030381246728687346442 + x*(0 + x*(4521137534936451568))))))))))
  S + 4394654574477 + (a - v) / d

def keyTop12f (x : ℕ) := cond (Nat.ble x 20) (keyTop12f0 (x-0)) (cond (Nat.ble x 120) (keyTop12f1 (x-20)) (keyTop12f2 (x-120)))

def keyTop12hlll : Hull :=
  (.fork 170 (.ray 18962997480985651996 17587768467729 421800184317828)
    (.fork 179 (.ray 18966108071109636609 17013733058928 412297468514713)
    (.ray 18970292265648261504 16277390442519 439387962274448)))
theorem keyTop12hlll_ok : keyTop12hlll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hllr : Hull :=
  (.fork 200 (.ray 18973485147853540641 15746123585440 463953682427598)
    (.fork 211 (.ray 18976727111435606746 15232196391892 490844929960408)
    (.ray 18981192033794050856 14572957452030 464429453570289)))
theorem keyTop12hllr_ok : keyTop12hllr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hll := Hull.fork 191 keyTop12hlll keyTop12hllr
theorem keyTop12hll_ok : keyTop12hll.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlll_ok, keyTop12hllr_ok⟩

def keyTop12hlrl : Hull :=
  (.fork 235 (.ray 18984657247774815603 14097320443062 382293095922988)
    (.fork 246 (.ray 18988112139409450556 13637207432228 357355115762045)
    (.ray 18991620468666592026 13192111742139 330964513950071)))
theorem keyTop12hlrl_ok : keyTop12hlrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlrr : Hull :=
  (.fork 271 (.ray 18995164231521944136 12761543232510 322787880329057)
    (.fork 285 (.ray 18998743162334701910 12345027760417 335654648326123)
    (.ray 19002385295813285239 11942106658168 344298172833101)))
theorem keyTop12hlrr_ok : keyTop12hlrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlr := Hull.fork 258 keyTop12hlrl keyTop12hlrr
theorem keyTop12hlr_ok : keyTop12hlr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlrl_ok, keyTop12hlrr_ok⟩

def keyTop12hl := Hull.fork 224 keyTop12hll keyTop12hlr
theorem keyTop12hl_ok : keyTop12hl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hll_ok, keyTop12hlr_ok⟩

def keyTop12hrll : Hull :=
  (.fork 315 (.ray 19006077986817594542 11552336228222 365085982125099)
    (.fork 331 (.ray 19009835484493152931 11175287254582 384961554046005)
    (.ray 19013693955044080325 10810544530146 368041514202779)))
theorem keyTop12hrll_ok : keyTop12hrll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrlr : Hull :=
  (.fork 365 (.ray 19017654879743593827 10457706399481 308311980854675)
    (.fork 383 (.ray 19021637042620498398 10116384316514 290025755727032)
    (.ray 19025671385873341375 9786202416669 287758498038051)))
theorem keyTop12hrlr_ok : keyTop12hrlr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrl := Hull.fork 347 keyTop12hrll keyTop12hrlr
theorem keyTop12hrl_ok : keyTop12hrl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrll_ok, keyTop12hrlr_ok⟩

def keyTop12hrrl : Hull :=
  (.fork 425 (.ray 19029792407424713851 9466797102960 272397899429429)
    (.fork 448 (.ray 19033964120655482852 9157816645604 287273898715594)
    (.ray 19038207530144870249 8858920794688 320907573347622)))
theorem keyTop12hrrl_ok : keyTop12hrrl.valid 5 keyTop12g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop12hrrl_ok).isSome do throwError "missing checked theorem"

def keyTop12hrrr : Hull :=
  (.fork 501 (.ray 19042610113473065528 8569780405488 293024234822374)
    (.fork 531 (.ray 19047122261772716312 8290077076016 254223246437084)
    (.ray 19051716114293683340 8019502796394 250394772142969)))
theorem keyTop12hrrr_ok : keyTop12hrrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrr := Hull.fork 474 keyTop12hrrl keyTop12hrrr
theorem keyTop12hrr_ok : keyTop12hrr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrrl_ok, keyTop12hrrr_ok⟩

def keyTop12hr := Hull.fork 403 keyTop12hrl keyTop12hrr
theorem keyTop12hr_ok : keyTop12hr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrl_ok, keyTop12hrr_ok⟩

def keyTop12h := Hull.fork 299 keyTop12hl keyTop12hr
theorem keyTop12h_ok : keyTop12h.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hl_ok, keyTop12hr_ok⟩

def keyTop12face := curve 5 160 keyTop12f keyTop12h

def keyTop12 := row keyTop12face 546
theorem keyTop12cdf1 : segment (cdf 5 keyTop12g) keyTop12f 32 1 = true := by decide +kernel
theorem keyTop12cdf33 : segment (cdf 5 keyTop12g) keyTop12f 32 33 = true := by decide +kernel
theorem keyTop12cdf65 : segment (cdf 5 keyTop12g) keyTop12f 32 65 = true := by decide +kernel
theorem keyTop12cdf97 : segment (cdf 5 keyTop12g) keyTop12f 32 97 = true := by decide +kernel
theorem keyTop12cdf129 : segment (cdf 5 keyTop12g) keyTop12f 32 129 = true := by decide +kernel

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop13hrr_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop15hlll_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop15cdf65).isSome do throwError "missing checked theorem"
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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop16hrlrl_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop17hlrl_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop17cdf1).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop18hlrrll_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop18hrrll_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``keyTop18mono5001).isSome do throwError "missing checked theorem"

end
end Next60.Cost.Fraction
