import ShrincsGolfCandidate.Match.UnsentInteger

/-! Top tree at the signing rate. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def signTop0 := t0

def signTop1 := zeroRow 18446798701602677395 5 12 signTop0 signTop0

def signTop2 := zeroRow 18446798701602677395 12 114 signTop1 signTop1

def signTop3g := grid Nat.mul 18446798701602677395 114 signTop2 signTop2

def signTop3f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 49081392666625045259525842 + x*(0 + x*(127986611723472991581543226 + x*(0 + x*(21068171263181356138872027 + x*(0 + x*(449702048518359273491105 + x*(0 + x*(1377627412907492755655 + x*(0 + x*(301867728689791594))))))))))
  let v := 0 + x*(124810084001183293298149743 + x*(0 + x*(62757096392598474155086128 + x*(0 + x*(3582734894269646224096935 + x*(0 + x*(31461494456792104206485 + x*(0 + x*(31809869024772491169)))))))))
  S + 418678036396 + (a - v) / d

def signTop3f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 24104526672083427918118550872347 + x*(6346283387997372110201552771867 + x*(374609115378199002185292927123 + x*(91517017891871479954728569101 + x*(0 + x*(515654262941180260506519879 + x*(0 + x*(497248485535781872590391 + x*(0 + x*(51350680081745678622)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(6058680095249875644476660665 + x*(0 + x*(19931538632088304487297491 + x*(0 + x*(6985839061822863771992 + x*(0 + x*(145043938184567111))))))))))
  S + 1672080940428 + (a - v) / d

def signTop3f (x : ℕ) := cond (Nat.ble x 20) (signTop3f0 (x-0)) (signTop3f1 (x-20))

def signTop3hl : Hull :=
  (.fork 85 (.ray 18450757113723059269 2008143182770 26713664822916)
    (.fork 91 (.ray 18450843695288802564 1942600740875 28313431222161)
    (.ray 18450931976964407884 1879197494894 31120189791119)))
theorem signTop3hl_ok : signTop3hl.valid 4 signTop3g = true := by decide +kernel

def signTop3hr : Hull :=
  (.fork 110 (.fork 104 (.ray 18451061027807957807 1797867125166 28063343755539)
    (.ray 18451158361372594165 1739187742841 28088516717787))
    (.fork 115 (.ray 18451287544582961461 1663916898485 30925696422381)
    (.ray 18451645729624217768 1473298816429 22140714648893)))
theorem signTop3hr_ok : signTop3hr.valid 4 signTop3g = true := by decide +kernel

def signTop3h := Hull.fork 97 signTop3hl signTop3hr
theorem signTop3h_ok : signTop3h.valid 4 signTop3g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop3hl_ok, signTop3hr_ok⟩

def signTop3face := curve 4 80 signTop3f signTop3h

def signTop3 := row signTop3face 120
theorem signTop3cdf1 : segment (cdf 4 signTop3g) signTop3f 32 1 = true := by decide +kernel
theorem signTop3cdf33 : segment (cdf 4 signTop3g) signTop3f 32 33 = true := by decide +kernel
theorem signTop3cdf65 : segment (cdf 4 signTop3g) signTop3f 16 65 = true := by decide +kernel

def signTop4g := grid Nat.mul 18446798701602677395 120 signTop3 signTop3

def signTop4f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 73320657976689389910795738 + x*(0 + x*(185711434348559540184326655 + x*(0 + x*(28993961220273223914255095 + x*(0 + x*(594114189687522874719998 + x*(0 + x*(1941071796608142022763 + x*(0 + x*(532090863153814601))))))))))
  let v := 0 + x*(179946354560038612047101646 + x*(0 + x*(80180761338279482789071831 + x*(0 + x*(4381737924507863888360778 + x*(0 + x*(41484909053768385210277 + x*(0 + x*(49167824811102456407)))))))))
  S + 900826503512 + (a - v) / d

def signTop4f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 59019369091540103675325807907025 + x*(14054180201553293149232900458849 + x*(1392972231388404172729908128466 + x*(74626864951449325074891334485 + x*(2546736677709794477860335762 + x*(28930072986536541069285286 + x*(1896026795817907578097070 + x*(0 + x*(879722117119101843951 + x*(0 + x*(32319251809336845))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(42001794281789386634834 + x*(0 + x*(8251810562088384044)))))))))
  S + 36504194917 + (a - v) / d

def signTop4f (x : ℕ) := cond (Nat.ble x 20) (signTop4f0 (x-0)) (signTop4f1 (x-20))

def signTop4hll : Hull :=
  (.fork 84 (.ray 18457045738018292255 2721457236646 36529652747687)
    (.fork 89 (.ray 18457170529553168668 2632633414554 30221178270646)
    (.ray 18457332994327331540 2518694858577 29046136344431)))
theorem signTop4hll_ok : signTop4hll.valid 4 signTop4g = true := by decide +kernel

def signTop4hlr : Hull :=
  (.fork 100 (.ray 18457456757972522021 2436488862095 28931905523300)
    (.fork 105 (.ray 18457581855496075186 2356965932136 29944092633477)
    (.ray 18457710218277401949 2280038497887 30306813692529)))
theorem signTop4hlr_ok : signTop4hlr.valid 4 signTop4g = true := by decide +kernel

def signTop4hl := Hull.fork 95 signTop4hll signTop4hlr
theorem signTop4hl_ok : signTop4hl.valid 4 signTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop4hll_ok, signTop4hlr_ok⟩

def signTop4hrl : Hull :=
  (.fork 117 (.ray 18457839544030103046 2205621846700 32386895554857)
    (.fork 124 (.ray 18457970823905876418 2133634030807 35508460414689)
    (.ray 18458108577168659068 2063995777076 35078594916946)))
theorem signTop4hrl_ok : signTop4hrl.valid 4 signTop4g = true := by decide +kernel

def signTop4hrr : Hull :=
  (.fork 145 (.fork 137 (.ray 18458252554735194216 1996630399722 30896082726934)
    (.ray 18458399445310358050 1931463715851 26482205274645))
    (.fork 153 (.ray 18458546537534997607 1868423963778 24962914426382)
    (.ray 18458695462975798491 1807441724000 25067203392769)))
theorem signTop4hrr_ok : signTop4hrr.valid 4 signTop4g = true := by decide +kernel

def signTop4hr := Hull.fork 130 signTop4hrl signTop4hrr
theorem signTop4hr_ok : signTop4hr.valid 4 signTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop4hrl_ok, signTop4hrr_ok⟩

def signTop4h := Hull.fork 111 signTop4hl signTop4hr
theorem signTop4h_ok : signTop4h.valid 4 signTop4g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop4hl_ok, signTop4hr_ok⟩

def signTop4face := curve 4 80 signTop4f signTop4h

def signTop4 := row signTop4face 158
theorem signTop4cdf1 : segment (cdf 4 signTop4g) signTop4f 32 1 = true := by decide +kernel

-- Wait for each batch of ten numerical checks to reach the kernel before queuing more.
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop4cdf1).isSome do throwError "missing checked theorem"
theorem signTop4cdf33 : segment (cdf 4 signTop4g) signTop4f 32 33 = true := by decide +kernel
theorem signTop4cdf65 : segment (cdf 4 signTop4g) signTop4f 16 65 = true := by decide +kernel

def signTop5g := grid Nat.mul 18446798701602677395 158 signTop4 signTop4

def signTop5f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 49194352936248118372226651 + x*(0 + x*(145825659874721973079147376 + x*(0 + x*(24671969985227944612566469 + x*(0 + x*(431065811790657872273455 + x*(0 + x*(1225607625231953640040 + x*(0 + x*(327419191834701694))))))))))
  let v := 0 + x*(112524492900739692519062199 + x*(0 + x*(35765686020046697215069988 + x*(0 + x*(2015011104208346744537751 + x*(0 + x*(25058973050823545503815 + x*(0 + x*(30441650448022510830)))))))))
  S + 442383013394 + (a - v) / d

def signTop5f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 142599341443271085258742890868885 + x*(33403974221174514382411507810148 + x*(3250116154595996606980060440874 + x*(170665990361560076829046388572 + x*(5437885019370051289764788981 + x*(99845880486842913137217558 + x*(1395231115757667440003559 + x*(5152471864055316041482 + x*(77735939864231792486 + x*(0 + x*(924774307423629))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(255835183193590907)))))))))
  S + 78063499618 + (a - v) / d

def signTop5f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 201022922750694401169578229461990 + x*(45684881235550034476743718960879 + x*(4298173562042847347814150736937 + x*(216186794014143295715962437404 + x*(6902214649380761750159730413 + x*(93532609534226094976724700 + x*(2722892729090724448086038 + x*(0 + x*(0 + x*(21884210961377818110)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(11468616848076163815205 + x*(416816954545464661983 + x*(0 + x*(213831771512793413))))))))))
  S + 354153719054 + (a - v) / d

def signTop5f (x : ℕ) := cond (Nat.ble x 20) (signTop5f0 (x-0)) (cond (Nat.ble x 120) (signTop5f1 (x-20)) (signTop5f2 (x-120)))

def signTop5h : Hull :=
  (.fork 192 (.fork 175 (.ray 18473549490718639268 1513687480666 36691976956895)
    (.ray 18473732027706636128 1480569512277 38672242260809))
    (.fork 204 (.ray 18473927790448336141 1448176131918 40084171414510)
    (.ray 18474630618724069207 1340279659242 40490788896484)))
theorem signTop5h_ok : signTop5h.valid 5 signTop5g = true := by decide +kernel

def signTop5face := curve 5 160 signTop5f signTop5h

def signTop5 := row signTop5face 208
theorem signTop5cdf1 : segment (cdf 5 signTop5g) signTop5f 32 1 = true := by decide +kernel
theorem signTop5cdf33 : segment (cdf 5 signTop5g) signTop5f 32 33 = true := by decide +kernel
theorem signTop5cdf65 : segment (cdf 5 signTop5g) signTop5f 32 65 = true := by decide +kernel
theorem signTop5cdf97 : segment (cdf 5 signTop5g) signTop5f 32 97 = true := by decide +kernel
theorem signTop5cdf129 : segment (cdf 5 signTop5g) signTop5f 32 129 = true := by decide +kernel

def signTop6g := grid Nat.mul 18446798701602677395 208 signTop5 signTop5

def signTop6f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 85575140915365220931658657 + x*(0 + x*(277733074447930662645113833 + x*(0 + x*(47819699603841063581006985 + x*(0 + x*(775343073568461675768423 + x*(0 + x*(2122629032190191265507 + x*(0 + x*(567372175882472869))))))))))
  let v := 0 + x*(184545147676251765171365064 + x*(0 + x*(44865795211491008949528339 + x*(0 + x*(2849946806372366449242876 + x*(0 + x*(42772889158683157438680 + x*(0 + x*(52700140536425494425)))))))))
  S + 765352108298 + (a - v) / d

def signTop6f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 314738625314832698496824913851033 + x*(72764422869601770955014085611918 + x*(6967332471972146126647110140225 + x*(359959530861682059336086145835 + x*(11158886802714145255286831915 + x*(204639526285103687000077923 + x*(2585654259366142856120293 + x*(12524401718234217055139 + x*(111235206122361929272 + x*(0 + x*(1092419498879595))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(271895728506315054)))))))))
  S + 94444790838 + (a - v) / d

def signTop6f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 394540327106015184690773768425650 + x*(89453153822135293079226784569350 + x*(8378694145925112383547067803832 + x*(422632232147053051232961193081 + x*(12750866936593209603763041760 + x*(237663473701512645262596689 + x*(1540276926915401973381949 + x*(104348064414429642440940 + x*(0 + x*(64619399769480075062)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(3273289377872983087703 + x*(0 + x*(478840236582476965))))))))))
  S + 470805585353 + (a - v) / d

def signTop6f (x : ℕ) := cond (Nat.ble x 20) (signTop6f0 (x-0)) (cond (Nat.ble x 120) (signTop6f1 (x-20)) (signTop6f2 (x-120)))

def signTop6hlll : Hull :=
  (.fork 169 (.ray 18503625226930955407 1849770837411 43808332197417)
    (.fork 180 (.ray 18504056983086331140 1769714033096 43074144054690)
    (.ray 18504493789183154657 1693122031980 45829987790857)))
theorem signTop6hlll_ok : signTop6hlll.valid 5 signTop6g = true := by decide +kernel

def signTop6hllr : Hull :=
  (.fork 201 (.ray 18504826440663618519 1637861354677 48747239561398)
    (.fork 211 (.ray 18505164019223679775 1584404293651 51859034737670)
    (.ray 18505628269026828434 1515832370076 49889766518733)))
theorem signTop6hllr_ok : signTop6hllr.valid 5 signTop6g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop6hllr_ok).isSome do throwError "missing checked theorem"

def signTop6hll := Hull.fork 191 signTop6hlll signTop6hllr
theorem signTop6hll_ok : signTop6hll.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hlll_ok, signTop6hllr_ok⟩

def signTop6hlrl : Hull :=
  (.fork 235 (.ray 18505989966317259865 1466358131441 40166130238453)
    (.fork 246 (.ray 18506350333887307184 1418498649383 36498563187865)
    (.ray 18506713986852134999 1372201220941 34565951916376)))
theorem signTop6hlrl_ok : signTop6hlrl.valid 5 signTop6g = true := by decide +kernel

def signTop6hlrr : Hull :=
  (.fork 271 (.ray 18507080670633888054 1327414863294 34876116646857)
    (.fork 284 (.ray 18507454823290576507 1284090257611 33311332123402)
    (.ray 18507831504524587516 1242179694749 35051793369321)))
theorem signTop6hlrr_ok : signTop6hlrr.valid 5 signTop6g = true := by decide +kernel

def signTop6hlr := Hull.fork 258 signTop6hlrl signTop6hlrr
theorem signTop6hlr_ok : signTop6hlr.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hlrl_ok, signTop6hlrr_ok⟩

def signTop6hl := Hull.fork 224 signTop6hll signTop6hlr
theorem signTop6hl_ok : signTop6hl.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hll_ok, signTop6hlr_ok⟩

def signTop6hrll : Hull :=
  (.fork 313 (.ray 18508213763163664586 1201637022711 37205990601384)
    (.fork 329 (.ray 18508601420862490049 1162417595821 40323311148152)
    (.ray 18509000360076794471 1124478225569 38585413093167)))
theorem signTop6hrll_ok : signTop6hrll.valid 5 signTop6g = true := by decide +kernel

def signTop6hrlr : Hull :=
  (.fork 362 (.ray 18509406989672503609 1087777133040 35066513193752)
    (.fork 380 (.ray 18509820015318136059 1052273902918 31233508349697)
    (.ray 18510238158026792605 1017929438972 28881838902015)))
theorem signTop6hrlr_ok : signTop6hrlr.valid 5 signTop6g = true := by decide +kernel

def signTop6hrl := Hull.fork 345 signTop6hrll signTop6hrlr
theorem signTop6hrl_ok : signTop6hrl.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hrll_ok, signTop6hrlr_ok⟩

def signTop6hrrl : Hull :=
  (.fork 420 (.ray 18510662113913913462 984705921008 27855011674474)
    (.fork 443 (.ray 18511091009754356296 952566763221 29729327859029)
    (.ray 18511528333739206917 921476573903 31910545225918)))
theorem signTop6hrrl_ok : signTop6hrrl.valid 5 signTop6g = true := by decide +kernel

def signTop6hrrr : Hull :=
  (.fork 494 (.ray 18511976673766122198 891401116475 32730370020876)
    (.fork 522 (.ray 18512441290181469610 862307271782 26934935709110)
    (.ray 18512913794888447664 834163001622 24200441048673)))
theorem signTop6hrrr_ok : signTop6hrrr.valid 5 signTop6g = true := by decide +kernel

def signTop6hrr := Hull.fork 468 signTop6hrrl signTop6hrrr
theorem signTop6hrr_ok : signTop6hrr.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hrrl_ok, signTop6hrrr_ok⟩

def signTop6hr := Hull.fork 400 signTop6hrl signTop6hrr
theorem signTop6hr_ok : signTop6hr.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hrl_ok, signTop6hrr_ok⟩

def signTop6h := Hull.fork 298 signTop6hl signTop6hr
theorem signTop6h_ok : signTop6h.valid 5 signTop6g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop6hl_ok, signTop6hr_ok⟩

def signTop6face := curve 5 160 signTop6f signTop6h

def signTop6 := row signTop6face 546
theorem signTop6cdf1 : segment (cdf 5 signTop6g) signTop6f 32 1 = true := by decide +kernel
theorem signTop6cdf33 : segment (cdf 5 signTop6g) signTop6f 32 33 = true := by decide +kernel
theorem signTop6cdf65 : segment (cdf 5 signTop6g) signTop6f 32 65 = true := by decide +kernel
theorem signTop6cdf97 : segment (cdf 5 signTop6g) signTop6f 32 97 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop6cdf97).isSome do throwError "missing checked theorem"
theorem signTop6cdf129 : segment (cdf 5 signTop6g) signTop6f 32 129 = true := by decide +kernel

def signTop7g := grid Nat.mul 18446798701602677395 546 signTop6 signTop6

def signTop7f (_ : ℕ) := 18542381904609080033

def signTop7hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18544426492497993748 22380256095609 655228339064529)
    (.ray 18545950619744063434 15883642049577 648792040579013))
    (.fork 6 (.ray 18548258250246638844 10549038574962 691346577337208)
    (.ray 18550027396981922357 8089540968120 737540213497652)))
theorem signTop7hlll_ok : signTop7hlll.valid 7 signTop7g = true := by decide +kernel

def signTop7hllrl : Hull :=
  (.fork 13 (.ray 18552854593888391141 5869705812039 317644188627514)
    (.ray 18555142329655033639 4501189876203 199655177838908))
theorem signTop7hllrl_ok : signTop7hllrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hllrr : Hull :=
  (.fork 24 (.ray 18557279923144244471 3568202202479 152604881618209)
    (.fork 32 (.ray 18559237690085692277 2924035935752 153086536355915)
    (.ray 18561347349515794754 2396160774641 171267994584372)))
theorem signTop7hllrr_ok : signTop7hllrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hllr := Hull.fork 18 signTop7hllrl signTop7hllrr
theorem signTop7hllr_ok : signTop7hllr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hllrl_ok, signTop7hllrr_ok⟩

def signTop7hll := Hull.fork 9 signTop7hlll signTop7hllr
theorem signTop7hll_ok : signTop7hll.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlll_ok, signTop7hllr_ok⟩

def signTop7hlrll : Hull :=
  (.fork 54 (.ray 18563496640580544145 1985422373574 202142268011503)
    (.ray 18565782558390211636 1663388050107 114475073385567))
theorem signTop7hlrll_ok : signTop7hlrll.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrlr : Hull :=
  (.fork 85 (.ray 18568008930502470175 1409087463716 81618089252678)
    (.fork 107 (.ray 18570205834540344296 1206940980195 74673740436323)
    (.ray 18572380673758660596 1045292475704 86282356210729)))
theorem signTop7hlrlr_ok : signTop7hlrlr.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrl := Hull.fork 68 signTop7hlrll signTop7hlrlr
theorem signTop7hlrl_ok : signTop7hlrl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlrll_ok, signTop7hlrlr_ok⟩

def signTop7hlrrl : Hull :=
  (.fork 161 (.ray 18574415144077214435 925543919098 77632153291863)
    (.ray 18575459878084112507 875746660306 44910437514123))
theorem signTop7hlrrl_ok : signTop7hlrrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrrr : Hull :=
  (.fork 196 (.ray 18577174042577895317 801583598902 71644558846355)
    (.fork 217 (.ray 18579870199474172179 694225582137 63553734373875)
    (.ray 18581113645023337263 649648384655 47918736771651)))
theorem signTop7hlrrr_ok : signTop7hlrrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hlrr := Hull.fork 184 signTop7hlrrl signTop7hlrrr
theorem signTop7hlrr_ok : signTop7hlrr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlrrl_ok, signTop7hlrrr_ok⟩

def signTop7hlr := Hull.fork 134 signTop7hlrl signTop7hlrr
theorem signTop7hlr_ok : signTop7hlr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hlrl_ok, signTop7hlrr_ok⟩

def signTop7hl := Hull.fork 42 signTop7hll signTop7hlr
theorem signTop7hl_ok : signTop7hl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hll_ok, signTop7hlr_ok⟩

def signTop7hrll : Hull :=
  (.fork 299 (.fork 270 (.ray 18582406873599962399 607933551492 48929447151251)
    (.ray 18583743092798003521 568897286223 53674103610392))
    (.fork 331 (.ray 18585127085200874278 532367594251 58612546169126)
    (.ray 18586571819166745366 498183524991 51161140810211)))
theorem signTop7hrll_ok : signTop7hrll.valid 7 signTop7g = true := by decide +kernel

def signTop7hrlrl : Hull :=
  (.fork 402 (.ray 18588066430955812084 466194462722 40257927632682)
    (.ray 18589604602382111076 436259462969 36198504770442))
theorem signTop7hrlrl_ok : signTop7hrlrl.valid 7 signTop7g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop7hrlrl_ok).isSome do throwError "missing checked theorem"

def signTop7hrlrr : Hull :=
  (.fork 491 (.ray 18591193273603338886 408246631500 35418706889739)
    (.fork 544 (.ray 18592836858654468487 382032543195 37324080156421)
    (.ray 18594251731055464387 361477955749 40314023392838)))
theorem signTop7hrlrr_ok : signTop7hrlrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hrlr := Hull.fork 444 signTop7hrlrl signTop7hrlrr
theorem signTop7hrlr_ok : signTop7hrlr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrlrl_ok, signTop7hrlrr_ok⟩

def signTop7hrl := Hull.fork 365 signTop7hrll signTop7hrlr
theorem signTop7hrl_ok : signTop7hrl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrll_ok, signTop7hrlr_ok⟩

def signTop7hrrll : Hull :=
  (.fork 656 (.ray 18596014385353528715 338266949653 37956556680398)
    (.ray 18597537578025554025 320067092807 31293898298229))
theorem signTop7hrrll_ok : signTop7hrrll.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrlr : Hull :=
  (.fork 779 (.ray 18599105960190105315 302846447171 27128253078824)
    (.fork 850 (.ray 18600719193386612907 286552328012 28576129851848)
    (.ray 18602383736150601223 271134885208 32550688898961)))
theorem signTop7hrrlr_ok : signTop7hrrlr.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrl := Hull.fork 714 signTop7hrrll signTop7hrrlr
theorem signTop7hrrl_ok : signTop7hrrl.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrrll_ok, signTop7hrrlr_ok⟩

def signTop7hrrrl : Hull :=
  (.fork 1010 (.ray 18604108075777057046 256546950732 32071340072850)
    (.ray 18605893643224269177 242743894351 25780170555168))
theorem signTop7hrrrl_ok : signTop7hrrrl.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrrr : Hull :=
  (.fork 1244 (.ray 18607735218892331863 229683487084 22577165570725)
    (.fork 1433 (.ray 18610805616767205112 210232621522 26278479665923)
    (.ray 18614060036271887361 192428962627 24325753982776)))
theorem signTop7hrrrr_ok : signTop7hrrrr.valid 7 signTop7g = true := by decide +kernel

def signTop7hrrr := Hull.fork 1103 signTop7hrrrl signTop7hrrrr
theorem signTop7hrrr_ok : signTop7hrrr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrrrl_ok, signTop7hrrrr_ok⟩

def signTop7hrr := Hull.fork 927 signTop7hrrl signTop7hrrr
theorem signTop7hrr_ok : signTop7hrr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrrl_ok, signTop7hrrr_ok⟩

def signTop7hr := Hull.fork 593 signTop7hrl signTop7hrr
theorem signTop7hr_ok : signTop7hr.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hrl_ok, signTop7hrr_ok⟩

def signTop7h := Hull.fork 244 signTop7hl signTop7hr
theorem signTop7h_ok : signTop7h.valid 7 signTop7g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop7hl_ok, signTop7hr_ok⟩

def signTop7face := curve 7 1 signTop7f signTop7h

def signTop7 := row signTop7face 1501
theorem signTop7cdf1 : segment (cdf 7 signTop7g) signTop7f 1 1 = true := by decide +kernel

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop8hllrl_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop8hrllrl_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop8hrrrrl_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop10cdf1).isSome do throwError "missing checked theorem"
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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop12hllr_ok).isSome do throwError "missing checked theorem"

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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop12cdf97).isSome do throwError "missing checked theorem"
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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop14cdf1).isSome do throwError "missing checked theorem"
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
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop15hrlr_ok).isSome do throwError "missing checked theorem"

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

def signTop16g := grid Nat.mul 18446798701602677395 546 signTop12 signTop15

def signTop16f (_ : ℕ) := 18516510471374841174

def signTop16hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18518300447454248126 20167291006068 580977075056833)
    (.ray 18519661912924422398 14313063714802 609297171522309))
    (.fork 6 (.ray 18521736766247209510 9611675541962 631909485195707)
    (.ray 18523360048806020123 7370723172207 672478764530675)))
theorem signTop16hlll_ok : signTop16hlll.valid 7 signTop16g = true := by decide +kernel

def signTop16hllrl : Hull :=
  (.fork 13 (.ray 18525954168815777052 5348137405241 291102607667394)
    (.ray 18528092849064862453 4101224612593 160612905476451))
theorem signTop16hllrl_ok : signTop16hllrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hllrr : Hull :=
  (.fork 25 (.ray 18529963136333597093 3287300357563 140602536422608)
    (.fork 33 (.ray 18531998627555693693 2634906561238 144730908584748)
    (.ray 18533874714221033292 2183243501155 167885892052861)))
theorem signTop16hllrr_ok : signTop16hllrr.valid 7 signTop16g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop16hllrr_ok).isSome do throwError "missing checked theorem"

def signTop16hllr := Hull.fork 18 signTop16hllrl signTop16hllrr
theorem signTop16hllr_ok : signTop16hllr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hllrl_ok, signTop16hllrr_ok⟩

def signTop16hll := Hull.fork 9 signTop16hlll signTop16hllr
theorem signTop16hll_ok : signTop16hll.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlll_ok, signTop16hllr_ok⟩

def signTop16hlrl : Hull :=
  (.fork 70 (.fork 55 (.ray 18535790802662911656 1829122708917 191242946454689)
    (.ray 18537953813851587866 1532440097729 107715304949497))
    (.fork 89 (.ray 18540080099479019703 1298158977675 69537712074164)
    (.ray 18542175190313720962 1111926199977 71875915750129)))
theorem signTop16hlrl_ok : signTop16hlrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrrl : Hull :=
  (.fork 142 (.ray 18544270209492517576 963003253222 88351050401818)
    (.ray 18546286905586723304 852681738181 59967495457176))
theorem signTop16hlrrl_ok : signTop16hlrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrrr : Hull :=
  (.fork 193 (.ray 18547495296354770822 797929848867 72083014594930)
    (.fork 209 (.ray 18550326108277441590 683459514556 62463701912062)
    (.ray 18551700846997032000 632538311526 47309209768272)))
theorem signTop16hlrrr_ok : signTop16hlrrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hlrr := Hull.fork 175 signTop16hlrrl signTop16hlrrr
theorem signTop16hlrr_ok : signTop16hlrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlrrl_ok, signTop16hlrrr_ok⟩

def signTop16hlr := Hull.fork 112 signTop16hlrl signTop16hlrr
theorem signTop16hlr_ok : signTop16hlr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hlrl_ok, signTop16hlrr_ok⟩

def signTop16hl := Hull.fork 43 signTop16hll signTop16hlr
theorem signTop16hl_ok : signTop16hl.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hll_ok, signTop16hlr_ok⟩

def signTop16hrll : Hull :=
  (.fork 300 (.fork 266 (.ray 18552930487878310809 591922140136 47245419875893)
    (.ray 18554423333072203306 547820936138 53924292335802))
    (.fork 332 (.ray 18555756404753690748 512644586140 58596176867729)
    (.ray 18557152153712287691 479726958869 49357048827609)))
theorem signTop16hrll_ok : signTop16hrll.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlrl : Hull :=
  (.fork 405 (.ray 18558598347944100535 448923018575 37312700156373)
    (.ray 18560088192250500656 420097042454 33767957388798))
theorem signTop16hrlrl_ok : signTop16hrlrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlrr : Hull :=
  (.fork 496 (.ray 18561627669006793917 393122022656 34551247176865)
    (.fork 551 (.ray 18563223627852406609 367879106679 38839262325059)
    (.ray 18564881608535294651 344257073712 45117458083340)))
theorem signTop16hrlrr_ok : signTop16hrlrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hrlr := Hull.fork 448 signTop16hrlrl signTop16hrlrr
theorem signTop16hrlr_ok : signTop16hrlr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrlrl_ok, signTop16hrlrr_ok⟩

def signTop16hrl := Hull.fork 366 signTop16hrll signTop16hrlr
theorem signTop16hrl_ok : signTop16hrl.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrll_ok, signTop16hrlr_ok⟩

def signTop16hrrl : Hull :=
  (.fork 726 (.fork 666 (.ray 18566328781849296588 325734928802 34029351257542)
    (.ray 18567815542257798020 308209335242 29602144898046))
    (.fork 793 (.ray 18569349726863352114 291626675346 27270751387829)
    (.ray 18570934098201634129 275936216230 26829795753693)))
theorem signTop16hrrl_ok : signTop16hrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrrl : Hull :=
  (.fork 946 (.ray 18572567691790217132 261089954603 31025772310538)
    (.ray 18574262707998528274 247042469909 30607745856356))
theorem signTop16hrrrl_ok : signTop16hrrrl.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrrr : Hull :=
  (.fork 1167 (.ray 18576021363265041775 233750785362 23357409285260)
    (.fork 1346 (.ray 18578953741554924266 213955478530 22291465337299)
    (.ray 18582053299870229131 195836547553 25804680952263)))
theorem signTop16hrrrr_ok : signTop16hrrrr.valid 7 signTop16g = true := by decide +kernel

def signTop16hrrr := Hull.fork 1033 signTop16hrrrl signTop16hrrrr
theorem signTop16hrrr_ok : signTop16hrrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrrrl_ok, signTop16hrrrr_ok⟩

def signTop16hrr := Hull.fork 866 signTop16hrrl signTop16hrrr
theorem signTop16hrr_ok : signTop16hrr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrrl_ok, signTop16hrrr_ok⟩

def signTop16hr := Hull.fork 611 signTop16hrl signTop16hrr
theorem signTop16hr_ok : signTop16hr.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hrl_ok, signTop16hrr_ok⟩

def signTop16h := Hull.fork 238 signTop16hl signTop16hr
theorem signTop16h_ok : signTop16h.valid 7 signTop16g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop16hl_ok, signTop16hr_ok⟩

def signTop16face := curve 7 1 signTop16f signTop16h

def signTop16 := row signTop16face 1501
theorem signTop16cdf1 : segment (cdf 7 signTop16g) signTop16f 1 1 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop16cdf1).isSome do throwError "missing checked theorem"

def signTop17g := grid Nat.mul 18446798701602677395 546 signTop15 signTop15

def signTop17f (_ : ℕ) := 18496325665759926879

def signTop17hlll : Hull :=
  (.fork 4 (.fork 2 (.ray 18497941604127189948 18401342026943 539662878684898)
    (.ray 18499176870130621373 13204995136207 554128358180682))
    (.fork 6 (.ray 18501083959476070509 8867572401787 593474589668709)
    (.ray 18502593111995245590 6800106921809 637564057162747)))
theorem signTop17hlll_ok : signTop17hlll.valid 7 signTop17g = true := by decide +kernel

def signTop17hllrl : Hull :=
  (.fork 13 (.ray 18504959419506344888 4988981645059 262114969470011)
    (.ray 18506949353259752538 3825805652346 150422393956503))
theorem signTop17hllrl_ok : signTop17hllrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hllrr : Hull :=
  (.fork 25 (.ray 18508613874973491022 3100647849401 135209459596403)
    (.fork 34 (.ray 18510530276086825980 2485296892229 137767783851786)
    (.ray 18512526061773298682 2014224235172 160256624102275)))
theorem signTop17hllrr_ok : signTop17hllrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hllr := Hull.fork 18 signTop17hllrl signTop17hllrr
theorem signTop17hllr_ok : signTop17hllr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hllrl_ok, signTop17hllrr_ok⟩

def signTop17hll := Hull.fork 9 signTop17hlll signTop17hllr
theorem signTop17hll_ok : signTop17hll.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlll_ok, signTop17hllr_ok⟩

def signTop17hlrl : Hull :=
  (.fork 76 (.fork 59 (.ray 18514515139142543979 1668955566015 154508873996155)
    (.ray 18516727024617392978 1382871198100 82441812584231))
    (.fork 97 (.ray 18518786655599934723 1171456335189 65877084938601)
    (.ray 18520848336766621173 1003400210318 72358564715484)))
theorem signTop17hlrl_ok : signTop17hlrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrrl : Hull :=
  (.fork 150 (.ray 18522771270061916621 878677866564 93860646176167)
    (.ray 18523876376939502839 822256729417 56051634318056))
theorem signTop17hlrrl_ok : signTop17hlrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrrr : Hull :=
  (.fork 193 (.ray 18525029510224213190 769458472552 72531979665617)
    (.fork 210 (.ray 18527762450413216392 659072617560 58446235797319)
    (.ray 18529091746714750975 609968362142 46151605065442)))
theorem signTop17hlrrr_ok : signTop17hlrrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hlrr := Hull.fork 174 signTop17hlrrl signTop17hlrrr
theorem signTop17hlrr_ok : signTop17hlrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlrrl_ok, signTop17hlrrr_ok⟩

def signTop17hlr := Hull.fork 123 signTop17hlrl signTop17hlrr
theorem signTop17hlr_ok : signTop17hlr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hlrl_ok, signTop17hlrr_ok⟩

def signTop17hl := Hull.fork 45 signTop17hll signTop17hlr
theorem signTop17hl_ok : signTop17hl.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hll_ok, signTop17hlr_ok⟩

def signTop17hrll : Hull :=
  (.fork 303 (.fork 268 (.ray 18530286504020591007 570801438830 45248111987343)
    (.ray 18531736772109999877 528273834286 52680708057841))
    (.fork 335 (.ray 18533032471286631329 494352631091 60417113460824)
    (.ray 18534397819779964962 462609555887 46812076243931)))
theorem signTop17hrll_ok : signTop17hrll.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlrl : Hull :=
  (.fork 411 (.ray 18535809023562656229 432904748026 36542772580096)
    (.ray 18537266921046799332 405107327505 33960507166607))
theorem signTop17hrlrl_ok : signTop17hrlrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlrr : Hull :=
  (.fork 506 (.ray 18538777924766569189 379094818308 32973494853487)
    (.fork 562 (.ray 18540345667463128958 354752608781 37527239079838)
    (.ray 18541981845429107312 331973446638 38754638038978)))
theorem signTop17hrlrr_ok : signTop17hrlrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hrlr := Hull.fork 455 signTop17hrlrl signTop17hrlrr
theorem signTop17hrlr_ok : signTop17hrlr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrlrl_ok, signTop17hrlrr_ok⟩

def signTop17hrl := Hull.fork 371 signTop17hrll signTop17hrlr
theorem signTop17hrl_ok : signTop17hrl.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrll_ok, signTop17hrlr_ok⟩

def signTop17hrrl : Hull :=
  (.fork 745 (.fork 681 (.ray 18543404001144880092 314112200626 31492261642615)
    (.ray 18544870719004201647 297211947465 26735529036595))
    (.fork 814 (.ray 18546384995637313630 281220982629 25826391605341)
    (.ray 18547950120643177949 266090383464 27840556578635)))
theorem signTop17hrrl_ok : signTop17hrrl.valid 7 signTop17g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop17hrrl_ok).isSome do throwError "missing checked theorem"

def signTop17hrrrl : Hull :=
  (.fork 973 (.ray 18549570372256343503 251773859510 29730095886159)
    (.ray 18551251013544048084 238227610888 28489274330715))
theorem signTop17hrrrl_ok : signTop17hrrrl.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrrr : Hull :=
  (.fork 1202 (.ray 18552994226144402950 225410194290 23550115675168)
    (.fork 1390 (.ray 18555908386282600609 206321214751 22541219309453)
    (.ray 18558999065212234082 188848795372 22216379742009)))
theorem signTop17hrrrr_ok : signTop17hrrrr.valid 7 signTop17g = true := by decide +kernel

def signTop17hrrr := Hull.fork 1063 signTop17hrrrl signTop17hrrrr
theorem signTop17hrrr_ok : signTop17hrrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrrrl_ok, signTop17hrrrr_ok⟩

def signTop17hrr := Hull.fork 889 signTop17hrrl signTop17hrrr
theorem signTop17hrr_ok : signTop17hrr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrrl_ok, signTop17hrrr_ok⟩

def signTop17hr := Hull.fork 624 signTop17hrl signTop17hrr
theorem signTop17hr_ok : signTop17hr.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hrl_ok, signTop17hrr_ok⟩

def signTop17h := Hull.fork 240 signTop17hl signTop17hr
theorem signTop17h_ok : signTop17h.valid 7 signTop17g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop17hl_ok, signTop17hr_ok⟩

def signTop17face := curve 7 1 signTop17f signTop17h

def signTop17 := row signTop17face 1501
theorem signTop17cdf1 : segment (cdf 7 signTop17g) signTop17f 1 1 = true := by decide +kernel

def signTop18g := grid Nat.mul 18446798701602677395 1501 signTop16 signTop17

def signTop18f (_ : ℕ) := 18604748102564247805

def signTop18hllll : Hull :=
  (.fork 2 (.ray 18608183469886154548 17483008871121 863136731458145)
    (.ray 18610857822884947563 12271495968668 806585856304300))
theorem signTop18hllll_ok : signTop18hllll.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrl : Hull :=
  (.ray 18614681597538504138 8240698149296 876122735539796)
theorem signTop18hlllrl_ok : signTop18hlllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllrr : Hull :=
  (.fork 11 (.ray 18618838521317710033 5784227123807 937712117748023)
    (.ray 18623745984059207964 4150821767497 510528328824798))
theorem signTop18hlllrr_ok : signTop18hlllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlllr := Hull.fork 7 signTop18hlllrl signTop18hlllrr
theorem signTop18hlllr_ok : signTop18hlllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlllrl_ok, signTop18hlllrr_ok⟩

def signTop18hlll := Hull.fork 4 signTop18hllll signTop18hlllr
theorem signTop18hlll_ok : signTop18hlll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllll_ok, signTop18hlllr_ok⟩

def signTop18hllrl : Hull :=
  (.fork 23 (.ray 18628059257319758606 3148048216281 261312772179782)
    (.ray 18632436307558793081 2414083978768 187398289693417))
theorem signTop18hllrl_ok : signTop18hllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrl : Hull :=
  (.ray 18637239559868582505 1851242756196 182508492279725)
theorem signTop18hllrrl_ok : signTop18hllrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrrr : Hull :=
  (.fork 68 (.ray 18642159492388824586 1451382182573 204925341304619)
    (.ray 18646902687809018022 1176281665091 213131196219388))
theorem signTop18hllrrr_ok : signTop18hllrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hllrr := Hull.fork 49 signTop18hllrrl signTop18hllrrr
theorem signTop18hllrr_ok : signTop18hllrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrrl_ok, signTop18hllrrr_ok⟩

def signTop18hllr := Hull.fork 34 signTop18hllrl signTop18hllrr
theorem signTop18hllr_ok : signTop18hllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hllrl_ok, signTop18hllrr_ok⟩

def signTop18hll := Hull.fork 16 signTop18hlll signTop18hllr
theorem signTop18hll_ok : signTop18hll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlll_ok, signTop18hllr_ok⟩

def signTop18hlrll : Hull :=
  (.fork 125 (.ray 18651999559961062973 963927957026 99150378115798)
    (.ray 18657536720806328936 789910387887 99578127881823))
theorem signTop18hlrll_ok : signTop18hlrll.valid 8 signTop18g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop18hlrll_ok).isSome do throwError "missing checked theorem"

def signTop18hlrlrl : Hull :=
  (.ray 18663523419157844232 640187758602 83124000488112)
theorem signTop18hlrlrl_ok : signTop18hlrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlrr : Hull :=
  (.fork 266 (.ray 18668903721267945534 536349686423 115441539037181)
    (.ray 18674873817972747974 449354087548 56880770160144))
theorem signTop18hlrlrr_ok : signTop18hlrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrlr := Hull.fork 204 signTop18hlrlrl signTop18hlrlrr
theorem signTop18hlrlr_ok : signTop18hlrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrlrl_ok, signTop18hlrlrr_ok⟩

def signTop18hlrl := Hull.fork 156 signTop18hlrll signTop18hlrlr
theorem signTop18hlrl_ok : signTop18hlrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrll_ok, signTop18hlrlr_ok⟩

def signTop18hlrrl : Hull :=
  (.fork 436 (.ray 18680888790304497547 380656342633 55337952381192)
    (.ray 18686959768435549451 326047708978 70070043132462))
theorem signTop18hlrrl_ok : signTop18hlrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrl : Hull :=
  (.ray 18693563726779456153 279273183247 48714782153467)
theorem signTop18hlrrrl_ok : signTop18hlrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrrr : Hull :=
  (.fork 814 (.ray 18700172039634240392 241869455014 38668365315659)
    (.ray 18703917583262605093 223848952902 45487028653059))
theorem signTop18hlrrrr_ok : signTop18hlrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hlrrr := Hull.fork 690 signTop18hlrrrl signTop18hlrrrr
theorem signTop18hlrrr_ok : signTop18hlrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrrl_ok, signTop18hlrrrr_ok⟩

def signTop18hlrr := Hull.fork 550 signTop18hlrrl signTop18hlrrr
theorem signTop18hlrr_ok : signTop18hlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrrl_ok, signTop18hlrrr_ok⟩

def signTop18hlr := Hull.fork 342 signTop18hlrl signTop18hlrr
theorem signTop18hlr_ok : signTop18hlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hlrl_ok, signTop18hlrr_ok⟩

def signTop18hl := Hull.fork 92 signTop18hll signTop18hlr
theorem signTop18hl_ok : signTop18hl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hll_ok, signTop18hlr_ok⟩

def signTop18hrlll : Hull :=
  (.fork 1036 (.ray 18707866034620042506 207171069668 44518168920330)
    (.ray 18711968537870419685 191735773391 33470908026460))
theorem signTop18hrlll_ok : signTop18hrlll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrl : Hull :=
  (.ray 18716270434076175317 177450485035 33359538236315)
theorem signTop18hrllrl_ok : signTop18hrllrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllrr : Hull :=
  (.fork 1471 (.ray 18720088759159368431 166056140721 31705325557106)
    (.ray 18724738249131946148 153684115347 38675335685209))
theorem signTop18hrllrr_ok : signTop18hrllrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrllr := Hull.fork 1309 signTop18hrllrl signTop18hrllrr
theorem signTop18hrllr_ok : signTop18hrllr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrllrl_ok, signTop18hrllrr_ok⟩

def signTop18hrll := Hull.fork 1177 signTop18hrlll signTop18hrllr
theorem signTop18hrll_ok : signTop18hrll.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlll_ok, signTop18hrllr_ok⟩

def signTop18hrlrl : Hull :=
  (.fork 1827 (.ray 18728916474449794586 143815842935 34210519265460)
    (.ray 18733242988000825412 134581226124 25040837693949))
theorem signTop18hrlrl_ok : signTop18hrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrrl : Hull :=
  (.ray 18737757724309163484 125939576999 26295928775883)
theorem signTop18hrlrrl_ok : signTop18hrlrrl.valid 8 signTop18g = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop18hrlrrl_ok).isSome do throwError "missing checked theorem"

def signTop18hrlrrr : Hull :=
  (.fork 2481 (.ray 18741643605608355777 119163620096 30496669939001)
    (.ray 18746505368588436786 111511957060 27514979446986))
theorem signTop18hrlrrr_ok : signTop18hrlrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrlrr := Hull.fork 2243 signTop18hrlrrl signTop18hrlrrr
theorem signTop18hrlrr_ok : signTop18hrlrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrrl_ok, signTop18hrlrrr_ok⟩

def signTop18hrlr := Hull.fork 2042 signTop18hrlrl signTop18hrlrr
theorem signTop18hrlr_ok : signTop18hrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrlrl_ok, signTop18hrlrr_ok⟩

def signTop18hrl := Hull.fork 1653 signTop18hrll signTop18hrlr
theorem signTop18hrl_ok : signTop18hrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrll_ok, signTop18hrlr_ok⟩

def signTop18hrrll : Hull :=
  (.fork 3017 (.ray 18750713765366583144 105512252811 23375678603262)
    (.ray 18755946155581281843 98737163198 22435382161074))
theorem signTop18hrrll_ok : signTop18hrrll.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrl : Hull :=
  (.ray 18760493407525387463 93424784210 23641257475663)
theorem signTop18hrrlrl_ok : signTop18hrrlrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlrr : Hull :=
  (.fork 4011 (.ray 18765188872209226656 88398228408 20256864358015)
    (.ray 18770073410204890193 83642117578 18562318765561))
theorem signTop18hrrlrr_ok : signTop18hrrlrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrlr := Hull.fork 3647 signTop18hrrlrl signTop18hrrlrr
theorem signTop18hrrlr_ok : signTop18hrrlr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrlrl_ok, signTop18hrrlrr_ok⟩

def signTop18hrrl := Hull.fork 3345 signTop18hrrll signTop18hrrlr
theorem signTop18hrrl_ok : signTop18hrrl.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrll_ok, signTop18hrrlr_ok⟩

def signTop18hrrrl : Hull :=
  (.fork 4787 (.ray 18775110075607949430 79141900907 21464985652816)
    (.ray 18779309276899942717 75716694094 19079600871108))
theorem signTop18hrrrl_ok : signTop18hrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrl : Hull :=
  (.ray 18784751145557391318 71642890860 17033876556997)
theorem signTop18hrrrrl_ok : signTop18hrrrrl.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrrr : Hull :=
  (.fork 6821 (.ray 18793748153110045127 65575775386 20645076599775)
    (.ray 18803450454194211429 60022456742 14920133887886))
theorem signTop18hrrrrr_ok : signTop18hrrrrr.valid 8 signTop18g = true := by decide +kernel

def signTop18hrrrr := Hull.fork 5795 signTop18hrrrrl signTop18hrrrrr
theorem signTop18hrrrr_ok : signTop18hrrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrrl_ok, signTop18hrrrrr_ok⟩

def signTop18hrrr := Hull.fork 5217 signTop18hrrrl signTop18hrrrr
theorem signTop18hrrr_ok : signTop18hrrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrrl_ok, signTop18hrrrr_ok⟩

def signTop18hrr := Hull.fork 4375 signTop18hrrl signTop18hrrr
theorem signTop18hrr_ok : signTop18hrr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrrl_ok, signTop18hrrr_ok⟩

def signTop18hr := Hull.fork 2738 signTop18hrl signTop18hrr
theorem signTop18hr_ok : signTop18hr.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hrl_ok, signTop18hrr_ok⟩

def signTop18h := Hull.fork 925 signTop18hl signTop18hr
theorem signTop18h_ok : signTop18h.valid 8 signTop18g = true :=
  Bool.and_eq_true_iff.mpr ⟨signTop18hl_ok, signTop18hr_ok⟩

def signTop18face := curve 8 1 signTop18f signTop18h

def signTop18 := row signTop18face 7260
theorem signTop18cdf1 : segment (cdf 8 signTop18g) signTop18f 1 1 = true := by decide +kernel
theorem signTop18mono1 : segment signTop18face (later signTop18face) 2500 1 = true := by decide +kernel
theorem signTop18mono2501 : segment signTop18face (later signTop18face) 2500 2501 = true := by decide +kernel
run_cmd unless ((← Lean.getEnv).toKernelEnv.find? ``signTop18mono2501).isSome do throwError "missing checked theorem"
theorem signTop18mono5001 : segment signTop18face (later signTop18face) 2259 5001 = true := by decide +kernel

end
end Next60.Cost.Fraction
