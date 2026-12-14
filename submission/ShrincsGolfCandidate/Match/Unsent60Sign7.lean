-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Layer2

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

/-! ### Sparse top tree
The deep and shallow branches use separate envelopes. Both rates have the
same eighteen distinct internal shapes below the root. The root needs just
one match, so its tail uses ur without the offer tilt. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def shapeTop0 := Shp.tip 5
def shapeTop1 := Shp.join 0 12 shapeTop0 shapeTop0
def shapeTop2 := Shp.join 0 114 shapeTop1 shapeTop1
def shapeTop3 := Shp.join 4 120 shapeTop2 shapeTop2
def shapeTop4 := Shp.join 4 158 shapeTop3 shapeTop3
def shapeTop5 := Shp.join 5 208 shapeTop4 shapeTop4
def shapeTop6 := Shp.join 5 546 shapeTop5 shapeTop5
def shapeTop7 := Shp.join 7 1501 shapeTop6 shapeTop6
def shapeTop8 := Shp.join 8 7260 shapeTop7 shapeTop7
def shapeTop9 := Shp.join 0 120 shapeTop1 shapeTop1
def shapeTop10 := Shp.join 4 158 shapeTop3 shapeTop9
def shapeTop11 := Shp.join 5 208 shapeTop4 shapeTop10
def shapeTop12 := Shp.join 5 546 shapeTop5 shapeTop11
def shapeTop13 := Shp.join 4 158 shapeTop9 shapeTop9
def shapeTop14 := Shp.join 5 208 shapeTop13 shapeTop13
def shapeTop15 := Shp.join 5 546 shapeTop14 shapeTop14
def shapeTop16 := Shp.join 7 1501 shapeTop12 shapeTop15
def shapeTop17 := Shp.join 7 1501 shapeTop15 shapeTop15
def shapeTop18 := Shp.join 8 7260 shapeTop16 shapeTop17

theorem shape3 : tr 3 = .join 19 1 shapeTop8 shapeTop18 := by rfl

def topStep (s : ℕ) := cond (Nat.blt s 2000) 1
  (cond (Nat.blt s 3000) 3 (cond (Nat.blt s 4500) 11 149))

theorem top_join {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {zn price : ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn)
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18))
    {A B : List ℕ} (a : Tb A) (d : Tb B) (la : 7260 < A.length) (ld : 7260 < B.length)
    (ba : Bd π res z shapeTop8 A) (bd : Bd π res z shapeTop18 B)
    {f g : ℕ → ℕ} (mf : Major 7260 A f) (mg : Major 7260 B g)
    (ok : sparseTest zn 14520 f g topStep (ur (2^19)) 1441 price = true) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ price / S := by
  refine (join_rhs hz a.1 d.1 la ld 19 1 1 shapeTop8 shapeTop18 bal.1 rfl (by decide) ba bd).trans ?_
  refine sparse_ok hz hu mf mg (by decide) (by decide) a.1 d.1 la ld
    (pr2_le 19 1 0) (pr2_anti 19 1) ?_ ok
  intro s _
  simpa only [Kadd] using ur_ok 19 s

/-! Top tree at the signing rate. -/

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

end
end Next60.Cost.Fraction
