import ShrincsGolfCandidate.F5_2871.OccNumeric
import ShrincsGolfCandidate.F5_2871.OccLocalTables
import ShrincsGolfCandidate.F5_2871.BgsCode

/-!
# F5_2871 12-Round Model E & Firewall Occupancy DP, Soundness, and Pricing Certificate

Defines the exact `2^224`-scaled integer DP (`f5Inside`, `f5InLower6`, `f5InUpper6`, `pBUHi`),
rational DP soundness lemmas (`scoreTerm_le`, `scoreStepG_le`, `scoreStepGL_le`, `scoreInitial_le`),
and the Pure-Additive Radix-19 pricing theorem:
`HMSG_ACCEPT_COUNT * grandUpper ≤ rLoWeight19 * unit`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccDP

open scoped BigOperators
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.BgsCode

set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

/-! ### Exact `2^224`-Scaled Integer DP Definitions -/

/-- Terminal round `11` (`shapeL`, `L = 3`, `d = 8`) starting matrix. -/
def f5TermL (q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins 8 q) m v * f5LocalGHi true m v)

/-- Terminal round `5` (`shapeG`, `L = 4`, `d = 16`) starting matrix for Upper-6 DP. -/
def f5TermG (q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins 16 q) m v * f5LocalGHi false m v)

/-- Guarded firewall transition tensor `KG` (round `5`, `shapeG`, `L = 4`). -/
def f5KernelG (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Guardless Model E transition tensor `KGL` (`is0 = false`, rounds `1..4, 6..10`) or `K0` (`is0 = true`, round `0`). -/
def f5KernelGL (is0 : Bool) (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then
        read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Main 12-round DP snapshot after rounds `11, 10, 9, 8, 7, 6` (used for both main DP and Lower-6!). -/
def f5State5 (q : Nat) : Mat :=
  iterate q (bins 16 q) (f5KernelGL false q) 5 (f5TermL q)

/-- Main 12-round DP state after round `0` (before initial `uInit` averaging). -/
def f5State0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4
      (step q (bins 16 q) (f5KernelG q) (f5State5 q)))

/-- Main 12-round Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5Inside (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 4 q) (f5State0 q)

/-- Lower-6 bound extracted directly from the diagonal of `f5State5 q` (valid whenever `rowMaxOK` holds). -/
def f5InLower6 (q : Nat) : Nat :=
  round (sum (q + 1) fun z => read (bins 16 q) q z * read (f5State5 q) z z)

/-- Upper-6 DP state (`r = 5` guarded terminal → `4× KGL` → `1× K0`, 100% disjoint from `l_6..l_10`). -/
def f5UpState0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4 (f5TermG q))

/-- Upper-6 Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5InUpper6 (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 4 q) (f5UpState0 q)

/-! ### Exact Surjection & Firewall Bottom-Up Bound `pBUHi` -/

/-- Exact surjection count `surj(k, 16)` computed via `List.foldl` for fast kernel reduction. -/
def surj16Nat (k : Nat) : Nat :=
  ((List.range 17).foldl (fun (acc : Int) j =>
    let sg : Int := if j % 2 = 1 then -1 else 1
    acc + sg * (chooseFast 16 j : Int) * (((16 - j) ^ k : Nat) : Int)) 0).toNat

/-- Upper bound `min unit (64 * ceil(p_1x(q) * unit))` on `Pr[BU_Upper | q]` and `Pr[BU_Lower | q]`. -/
def pBUHi (q : Nat) : Nat :=
  if q < 16 then 0
  else
    let num := (List.range (q + 1 - 16)).foldl (fun acc d =>
      let k := 16 + d
      acc + chooseFast q k * 240 ^ (q - k) * surj16Nat k) 0
    min unit (64 * ceilDiv (num * unit) (256 ^ q))

theorem pBUHi_le_unit (q : Nat) : pBUHi q ≤ unit := by
  unfold pBUHi; split_ifs
  · exact Nat.zero_le _
  · exact min_le_left _ _

/-! ### Exact Predicted Values (`q = 0..67`) & Pure-Additive Pricing Certificate -/

def f5PredArr : Array Nat := #[
  0, 932690909512590108933626,
  3198283668212396910208406752, 42598155688019724106004896540,
  300904488959766866073823552636, 1523691453542638329295744255682,
  6224523429503242860131906406252, 21811825851913101299798062588789,
  68017885700327680709106699271356, 193364734611428910976324466922434,
  509651919802079240983615987476644, 1260858401701834768606840325262836,
  2955377163755483718250145283710158, 6611138652217316031561625465814880,
  14196410247142089256945337913625661, 29401493162770417513127255886707134,
  58957784234790159099173429103357620, 114844518400093634922610216723973749,
  217909519991332009798489306858912283, 403705919808941729630023819151013018,
  731750189105551155504210747203303930, 1299990533488887264754186786587289139,
  2267110410455844315920955620606707022, 3886476863867947570231217998671171706,
  6557208202854189401125425408576163511, 10900154858389287035526086617078198297,
  17869792693709731401001875539484812801, 28917425203493150721981113562884934286,
  46227080681487576093719791531701478442, 73053595340222339348657510796701929277,
  114203271951640925451166636279853247297, 176712071972851928138820641191146087291,
  270795663540188769597062497372169523910, 411171249453636746347724600103411261252,
  618884775096193782875428234251879563956, 923821197459484032604953565388197494094,
  1368132930718561481203910854592616244515, 2010896084250217002958769383095142531182,
  2934400336475051964187274843852434416932, 4252602072976176861976209169069417105173,
  6122429029926917371674465508008778959508, 8758827159992966444343849388474773340103,
  12454697974666636569143581514032131482212, 17607201048774615526072239973080852101398,
  24752308743992213556387923324629187810517, 34610019460260403755995071642096905784876,
  48143287519120871973528209744676414514704, 66634543487114991214036583693346516609684,
  91784696602989151243230895257832771141357, 125840777493808371725346875112518398139862,
  171759950995427351792357663992391633656677, 233419573968390431257027737456936961769028,
  315885374074299704262161323754817272968897, 425752782063978059050399649961236753068343,
  571580081937056284903657345774867075124316, 764436494074992020697091787121702096866608,
  1018593748312393329480406679149505342748336, 1352396342800568305486668042032036404931344,
  1789353766199025367146127942745374959262782, 2359507778012863163206423646585174267472199,
  3101139743006947063427839040133997268164958, 4062897413993789727905494276658525710880034,
  5306437942895552422187782601323735231855941, 6909704852582368147770611488634369846248555,
  8970981906462597328543484824393679135247747, 11613897076905971960919773349713875211876577,
  14993586088538132121715172983171213400200008, 19304268416716297760442838083320400333450128
]

def f5Lo6Arr : Array Nat := #[
  0, 7270961825188041736738420602901414834157675677,
  771751784184411221126009901684728069825495783482, 4155790075577086814902622650711674530688203113173,
  13943815182146692928155556389299258612682086597259, 36954522182922338780112747534261945759770600048655,
  84546283672669555180185369037981746456531609642261, 174602501163395517173840644168791504959238031199435,
  334095870562637983848238303729175661824281814391467, 602344185864854797954020877312977513041015614180786,
  1035085523298977318037666843686737809378740305210523, 1709517628416209129139948021316126228585032367946518,
  2730465274899538046969167226802616161736042604617155, 4237860488278941046864366335750185941285693859722370,
  6415744048368834477700126411560891082671140695303124, 9503022823317884451700542323732976802260309277642257,
  13806246470065613959090355729916011158778760779101244, 19714699085502500874706670731426336154067006693901922,
  27718136733200619196930212215003629556948699544614397, 38427540622865033307710244257460052773606871070683698,
  52599298300104834024493852836361561950007420342908424, 71163271723805717457616298144677668181320186958376373,
  95255261771980035712442997350198859509691197342462813, 126254433721941006686965567891735232280954649801335090,
  165826327786622886238113411212536858906235169885799195, 215972143037201784524060936667947967323237821521563864,
  279085052175692971511741928299385639457985024220091956, 358014378804150495318638286206620880585086576198280518,
  456138548225230734047968217361937312291735536083679218, 577447807549746961779211458285389087915301289032297730,
  726637801120191098767421227422445189202462834453220449, 909215183117559817116858727466629504286217945219918517,
  1131616550828190104857845747448815435637067005596271495, 1401342089527953544392342681488971380117060056049313808,
  1727105433408531858693517456683567333152206946305189934, 2119001366536233188761384803923575055438979193370273892,
  2588693113606798492200006986980409565244041174754923247, 3149621102347170859053699109686941437625144591224005750,
  3817235217924115518464398099409451501602985605640693810, 4609252714757545835946847973972212186434246071220753416,
  5545944102813147353792285903219373621206942665478299833, 6650449483877440190743822726552075218826378761119632361,
  7949127978616425048563784022927189374947824382638392483, 9471943057509943369802595722742925201825642474244173739,
  11252886768168516035066373332768851633319254010447999335, 13330446038216769034099780916074296599983368290401060856,
  15748114427016289690007138594176763891197606636428145678, 18554952901160380757317745108993477281961302518731307725,
  21806203418075171098224402342950501309003159601531980212, 25563959319390491152670725545821050553349492318311661439,
  29897896761198624718046487162325530418126837852299933113, 34886071642113564750380472737645458157218042633096380672,
  40615786732408078117626501750769016058578311482773066754, 47184533958688357684062769706248826633162832394791131168,
  54701017058832210624206831187794521642217934496633311743, 63286260091551736254026071078980067492728033167137334777,
  73074807564250634847136256434213176716069414179764324111, 84216022232156227357896837616214296262143809603347890515,
  96875486921365791908435915077086436789261558104237517088, 111236517038828179247426072701034632220502546009053630405,
  127501790753781757216392298857661989511254042825782298354, 145895104168211526280042449559492354143604985641846522354,
  166663259138922415131899250945535437839849556736380407579, 190078091771332575756278659594156778438838124866165205079,
  216438649975582060462706707447880283789261672830711996905, 246073528859575196490865524174404327283199994374097886786,
  279343373131713584094296580765769064186885455981087093345, 316643556098956729677448630226317843760142418135671222351
]

def f5Up6Arr : Array Nat := #[
  0, 216144866576380908960840567790104838186149539,
  12659509600004784069734372050525384606719657556, 68732135485811502244993105127290308936569201235,
  234972967241983150866097951780096928277759426747, 635741296938693495823875249576696095346298350913,
  1485217378244786803751847441136655814036039280839, 3131262990826846971992884339609358250483855318734,
  6114161323916004091913588696924606891116289937483, 11243796213785727360477855866912634256322613850651,
  19699441924648688187264323599495144614311062140494, 33157023213844296217659380714306173861764067058996,
  53949478802408437684900122244174077695595708241425, 85266727568992760057365782895682298619841692614297,
  131402704374056236439971751232438034057251312577126, 198058010598675787353231376502677121534189248965940,
  292707923100192027670414021384786325717743415911969, 425046834888709991952973476994402681349331116010827,
  607521672686465000682567346193361826553008096937232, 855968462685852322557602752026259105846495366323313,
  1190368009118442355374349393261542938796293267463128, 1635738624382176392744490957491600043965859285364711,
  2223186019034221630551450028575203503365256408093765, 2991132840465357940144040101124217295347179640223657,
  3986752957032259949182704768853004406220586270773224, 5267638437369016959590854732338483778869126192144319,
  6903730291138101562327467322671115067176192692186161, 8979547437350281608046566947288937058616546002524942,
  11596752070497959804162471136445673616745156813077323, 14877093625254356614385948907448128445530640398823438,
  18965777920825746185279788654701741478638436066959307, 24035312820982529308366799321598049759576355988126286,
  30289886901515094571070842441655354953546361659774761, 37970343201000383812693560815943691561328040377832373,
  47359816172484545745774739218997335887298868379925999, 58790106483729965228727146285613058828551010540149094,
  72648875364433813811002154372840417463308219109691035, 89387747804407178206646542826029517649438436939700622,
  109531422102998103032636833276251399923007162439448096, 133687892094789352298520981313378866256375158498332964,
  162559897869465615985753143685007138092125757099621272, 196957731006383576158932842084599741432913824099588156,
  237813531300519331303791694209539227710462797420377419, 286197223711984054035576772021173340800725352922530694,
  343334256874286231633044894572105318851266551844061073, 410625317997375488404494706813913888120265550429156872,
  489668213453010279239337687638066844585566037809086236, 582282119787397451799558135579814229978419859601533079,
  690534426427154694131994805572709153666909994970913760, 816770408989884017636137931504629887632127524655686039,
  963645990943179309813290215660622479130965217286836404, 1134163871441705355857148590834002696283160651294689044,
  1331713318579973243475848210116901329919138804267971732, 1560113950100500134729281955197107278259597993803292329,
  1823663847868191329935044142757531902425985648650680633, 2127192378240243743518783438180737159370402292336691303,
  2476118117908188655214347450074323062644062004829802228, 2876512313949850570494437143842512692873185423801598048,
  3335168337792538516638775225844308573936268764050878592, 3859677625646933435950900976096989939408999882790866192,
  4458512632819944169032892056032285322835182471697444608, 5141117366254306133958037750102987746553897712832829421,
  5918006098777065924486694045527643377833444759441399406, 6800870909976833154337684937205347340019825298474018929,
  7802698742483820613454764720751520033732438307871700329, 8937898708815028691293495659003789085981411419400352599,
  10222440432992274366041235802609318151515272789064194874, 11674004262971249835903755257029952052596081933802515342
]

def f5Predicted (q : Nat) : Nat := f5PredArr.getD q 0
def f5PredLo6 (q : Nat) : Nat := f5Lo6Arr.getD q 0
def f5PredUp6 (q : Nat) : Nat := f5Up6Arr.getD q 0

def pBUArr : Array Nat := #[
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  106091148639889314455118055563112640151552000, 1747188604163177147432725477555011292495872000,
  15233630882329233612762889406653562735296512000, 93468725126610044847177863836469378219507712000,
  452768580572363714055761294761589706533634048000, 1842361898534896896236515985124022822788661248000,
  6544932284675137164499945624580571815485636608000, 20835462676746481250826625916833998666159095808000,
  60562251161803152202720258237456967872114851840000, 162999595174989671081402772521590446819398123520000,
  410635318372015435654620775832920616823863377920000, 976637090719094166591906546008061722343946321920000,
  2208133071322073953368909872912123147531704074240000, 4773144016500205900800325826919844445674864803840000,
  9911327212057904966193494117256914812888245668640000, 19849323579634350845980407180832115705766263474265024,
  38470565900350616964813230438355550362151547105012928, 72369548805048321403415727553812024515528966353662976,
  132475007222844897160967677705211736667253072357172480, 236499089245658343065978695234426458760537662751347968,
  412565071091634931876236597677212889658934417786878592, 704489890781917647680575057975655704666052715207681728,
  1179356107873950397488286700503371306617232933731947776, 1938208124730228011902832090265072084968725602265733888,
  3130957953660218453386326054680218459071110914564150144, 4976895895775420741864950864169034910193393227672753408,
  7792581765919021109514189443018778851233046896381473344, 12029354496019531017191762050540152259632685435017962752,
  18323255043467187060771798307475561375766590300860733632, 27560823738700965923145709988411844764474527720896342528,
  40965024009191369958264729183211051832804781604908971328, 60206476565187763196438165517907353980263442077528777280,
  87546279633563624089707283888838562159956870879826388736, 126017960922262936098548480357514178615780040111342389888,
  179657576130064367800679126055107075921906966840380339904, 253792658573858856207646499622277606203937519367178961472,
  355402657562304412289927170217948753893119007433077400384, 493565703181981803285644260129748607078427457780453564096,
  680009026778396922201615601363111109216501842688632362304, 929783175021293644602327889455087221301336933820633841792,
  1262083307151474308823678493598732115943669633818440994944, 1701244386494678353336667763219034439864168592435538252352,
  2277940995708870191749217023795589575174154873905742782400, 3030626847899626250231004074062970231889137938886936870592,
  4007253860214850143471753091674887220233920217957693558208, 5267315930295231811326394480625877543295674507373616693376,
  6884268336278171770583262531278569154965218718047164829760, 8948379994806242699858800959691824564431216157289422758656,
  11570082684977891421259983023639703356126652459370337089664, 14883888804938058998713359979486191706982600737353661970176,
  19052957296430084927832740400669500330810442591336325044416, 24274396074569058950032566412147043697387485137664406179840
]

theorem pBUArr_eq : (List.range (Q_CUT + 1)).all (fun q => decide (pBUArr.getD q 0 = pBUHi q)) = true := by
  decide +kernel

theorem pBUArr_spec {q : Nat} (hq : q ≤ Q_CUT) : pBUArr.getD q 0 = pBUHi q :=
  of_decide_eq_true (List.all_eq_true.mp pBUArr_eq q (List.mem_range.mpr (by omega)))

def f5Upper : Nat :=
  sum (Q_CUT + 1) (fun q => round (massT37 q * f5Predicted q)) + tail68

def buUpperTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * f5PredLo6 q))

def buLowerTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * f5PredUp6 q))

def buBothTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * pBUArr.getD q 0))

def grandUpper : Nat := f5Upper + buUpperTerm + buLowerTerm + buBothTerm

theorem f5_checked_f5Upper : f5Upper = 2207770225289805166660594123345595 := by decide +kernel
theorem f5_checked_buUpper : buUpperTerm = 8248085458104542004716077925676 := by decide +kernel
theorem f5_checked_buLower : buLowerTerm = 203866124916917219967051144291 := by decide +kernel
theorem f5_checked_buBoth  : buBothTerm  = 47188816223733361586061251369 := by decide +kernel

theorem f5_checked_grand_upper : grandUpper = 2216269365689050359246863313666931 := by
  unfold grandUpper
  rw [f5_checked_f5Upper, f5_checked_buUpper, f5_checked_buLower, f5_checked_buBoth]

/-- Exact Radix-19 pure-additive coverage numerator (`2 * 2^128 - (32 * (Q64_19 + 1) * 2^64 + 3)`).
    Radix-19 node form adapted from dadon's promoted submission b2fc7259. -/
abbrev rLoWeight19 : Nat := 2 * 2 ^ 128 - (32 * (970881267037344821 + 1) * 2 ^ 64 + 3)

/-- Exact Pure-Additive Radix-19 pricing certificate (`coverageRisk = rLoWeight19 / 2^256`). -/
theorem f5_priced : HMSG_ACCEPT_COUNT * grandUpper ≤ rLoWeight19 * unit := by
  rw [f5_checked_grand_upper]
  decide +kernel

/-! ### Exact Rational DP Operators & Soundness Lemmas -/

def scoreTerm (d : Nat) (loc : Nat → Nat → ℚ) (m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1), binomPmf (1 / (d : ℚ)) m v * loc m v

def scoreStepG (loc : Nat → Nat → ℚ) (old : Nat → Nat → ℚ) (q z m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1),
    binomPmf (1 / 16) m v * loc m v *
      ∑ a ∈ Finset.range (z - m + 1),
        binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1),
            binomPmf (1 / 16) (q - z) b * old (v + a + b) (v + a)

def scoreStepGL (loc : Nat → Nat → Nat → ℚ) (old : Nat → Nat → ℚ) (q z m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1),
    binomPmf (1 / 16) m v *
      ∑ a ∈ Finset.range (z - m + 1),
        binomPmf (1 / 16) (z - m) a * loc v (m - v) (z - m - a) *
          ∑ b ∈ Finset.range (q - z + 1),
            binomPmf (1 / 16) (q - z) b * old (v + a + b) (v + a)

def scoreInitial (old : Nat → Nat → ℚ) (q : Nat) : ℚ :=
  ∑ z ∈ Finset.range (q + 1),
    binomPmf (1 / 16) q z *
      ∑ m ∈ Finset.range (z + 1),
        binomPmf (1 / 4) z m * old z m

theorem scoreTerm_le (isL : Bool) (d q z m : Nat) (hd : d = if isL then 8 else 16)
    (hz : z ≤ q) (hm : m ≤ z) {loc : Nat → Nat → ℚ}
    (h0 : ∀ v ≤ m, 0 ≤ loc m v) (hloc : ∀ v ≤ m, loc m v ≤ interp (f5LocalGHi isL m v)) :
    scoreTerm d loc m ≤ interp (read (if isL then f5TermL q else f5TermG q) z m) := by
  have hd1 : 1 ≤ d := by subst hd; cases isL <;> decide
  have hm' : m ≤ q := le_trans hm hz
  have hread : read (if isL then f5TermL q else f5TermG q) z m =
      round (sum (m + 1) fun v => bin d m v * f5LocalGHi isL m v) := by
    cases isL
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, f5TermG]
      change ((tab (q + 1) _).getD z #[]).getD m 0 = _
      rw [tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
      congr 1; apply list_sum_congr; intro v hv
      have hv' := List.mem_range.mp hv; rw [read_bins _ _ _ _ hm' (by omega)]
    · simp only [hd, ↓reduceIte, f5TermL]
      change ((tab (q + 1) _).getD z #[]).getD m 0 = _
      rw [tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
      congr 1; apply list_sum_congr; intro v hv
      have hv' := List.mem_range.mp hv; rw [read_bins _ _ _ _ hm' (by omega)]
  rw [hread]
  unfold scoreTerm
  exact sum_mul_round
    (fun v _ => binomPmf_inv_nonneg d m v hd1)
    (fun v hv => h0 v (by omega))
    (fun v hv => bin_spec d m v hd1 (by omega))
    (fun v hv => hloc v (by omega))

private theorem reindex_va_sum (z m : Nat) (hm : m ≤ z) (F : Nat → Nat → ℚ) (G : Nat → ℚ) :
    (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1), F v a * G (v + a)) =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1), if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j := by
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v hv
  have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hsplit : (∑ j ∈ Finset.range (z + 1),
      (if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j) =
      ∑ j ∈ (Finset.range (z + 1)).filter (fun j => v ≤ j ∧ j - v ≤ z - m), F v (j - v) * G j := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hsplit]
  refine (Finset.sum_bij (fun a _ => v + a) ?_ ?_ ?_ ?_)
  · intro a ha; have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro a₁ _ a₂ _ h; omega
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact ⟨j - v, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _; rw [Nat.add_sub_cancel_left]

theorem scoreStepG_le (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, 0 ≤ loc m v)
    (hloc : ∀ v ≤ m, loc m v ≤ interp (f5LocalGHi false m v))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepG loc old q z m ≤ interp (read (step q (bins 16 q) (f5KernelG q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepG loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepG
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (f5KernelG q) oldMat) z m =
      round (sum (z + 1) fun j => read ((f5KernelG q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hloc0 v (by have := Finset.mem_range.mp hv; omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((f5KernelG q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0) := by
    simp only [f5KernelG, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGHi false m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv') (hloc0 v hv') (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGHi false m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0 : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem scoreStepGL_le (is0 : Bool) (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, ∀ u ≤ z - m, 0 ≤ loc v (m - v) u)
    (hloc : ∀ v ≤ m, ∀ u ≤ z - m, loc v (m - v) u ≤ interp (f5LocalGLHi is0 v (m - v) u))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepGL loc old q z m ≤ interp (read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepGL loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc v (m - v) (z - m - a) * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepGL
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m =
      round (sum (z + 1) fun j => read ((f5KernelGL is0 q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs with hcond
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide))
          (hloc0 v (by have := Finset.mem_range.mp hv; omega) _ (by omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((f5KernelGL is0 q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0) := by
    simp only [f5KernelGL, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGLHi is0 v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv' _ (by omega))
            (hloc0 v hv' _ (by omega)) (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGLHi is0 v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0 : Nat) : ℚ) / ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem scoreInitial_le (q : Nat) {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hold0 : ∀ z ≤ q, ∀ m ≤ z, 0 ≤ old z m)
    (hold : ∀ z ≤ q, ∀ m ≤ z, old z m ≤ interp (read oldMat z m)) :
    scoreInitial old q ≤ interp (initial q (bins 16 q) (bins 4 q) oldMat) := by
  have hsum_le :
      scoreInitial old q ≤
        ∑ z ∈ Finset.range (q + 1),
          ∑ m ∈ Finset.range (z + 1),
            interp (read (bins 16 q) q z) * interp (read (bins 4 q) z m) * interp (read oldMat z m) := by
    unfold scoreInitial
    apply Finset.sum_le_sum; intro z hz
    have hz' : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have hm' : m ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, read_bins 16 q q z le_rfl hz', read_bins 4 q z m hz' hm']
    exact mul_le_mul
      (mul_le_mul (bin_spec 16 q z (by decide) hz') (bin_spec 4 z m (by decide) hm')
        (binomPmf_inv_nonneg 4 z m (by decide)) (interp_nonneg _))
      (hold z hz' m hm')
      (hold0 z hz' m hm')
      (mul_nonneg (interp_nonneg _) (interp_nonneg _))
  refine hsum_le.trans ?_
  have hcast :
      (∑ z ∈ Finset.range (q + 1),
        ∑ m ∈ Finset.range (z + 1),
          interp (read (bins 16 q) q z) * interp (read (bins 4 q) z m) * interp (read oldMat z m)) =
      ((sum (q + 1) fun z => sum (z + 1) fun m =>
        read (bins 16 q) q z * read (bins 4 q) z m * read oldMat z m : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    simp only [interp, Nat.cast_mul]; ring
  rw [hcast]
  exact interp_round2 _

end ShrincsGolfCandidate.F5_2871.OccDP
