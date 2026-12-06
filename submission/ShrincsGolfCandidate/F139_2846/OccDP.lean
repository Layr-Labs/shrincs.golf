import ShrincsGolfCandidate.F139_2846.OccNumeric
import ShrincsGolfCandidate.F139_2846.OccLocalTables
import ShrincsGolfCandidate.F139_2846.BgsCode

/-!
# F139_2846 12-Round Model E & Firewall Occupancy DP, Soundness, and Pricing Certificate

Defines the exact `2^224`-scaled integer DP (`f5Inside`, `f5InLower6`, `f5InUpper6`, `pBUHi`),
rational DP soundness lemmas (`scoreTerm_le`, `scoreStepG_le`, `scoreStepGL_le`, `scoreInitial_le`),
and the radix-139 pricing theorem
`139 * HMSG_ACCEPT_COUNT * grandUpper ≤ (22 * 2^128 - 30000) * unit`.
-/

namespace ShrincsGolfCandidate.F139_2846.OccDP

open scoped BigOperators
open ShrincsGolfCandidate.F139_2846.OccNumeric
open ShrincsGolfCandidate.F139_2846.OccLocalTables
open ShrincsGolfCandidate.F139_2846.BgsCode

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
  initial q (bins 16 q) (bins 2 q) (f5State0 q)

/-- Lower-6 bound extracted directly from the diagonal of `f5State5 q` (valid whenever `rowMaxOK` holds). -/
def f5InLower6 (q : Nat) : Nat :=
  round (sum (q + 1) fun z => read (bins 16 q) q z * read (f5State5 q) z z)

/-- Upper-6 DP state (`r = 5` guarded terminal → `4× KGL` → `1× K0`, 100% disjoint from `l_6..l_10`). -/
def f5UpState0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4 (f5TermG q))

/-- Upper-6 Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5InUpper6 (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 2 q) (f5UpState0 q)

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
  0, 2973850087039652545108,
  1277744494737821426176007877, 17618086624343733684547451658,
  130086095165469059616413664461, 688906138330301341483237962870,
  2936905618601848160994437516720, 10708627764931268087694311594114,
  34643797369148186165140837395279, 101885239836135349847146421288941,
  277084489725974089494708904184767, 705651175584700180172661681420959,
  1699046479963533181066220111452763, 3896856386128495905256339109662266,
  8564925067760983845550107413786406, 18128285908034518352578358543386136,
  37099824285249237539887438981991617, 73661934295021975227346681425670382,
  142305262955412754798053050374797121, 268149229643314242666119233735703337,
  493896062786730773988259036605250841, 890849129800673901465402159023056218,
  1576120153052479392850062429411097090, 2739144433615415680280095869097229422,
  4682035107505650144154275088444454638, 7880293976959545605745766047583278140,
  13073168092187829659253599415249814974, 21396778013378188906406074612110982081,
  34578415791482862193611762902333614929, 55217604935915397621682769592610785879,
  87189267546069602035119079927096359967, 136217483599899745765247035283692704244,
  210685926543754478695020433568090693930, 322774500085977534494551184013067574999,
  490042757334121240670010282217857087289, 737621622071640332264514728772254958758,
  1101228638585911893270639323088932460165, 1631292110001971334114993129499516565272,
  2398560668315925002937486285191536966607, 3501692872258337817803139446399350107594,
  5077473654392089787019067394543644062990, 7314499969785613152472631090503791982927,
  10471428222524308279678916700181993025547, 14901195118130522130859457449757901064137,
  21083029053705751055644277591120797962454, 29664582696990513937587299391825561856046,
  41517165748016024722733660345846812984415, 57807872880527428687255686496339813771878,
  80093425816681268699645420208209335396761, 110441829683280984929435896576952611578298,
  151589542373698234800842545546644657291996, 207143844817384484710861129828931662766085,
  281842568779626203094357237292410957234465, 381886394876968920312494209278216223647820,
  515362707274147151541113681538729016823463, 692784640378051650985490909506617126089069,
  927774666286503322323456228478330207995253, 1237929077604429030379417484264236317778791,
  1645908291833068776999041729343399525612778, 2180808368170303511745421625712859959604492,
  2879881876444611448925773492085068807128563, 3790691757801867221969687137485443727982179,
  4973800623588428852555575258188274603609245, 6506120713583019023149837155547132436457726,
  8485077261844701019631821585477110309047863, 11033771227610364092924633377107756066916907,
  14307367339726357530183849100414233607802786, 18500981475151271848126366585317288315646183
]

def f5Lo6Arr : Array Nat := #[
  0, 366128650902396592749878341522050609189375459,
  263188926544418720421427312199568277635401659295, 1499895579317910168858309760606088875215282112908,
  5242523010511940534911213277605251234215798257874, 14374216735392159203225114055479399180814746476581,
  33868105892659410969287722915193730442271374603301, 71785289245583362831670453218334642051471516201951,
  140590571781631986681676411960038478584298773385326, 258853462154730197676748964193671646382988442375872,
  453411904310511525230327756963015480207670647657769, 762087408727783553613641410986217485409636070164064,
  1237052814993867787281275102087721165733219535206985, 1948968010693806973456208052865103196348919096877419,
  2992014711158344995897459905421734302671270333342488, 4489979035325214403670947794695824540699465149990497,
  6603550264194468573929626254950658659742018090350529, 9539026013052478844176037442428386894629209921328203,
  13558638262423891565308054312935144618877537449798454, 18992741453024274988114491487802826742443121273048865,
  26254133335281383618492472508014526405381635988152228, 35854811653002433154994591061351999116324055777914600,
  48425505211835666912706140683494401801555058898879628, 64738356613679963524391678562170719980025487190428588,
  85733176104027530215526884813595846019219773604759707, 112547731754367413654125063455976860236262886136797816,
  146552590757974245818500896714471160468590115943304358, 189391080123907398409125567698352853240510536648489951,
  243024992677446459011915444608123015200654637798408189, 309786726179357019274173981877668735172058116296332584,
  392438609722466256522363954463003284087074927455897503, 494240242510558178312093977544236043249100091559972669,
  619024745827653748146914559563215813319925120594788351, 771284909619206294769327155179188125493624664067491104,
  956270300782632726850814448974420094115545282275088715, 1180096491153455834321670709173790679118099677763942066,
  1449867659424675522559222383327647804503773871269735836, 1773813922999842462284969751304756235584121831911655513,
  2161444863203777300831220535715378484564194167888804040, 2623720820508762522941053139183053215802748345412365321,
  3173243655629500489486821453866822101966864373308110378, 3824468797650425059034418724087196056964363222905648964,
  4593940531930141100061844677375610996299502657591347808, 5500552618539506659171346677742300860893672022842777912,
  6565836476596222005440133577853501276190893791113823417, 7814279321229019795030195125849701353623702519907876738,
  9273674798213987193555595012719119446613557622566637391, 10975508826756426005604785385646816274374835422432259935,
  12955383533633970479950745820181987800299619048771614297, 15253482342169071180478184823888908009174601217036066994,
  17915079467469565621674763890136797067503317486988962426, 20991097265283432426699596464705241891079482425720012266,
  24538715085887782898905006445263418796350607971330617566, 28622033496914669851982962069582890025302778236054042954,
  33312797960162451669399580774216231530849879124799456229, 38691186277520302375308044426686115060757220935992067860,
  44846664360429018885842155078154572066418596753413826133, 51878915126113499242718082468647554158896564253523635549,
  59898845582468094968995157867364016356552288002078697052, 69029677432290536432289371969171309083663537859980892035,
  79408126806897696069180548054240508532186668658233982891, 91185679029392202489557339296046583008324430953939745479,
  104529964609380206489680802354764383551422238637340338512, 119626242984188787746840023976968106908040033433038611949,
  136679000847043969809762501814791032870286622032398275177, 155913672240722868092070944583528804467478818502403081312,
  177578487946393085212185682505623767231662430361863829281, 201946462062240472162363587452491962358384242222468831570
]

def f5Up6Arr : Array Nat := #[
  0, 13686247911950407487300024991655353676057529,
  12903117729989455989515584341854803452816431674, 75912810140138037740685226845947079580928492095,
  272409462208869377763432074083931047868014870279, 764388090005623270386593254138210498544458507829,
  1839300888571613704531693687639884716464581288760, 3975304342444158714872868346014412637776747694145,
  7929801603955290310380764295248913041109267319321, 14857042917215866802259361601522226107944270335560,
  26461547123934478444839446470006477999806899998492, 45195233104501016898150521422646644193552101792444,
  74507413326079563241541403283567069288828822439372, 119158215376006062114343645153544320870897605542405,
  185607575352260825884169657017031382341272808484289, 282493704242850520245322030803263384817494412602542,
  421216881085925397903932275432687828946214294917343, 616646592125244234119409281170986217193143173072924,
  887972432032577025167439889459324806832235166845217, 1259721831621799752772951095475293567683900205738137,
  1762970597866473915530853660534240365737570285136646, 2436775469555028528527722982624228202548966956703656,
  3329861430331297166876281438742879438726410412572791, 4502600406677377509344018668065360014958160581369446,
  6029322239949361969782790292641638778841069532825166, 8001003489166508584509807370015030629218308870877731,
  10528384727217367176683179809591678190523366451992803, 13745572571966463710963279842314430239141106706285042,
  17814188782159656499987821298525073926037156818881874, 22928135385132710635110525705587971643709999611648809,
  29319052030692474984455063777261615114885617737436940, 37262549627308909184935476375951335941352165456475160,
  47085312859765150809349721842490058489832878681839559, 59173173461300512708696984884808758150670843088857626,
  73980266170601865375912102569525520503773359906484922, 92039390200334970663336219845340420245741092057708474,
  113973710837983427802621240295637893243851867335343048, 140509948553558072164217375642571804718847797957729821,
  172493216767600018735822119927494551911000277036035537, 210903684305650540656840431608192634871919631641612189,
  256875254604413630617234563463994212338829206051822195, 311716471016302519519198289108097473868150138879400140,
  376933876162853463030534926995820637569295685910368989, 454258073297430695827475942733477237974693931817861513,
  545672759141567429836330939229896058394824686838747094, 653447020749129759720956458239115925478132886010743520,
  780171213724398472882741853298090186489161668787976063, 928796765674579998085950521092143803282080677205519970,
  1102680277219009528646005393718967781721642770586803883, 1305632323315694625142263236494390011037712551279538599,
  1541971390214715807792961404710102075735849035104708020, 1816583418125830196737318676396348772034081957365574469,
  2134987456817596292934901923032697022936142743975884893, 2503407980975406967244867192907467631898326282814079210,
  2928854454368779303776642976909730004345510973795186874, 3419208776851807018050169572611271985268812943849884428,
  3983321296087509097788005319457022860884704413719500567, 4631116116794620821254078931883193388096123592761997644,
  5373706494416990947954534228373885634416897710422497643, 6223521157569172421404730572188897744922899387029063609,
  7194442464580285675817107182935844804867014296012802961, 8301957364110410332835863767635663314411230622277990986,
  9563322198323702849824533947578901646189867414732703540, 10997742459649818524630865525966548075688212622355656969,
  12626568688935462386978524434312976052365104704118414580, 14473509783972377336386488118332286002690695375922854109,
  16564865073184356668515923718954399828571564056124883598, 18929776599867977750536133710932156020750487263181176442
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

theorem f5_checked_f5Upper : f5Upper = 1381268879638026110514595728374409 := by decide +kernel
theorem f5_checked_buUpper : buUpperTerm = 4326031119858640262069275168648 := by decide +kernel
theorem f5_checked_buLower : buLowerTerm = 310649529982869299169566752003 := by decide +kernel
theorem f5_checked_buBoth  : buBothTerm  = 47188816223733361586061251369 := by decide +kernel

theorem f5_checked_grand_upper : grandUpper = 1385952749104091353437420631546429 := by
  unfold grandUpper
  rw [f5_checked_f5Upper, f5_checked_buUpper, f5_checked_buLower, f5_checked_buBoth]

/-- Exact Pure-Additive Fermat-5 pricing certificate (`coverageRisk = (2 * 2^128 - 45) * baseUnit`). -/
theorem f5_priced : 139 * HMSG_ACCEPT_COUNT * grandUpper ≤ (22 * 2 ^ 128 - 30000) * unit := by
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
        binomPmf (1 / 2) z m * old z m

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
    scoreInitial old q ≤ interp (initial q (bins 16 q) (bins 2 q) oldMat) := by
  have hsum_le :
      scoreInitial old q ≤
        ∑ z ∈ Finset.range (q + 1),
          ∑ m ∈ Finset.range (z + 1),
            interp (read (bins 16 q) q z) * interp (read (bins 2 q) z m) * interp (read oldMat z m) := by
    unfold scoreInitial
    apply Finset.sum_le_sum; intro z hz
    have hz' : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have hm' : m ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, read_bins 16 q q z le_rfl hz', read_bins 2 q z m hz' hm']
    exact mul_le_mul
      (mul_le_mul (bin_spec 16 q z (by decide) hz') (bin_spec 2 z m (by decide) hm')
        (binomPmf_inv_nonneg 2 z m (by decide)) (interp_nonneg _))
      (hold z hz' m hm')
      (hold0 z hz' m hm')
      (mul_nonneg (interp_nonneg _) (interp_nonneg _))
  refine hsum_le.trans ?_
  have hcast :
      (∑ z ∈ Finset.range (q + 1),
        ∑ m ∈ Finset.range (z + 1),
          interp (read (bins 16 q) q z) * interp (read (bins 2 q) z m) * interp (read oldMat z m)) =
      ((sum (q + 1) fun z => sum (z + 1) fun m =>
        read (bins 16 q) q z * read (bins 2 q) z m * read oldMat z m : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    simp only [interp, Nat.cast_mul]; ring
  rw [hcast]
  exact interp_round2 _

end ShrincsGolfCandidate.F139_2846.OccDP
