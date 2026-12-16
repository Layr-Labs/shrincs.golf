-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J9Bill

/-! Stride coverage inputs at the exact tape lengths. The price checks
use the original cross bound throughout. Window M needs the sharper
load-28 gap for the first moment only. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000
namespace ShrincsGolfCandidate.J9.Stride91
open Bgs4.Ext2899.R97 S2795.Cost
open S2769 S2769.Red
open S2795.Security (ofQ)
open scoped ENNReal

namespace Price
open Match2769 (Y Z Zm sh acc gB xB)
open S2795.Sheet (s3 slot expsum)

structure Input where
  w : Window
  expData : List (ℕ × ℕ)
  fireNum : ℕ
  crossNum : ℕ

namespace Input
variable (d : Input)
def len := S2795.LIFETIME + d.w.cap
def low (k y : ℕ) := (d.expData.getD (3*k+y) (0,0)).1
def high (k y : ℕ) := (d.expData.getD (3*k+y) (0,0)).2
def endpoint (y k j : ℕ) : ℚ := (((d.len*slot k)^j * d.high k y : ℕ) : ℚ) /
  ((Nat.factorial j * Y y^j * 2^160 : ℕ) : ℚ)
def weight (k j : ℕ) : ℚ := 501/500 * max (d.endpoint 0 k j) (d.endpoint 2 k j)
def tail (y : ℕ) : ℚ := (d.len*36 : ℕ)^129 / ((Nat.factorial 129 * Y y^129 : ℕ) : ℚ)
def gap (k q : ℕ) : ℚ :=
  if d.w.cap = rowM.cap ∧ q = 28 then gB k q * (3/5) else gB k q
def fireK (k : ℕ) : ℚ :=
  (List.range 128).foldl (fun s i => s + d.weight k (i+1) * d.gap k (i+1)) 0
def crossK (k : ℕ) : ℚ :=
  (List.range 128).foldl (fun s i => s + d.weight k (i+1) * xB k (i+1)) 0
def fire : ℚ := d.fireNum / 10^6 / 2^127
def cross : ℚ := d.crossNum / 2^176

open Match2769.LoadSum

def gapUnits (k q : ℕ) :=
  gapNum k q * (if d.w.cap = rowM.cap ∧ q = 28 then 3 else 5)

theorem gap_units (k q : ℕ) : d.gap k q = (d.gapUnits k q : ℚ) / ((5 * 2^300 : ℕ) : ℚ) := by
  rw [gap, gapUnits, gap_eq]
  split_ifs <;> push_cast <;> ring

theorem fire_le (k b : ℕ)
    (test : total (d.len * slot k) (d.high k 0) (d.high k 2) (d.gapUnits k) * 2^220 ≤
      b * (500 * 2^288 * (5 * 2^300))) :
    d.fireK k ≤ (b : ℚ) / 2^220 :=
  bound (a := d.len * slot k) (e := d.high k 0) (f := d.high k 2) (d := 5 * 2^300)
    (cost := d.gapUnits k) (charge := d.gap k) (d.gap_units k) test (by decide)

theorem cross_le (k b : ℕ)
    (test : total (d.len * slot k) (d.high k 0) (d.high k 2) (Match2769.LoadSum.crossNum k) * 2^220 ≤
      b * (500 * 2^288 * 2^345)) :
    d.crossK k ≤ (b : ℚ) / 2^220 :=
  bound (a := d.len * slot k) (e := d.high k 0) (f := d.high k 2) (d := 2^345)
    (cost := Match2769.LoadSum.crossNum k) (charge := xB k) (cross_eq k) test (by decide)

structure Checked : Prop where
  exp_ok : ∀ k < 3, ∀ y < 3, d.low k y * Y y ≤ (d.len-128)*slot k*2^80 ∧
    2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ d.high k y * expsum (d.low k y)
  strong : ∀ k < 3, d.len*slot k/Z = d.len*slot k/Zm ∧
    (∀ y < 2, (d.len-128)*slot k ≤ ((d.len-128)*slot k/Z + 1) * Y y) ∧
    ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧ (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9
  weak : ∀ k < 3, ∀ y < 3, (d.len-128)*slot k ≤ ((d.len-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((d.len-128)*slot k/Z + 1 : ℕ) : ℚ) - ((d.len-128)*slot k : ℕ)/(Z : ℚ)) ≤
      1/501 ∨ (d.len-128)*slot k ≤ ((d.len-128)*slot k/Z + 1) * Y y
  fire_ok : acc * ((s3 fun k => sh 2 k * d.fireK k) + d.tail 2) ≤ d.fire
  cross_ok : (s3 fun k => sh 2 k * (slot k/Y 2 * d.crossK k)) ≤ d.cross

theorem assemble {a b c u v z : ℕ}
    (fa : d.fireK 0 ≤ a / 2^220) (fb : d.fireK 1 ≤ b / 2^220) (fc : d.fireK 2 ≤ c / 2^220)
    (xa : d.crossK 0 ≤ u / 2^220) (xb : d.crossK 1 ≤ v / 2^220) (xc : d.crossK 2 ≤ z / 2^220)
    (fire : acc * ((sh 2 0 * (a / 2^220) + sh 2 1 * (b / 2^220) + sh 2 2 * (c / 2^220)) +
      d.tail 2) ≤ d.fire)
    (cross : sh 2 0 * (slot 0/Y 2 * (u / 2^220)) + sh 2 1 * (slot 1/Y 2 * (v / 2^220)) +
      sh 2 2 * (slot 2/Y 2 * (z / 2^220)) ≤ d.cross) :
    acc * ((s3 fun k => sh 2 k * d.fireK k) + d.tail 2) ≤ d.fire ∧
    (s3 fun k => sh 2 k * (slot k/Y 2 * d.crossK k)) ≤ d.cross := by
  have pos (i) : 0 ≤ sh 2 i := by unfold Match2769.sh; positivity
  have f (i : ℕ) {b : ℚ} (h : d.fireK i ≤ b) := mul_le_mul_of_nonneg_left h (pos i)
  have x (i : ℕ) {b : ℚ} (h : d.crossK i ≤ b) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (slot i : ℚ)/Y 2)) (pos i)
  have t := add_le_add (add_le_add (f 0 fa) (f 1 fb)) (f 2 fc)
  exact ⟨(mul_le_mul_of_nonneg_left (add_le_add t (le_refl (d.tail 2)))
    (by decide +kernel : 0 ≤ acc)).trans fire,
    (add_le_add (add_le_add (x 0 xa) (x 1 xb)) (x 2 xc)).trans cross⟩
end Input

def inputG : Input := ⟨rowG, [
  (11756315672309464306078967, 87389801189214968458242166901164207019108921),
  (11756541521507088877777726, 87373476719452341134125193618920498276473440),
  (11922790782506999340390372, 76147602963996724674668149674743825408716802),
  (14107578806771357167294761, 12496633709705720290993402163721584328608283),
  (14107849825808506653333272, 12493832507202734370889788007806924384767170),
  (14307348939008399208468447, 10593211002459310247493928613817724327415878),
  (16929094568125628600753713, 1211132859364440311082781413522167723118460),
  (16929419790970207983999926, 1210807086607708953863338562323730343275686),
  (17168818726810079050162136, 993283648775159838156762621653457964764146)], 98, 24⟩

theorem checkedG : inputG.Checked := by
  have h := inputG.assemble (a := 8711423163684446597845055439) (b := 47230568634975399764682281632) (c := 3542979692597570148925534108833) (u := 692680531734403429476010) (v := 5813932951530698901178676) (z := 1936257650343121566090331061)
    (inputG.fire_le 0 _ (by decide +kernel)) (inputG.fire_le 1 _ (by decide +kernel)) (inputG.fire_le 2 _ (by decide +kernel))
    (inputG.cross_le 0 _ (by decide +kernel)) (inputG.cross_le 1 _ (by decide +kernel)) (inputG.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputH : Input := ⟨rowH, [
  (11762852750541814797114979, 86918529750974205917902360580486235614995912),
  (11763078725322480411414658, 86902284287614988943937225592402841760575190),
  (11929420428925628098706409, 75731158898566896792880952721952883889390053),
  (14115423300650177756537975, 12415807902665869532129856641607290430365616),
  (14115694470386976493697589, 12413023270442467666318261513262310199744446),
  (14315304514710753718447691, 10523729150472709299654482477919014559918827),
  (16938507960780213307845570, 1201738902270808921258608422729428032953722),
  (16938833364464371792437107, 1201415476601889601930777414219543515595754),
  (17178365417652904462137230, 985470738373991572425046054493554059332218)], 98, 24⟩

theorem checkedH : inputH.Checked := by
  have h := inputH.assemble (a := 8796420866853654742324405799) (b := 47712089361095837624697054524) (c := 3585259535815495074098642917646) (u := 700156887361599833694769) (v := 5885829529468614825525662) (z := 1988907834285834103394918803)
    (inputH.fire_le 0 _ (by decide +kernel)) (inputH.fire_le 1 _ (by decide +kernel)) (inputH.fire_le 2 _ (by decide +kernel))
    (inputH.cross_le 0 _ (by decide +kernel)) (inputH.cross_le 1 _ (by decide +kernel)) (inputH.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputI : Input := ⟨rowI, [
  (11778303720822318860733230, 85814715165669021102528244080892340121331823),
  (11778529992429757219170651, 85798654944119747763866562991062838018731784),
  (11945090192410721271294579, 74755886735312421163473712720547745511484973),
  (14133964464986782632879877, 12226840789953412904769598043592301092844116),
  (14134235990915708663004782, 12224094937850258387531225558767301326878182),
  (14334108230892865525553495, 10361308759710323567590536999797299405082518),
  (16960757357984139159455852, 1179824056973567077085058958086529340577780),
  (16961083189098850395605738, 1179506112248637218271666719486257974574931),
  (17200929877071438630664194, 967247637054873256321007240556854776666006)], 98, 26⟩

theorem checkedI : inputI.Checked := by
  have h := inputI.assemble (a := 9000489156003620265491158236) (b := 48869241532146160947072277101) (c := 3687889928250874930004323654794) (u := 718135709507161306994453) (v := 6059453210108851788911466) (z := 2119840814481313093599595178)
    (inputI.fire_le 0 _ (by decide +kernel)) (inputI.fire_le 1 _ (by decide +kernel)) (inputI.fire_le 2 _ (by decide +kernel))
    (inputI.cross_le 0 _ (by decide +kernel)) (inputI.cross_le 1 _ (by decide +kernel)) (inputI.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputJ : Input := ⟨rowJ, [
  (11813345631855015064447752, 83362995160085543104616839497233285458286111),
  (11813572576648484707069390, 83347347366180855885407738463735997123417398),
  (11980628313834776789284895, 72590315414149873465688826911456515601466314),
  (14176014758226018077337302, 11808863724359814776281326916572810372549876),
  (14176287091978181648483269, 11806203850681560110346091151483316594167820),
  (14376753976601732147141875, 10002177536625754199135302618289676163833016),
  (17011217709871221692804762, 1131592008524021934749286852590900219344325),
  (17011544510373817978179922, 1131286154473889093387901211513090165894102),
  (17252104771922078576570250, 927157699996553748912258449715145369942805)], 98, 30⟩

theorem checkedJ : inputJ.Checked := by
  have h := inputJ.assemble (a := 9480237134979438843744382080) (b := 51595599097176192042120873258) (c := 3935590469962768119467457205206) (u := 760559967861480920790370) (v := 6473220087810422473563959) (z := 2453941502541411875303687058)
    (inputJ.fire_le 0 _ (by decide +kernel)) (inputJ.fire_le 1 _ (by decide +kernel)) (inputJ.fire_le 2 _ (by decide +kernel))
    (inputJ.cross_le 0 _ (by decide +kernel)) (inputJ.cross_le 1 _ (by decide +kernel)) (inputJ.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputK : Input := ⟨rowK, [
  (11886205825833458660528715, 78487232472422821115614367687062113677101193),
  (11886434170335545141401646, 78472409035575105734327300850592203139097533),
  (12054520243363682379703983, 68286326228613969742564879859961198643898697),
  (14263446991000150392634458, 10984972085740140384378396641882769733432973),
  (14263721004402654169681975, 10982482529780579967458555334397270672121293),
  (14465424292036418855644779, 9294812576968565605147233481162747912454328),
  (17116136389200180471161350, 1037525759119567735806155610856552206612810),
  (17116465205283185003618370, 1037243600562477712977850750890167739152001),
  (17358509150443702626773735, 849041469942987246046987544940075031322180)], 98, 41⟩

theorem checkedK : inputK.Checked := by
  have h := inputK.assemble (a := 10557294883092994657655058696) (b := 57746558873986456253091643055) (c := 4526718897522087257090422552178) (u := 856564940998053874331634) (v := 7430496958958586087652225) (z := 3351887587411152044465246542)
    (inputK.fire_le 0 _ (by decide +kernel)) (inputK.fire_le 1 _ (by decide +kernel)) (inputK.fire_le 2 _ (by decide +kernel))
    (inputK.cross_le 0 _ (by decide +kernel)) (inputK.cross_le 1 _ (by decide +kernel)) (inputK.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputL : Input := ⟨rowL, [
  (12005082156637663869855104, 71136728008309971910775844545727684247916668),
  (12005312784858959415546777, 71123158464196084409635940295684427740760173),
  (12175079920449335394235285, 61805040174634856961571170568139802234065706),
  (14406098587965196643826124, 9762314652722668133329489404344830413400172),
  (14406375341830751298656132, 9760080066409700555763685729691317054013205),
  (14610095904539202473082342, 8246483805209692066914020231685716853584410),
  (17287318305558235972591349, 900541021245682143481342655315914821077387),
  (17287650410196901558387359, 900293667131800460175560146528615897563839),
  (17532115085447042967698810, 735466187673767385774690119021502528317019)], 98, 71⟩

theorem checkedL : inputL.Checked := by
  have h := inputL.assemble (a := 12570073713128754304303820199) (b := 69350557682539825211704305427) (c := 5778320904073533905389769862189) (u := 1038517533795944761485648) (v := 9323223675436782766956891) (z := 5687323174311592654043532554)
    (inputL.fire_le 0 _ (by decide +kernel)) (inputL.fire_le 1 _ (by decide +kernel)) (inputL.fire_le 2 _ (by decide +kernel))
    (inputL.cross_le 0 _ (by decide +kernel)) (inputL.cross_le 1 _ (by decide +kernel)) (inputL.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputM : Input := ⟨rowM, [
  (12174689369582146300553058, 61825009895713801164784037653280113942322495),
  (12174923256107660835142498, 61813049990610941977943629124316910318839832),
  (12347088853477919889229420, 53608222586449861043307750531100506230315871),
  (14609627243498575560663670, 8249681317286282380354723714870856084606484),
  (14609907907329193002170997, 8247766296221012735067511450055595804135283),
  (14816506624173503867075304, 6952129103998903056558735256763762994176783),
  (17531552692198290672796404, 735808406720875611012241763694940348632818),
  (17531889488795031602605197, 735603445219974460833774891714300037389259),
  (17779807949008204640490364, 599213422400900960758247780348697929836765)], 115, 159⟩

theorem checkedM : inputM.Checked := by
  have h := inputM.assemble (a := 14915463789741744214540865327) (b := 84808316759137388293416321958) (c := 8296683730090363206100953554010) (u := 1363161263523135378136470) (v := 12949483474132128426381196) (z := 12529933433122489088827829231)
    (inputM.fire_le 0 _ (by decide +kernel)) (inputM.fire_le 1 _ (by decide +kernel)) (inputM.fire_le 2 _ (by decide +kernel))
    (inputM.cross_le 0 _ (by decide +kernel)) (inputM.cross_le 1 _ (by decide +kernel)) (inputM.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputN : Input := ⟨rowN, [
  (12347985433667950280796111, 53568479658429773105025945474393022020047005),
  (12348222649363769204344272, 53557969470510510496691452815777538938400048),
  (12522838873562322534799666, 46354828136663866896079774429042523147478007),
  (14817582520401540336955333, 6945944736028626286860827598690064949838863),
  (14817867179236523045213126, 6944309406763803026368656727950582214470988),
  (15027406648274787041759599, 5839210196902649178424217307501824686694558),
  (17781099024481848404346400, 598573832454471796950440853604591454789170),
  (17781440615083827654255751, 598404725046614859041496296988828221249973),
  (18032887977929744450111519, 486032230274782225819454383851731661130717)], 189, 371⟩

theorem checkedN : inputN.Checked := by
  have h := inputN.assemble (a := 20640289986179476171747501380) (b := 117248826421406478501449125993) (c := 13496497498570797680768528762918) (u := 1793941073834707891267275) (v := 18240731420144211461439096) (z := 28979186261919001473022862734)
    (inputN.fire_le 0 _ (by decide +kernel)) (inputN.fire_le 1 _ (by decide +kernel)) (inputN.fire_le 2 _ (by decide +kernel))
    (inputN.cross_le 0 _ (by decide +kernel)) (inputN.cross_le 1 _ (by decide +kernel)) (inputN.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputO : Input := ⟨rowO, [
  (12523616425387869174644160, 46325023419072802999205911139075676745853177),
  (12523857015110012636250983, 46315805140015898498845751272682040582759107),
  (12700956884984301893802743, 40004409586897260891728772748088053260445820),
  (15028339710465443009572992, 5834705169246018806696964698631567441124002),
  (15028628418132015163501180, 5833311929925805713327488933778312545642159),
  (15241148261981162272563292, 4892936470567728936188243242763944895017835),
  (18034007652558531611487590, 485582288669430452760474579130076570975208),
  (18034354101758418196201416, 485443152347189180795790638324119357180355),
  (18289377914377394727075950, 393118634941165917254651911468445892176331)], 337, 890⟩

theorem checkedO : inputO.Checked := by
  have h := inputO.assemble (a := 26495738743584714282832837341) (b := 153340157392506868254740671856) (c := 23101412641113165057540237458745) (u := 2361775461047776928288486) (v := 26026533115189967536615009) (z := 69153672950804998536372974911)
    (inputO.fire_le 0 _ (by decide +kernel)) (inputO.fire_le 1 _ (by decide +kernel)) (inputO.fire_le 2 _ (by decide +kernel))
    (inputO.cross_le 0 _ (by decide +kernel)) (inputO.cross_le 1 _ (by decide +kernel)) (inputO.cross_le 2 _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, h.1, h.2⟩

def inputs := [inputG,inputH,inputI,inputJ,inputK,inputL,inputM,inputN,inputO]

theorem checked (w : Window) (hw : w ∈ windows) : ∃ d ∈ inputs, d.w = w ∧ d.Checked := by
  simp only [windows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨inputG,.head _,rfl,checkedG⟩
  · exact ⟨inputH,.tail _ (.head _),rfl,checkedH⟩
  · exact ⟨inputI,.tail _ (.tail _ (.head _)),rfl,checkedI⟩
  · exact ⟨inputJ,.tail _ (.tail _ (.tail _ (.head _))),rfl,checkedJ⟩
  · exact ⟨inputK,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),rfl,checkedK⟩
  · exact ⟨inputL,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),rfl,checkedL⟩
  · exact ⟨inputM,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),rfl,checkedM⟩
  · exact ⟨inputN,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),rfl,checkedN⟩
  · exact ⟨inputO,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),rfl,checkedO⟩

end Price

/-! It suffices to prove the weak maximum once, at the longest tape.
G and H share a second-moment numerator, so only H needs both moments. -/
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

def TopWeak : Prop :=
  ∀ {S : Finset HTPos} {P : J4.Params}, S54.ReferenceKey S P → Match2769.Zw ≤ wgt S →
    MaxFormHyp P J3.rowCovered ShrincsGolf.LIFETIME rowO.cap PkE.circuitCharge (ofQ (3 * Match2769.c))

def StrongAt (w : Window) : Prop :=
  ∀ {S : Finset HTPos} {P : J4.Params}, S54.ReferenceKey S P → Match2769.Zm ≤ wgt S →
    MaxFormHyp P J3.rowCovered ShrincsGolf.LIFETIME w.cap PkE.circuitCharge (ofQ (Match2769.c + w.excess))

def SecondAt (w : Window) (m : ℕ) (k : ℝ≥0∞) : Prop :=
  ∀ {S : Finset HTPos} {P : J4.Params}, S54.ReferenceKey S P → m ≤ wgt S →
    Cov2Hyp P J3.rowCovered ShrincsGolf.LIFETIME w.cap (k * ofQ (J7.m2Cap92 w.cap))

theorem cap_le_top (w : Window) (hw : w ∈ windows) : w.cap ≤ rowO.cap := by
  simp only [windows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem weak_below (h : TopWeak) (w : Window) (hw : w ∈ windows)
    {S : Finset HTPos} {P : J4.Params} (hp : S54.ReferenceKey S P) (hs : Match2769.Zw ≤ wgt S) :
    MaxFormHyp P J3.rowCovered ShrincsGolf.LIFETIME w.cap PkE.circuitCharge (ofQ (3 * Match2769.c)) := by
  have t := h hp hs
  have le := cap_le_top w hw
  have len : ShrincsGolf.LIFETIME + rowO.cap = (ShrincsGolf.LIFETIME + w.cap) + (rowO.cap - w.cap) := by omega
  let mx := fun l => max PkE.circuitCharge (Ycov P J3.rowCovered l)
  unfold MaxFormHyp at t ⊢
  rw [len,← ev_cat P _ _ mx] at t
  refine le_trans ?_ t
  refine expectedValue_mono _ fun l => ?_
  rw [← ev_const (sampleList P.dist (rowO.cap - w.cap)) (max PkE.circuitCharge (Ycov P J3.rowCovered l))]
  refine expectedValue_mono _ fun l' => max_le_max le_rfl ?_
  unfold Ycov
  refine expectedValue_mono _ fun b => ?_
  cases b
  · exact le_rfl
  · exact J7.cov_mono P J3.rowCovered J3.rowCovered_mono (fun _ hy => List.mem_append_left l' hy)

theorem coverage_of_reference
    (weak : TopWeak)
    (strong : ∀ d ∈ Price.inputs, d.w ∈ windows → d.Checked → StrongAt d.w)
    (second : ∀ d ∈ Price.inputs, d.w ∈ windows.tail → d.Checked →
      SecondAt d.w Match2769.Zm 1 ∧ SecondAt d.w Match2769.Zw 5) : Coverage := by
  have rest (w : Window) (hw : w ∈ windows.tail) : J7.Moments w.cap := by
    obtain ⟨d,hd,rfl,h⟩ := Price.checked w (List.mem_of_mem_tail hw)
    obtain ⟨a,b⟩ := second d hd hw h
    exact ⟨J7.moment_of_reference a,J7.moment_of_reference b⟩
  intro w hw
  obtain ⟨d,hd,rfl,h⟩ := Price.checked w hw
  refine ⟨⟨strong d hd hw h,fun hp hs => weak_below weak d.w hw hp hs⟩,?_⟩
  change d.w ∈ rowG :: windows.tail at hw
  rcases List.mem_cons.mp hw with g|tail
  · rw [g]
    exact (rest rowH List.mem_cons_self).mono (by decide) (by decide +kernel)
  · exact rest d.w tail

end ShrincsGolfCandidate.J9.Stride91
