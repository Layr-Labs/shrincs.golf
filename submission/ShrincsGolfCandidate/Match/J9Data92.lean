import ShrincsGolfCandidate.Match.J9Coverage92

/-! Exact coverage inputs for the salt-92 windows. The firewall numerator is
in millionths of 2⁻¹²⁷. The exponents are certified by ex_ok at each cap. -/
namespace Match92
open Match2769
open ShrincsGolfCandidate.S2795.Sheet (slot expsum s3)

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

structure Certified where
  data : Data
  checks : @Checks data
  le_full : @m2C data ≤ Match2769.m2C

namespace G

abbrev inputs : Data where
  cap := 1024
  exps := [(11756315672309464306078967, 87389801189214968458242166901164207019108921), (11756541521507088877777726, 87373476719452341134125193618920498276473440), (11922790782506999340390372, 76147602963996724674668149674743825408716802), (14107578806771357167294761, 12496633709705720290993402163721584328608283), (14107849825808506653333272, 12493832507202734370889788007806924384767170), (14307348939008399208468447, 10593211002459310247493928613817724327415878), (16929094568125628600753713, 1211132859364440311082781413522167723118460), (16929419790970207983999926, 1210807086607708953863338562323730343275686), (17168818726810079050162136, 993283648775159838156762621653457964764146)]
  crossNum := 24
  secondNum := 123
  fireNum := 100

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end G

namespace H

abbrev inputs : Data where
  cap := 611382492
  exps := [(11762852750541814797114979, 86918529750974205917902360580486235614995912), (11763078725322480411414658, 86902284287614988943937225592402841760575190), (11929420428925628098706409, 75731158898566896792880952721952883889390053), (14115423300650177756537975, 12415807902665869532129856641607290430365616), (14115694470386976493697589, 12413023270442467666318261513262310199744446), (14315304514710753718447691, 10523729150472709299654482477919014559918827), (16938507960780213307845570, 1201738902270808921258608422729428032953722), (16938833364464371792437107, 1201415476601889601930777414219543515595754), (17178365417652904462137230, 985470738373991572425046054493554059332218)]
  crossNum := 24
  secondNum := 123
  fireNum := 100

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end H

namespace I

abbrev inputs : Data where
  cap := 2056437386
  exps := [(11778303720822318860733230, 85814715165669021102528244080892340121331823), (11778529992429757219170651, 85798654944119747763866562991062838018731784), (11945090192410721271294579, 74755886735312421163473712720547745511484973), (14133964464986782632879877, 12226840789953412904769598043592301092844116), (14134235990915708663004782, 12224094937850258387531225558767301326878182), (14334108230892865525553495, 10361308759710323567590536999797299405082518), (16960757357984139159455852, 1179824056973567077085058958086529340577780), (16961083189098850395605738, 1179506112248637218271666719486257974574931), (17200929877071438630664194, 967247637054873256321007240556854776666006)]
  crossNum := 26
  secondNum := 126
  fireNum := 100

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end I

namespace J

abbrev inputs : Data where
  cap := 5333738689
  exps := [(11813345631855015064447752, 83362995160085543104616839497233285458286111), (11813572576648484707069390, 83347347366180855885407738463735997123417398), (11980628313834776789284895, 72590315414149873465688826911456515601466314), (14176014758226018077337302, 11808863724359814776281326916572810372549876), (14176287091978181648483269, 11806203850681560110346091151483316594167820), (14376753976601732147141875, 10002177536625754199135302618289676163833016), (17011217709871221692804762, 1131592008524021934749286852590900219344325), (17011544510373817978179922, 1131286154473889093387901211513090165894102), (17252104771922078576570250, 927157699996553748912258449715145369942805)]
  crossNum := 30
  secondNum := 131
  fireNum := 100

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end J

namespace K

abbrev inputs : Data where
  cap := 12148001999
  exps := [(11886205825833458660528715, 78487232472422821115614367687062113677101193), (11886434170335545141401646, 78472409035575105734327300850592203139097533), (12054520243363682379703983, 68286326228613969742564879859961198643898697), (14263446991000150392634458, 10984972085740140384378396641882769733432973), (14263721004402654169681975, 10982482529780579967458555334397270672121293), (14465424292036418855644779, 9294812576968565605147233481162747912454328), (17116136389200180471161350, 1037525759119567735806155610856552206612810), (17116465205283185003618370, 1037243600562477712977850750890167739152001), (17358509150443702626773735, 849041469942987246046987544940075031322180)]
  crossNum := 41
  secondNum := 144
  fireNum := 100

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end K

namespace L

abbrev inputs : Data where
  cap := 23265933138
  exps := [(12005082156637663869855104, 71136728008309971910775844545727684247916668), (12005312784858959415546777, 71123158464196084409635940295684427740760173), (12175079920449335394235285, 61805040174634856961571170568139802234065706), (14406098587965196643826124, 9762314652722668133329489404344830413400172), (14406375341830751298656132, 9760080066409700555763685729691317054013205), (14610095904539202473082342, 8246483805209692066914020231685716853584410), (17287318305558235972591349, 900541021245682143481342655315914821077387), (17287650410196901558387359, 900293667131800460175560146528615897563839), (17532115085447042967698810, 735466187673767385774690119021502528317019)]
  crossNum := 71
  secondNum := 170
  fireNum := 100

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end L

namespace M

abbrev inputs : Data where
  cap := 39128479546
  exps := [(12174689369582146300553058, 61825009895713801164784037653280113942322495), (12174923256107660835142498, 61813049990610941977943629124316910318839832), (12347088853477919889229420, 53608222586449861043307750531100506230315871), (14609627243498575560663670, 8249681317286282380354723714870856084606484), (14609907907329193002170997, 8247766296221012735067511450055595804135283), (14816506624173503867075304, 6952129103998903056558735256763762994176783), (17531552692198290672796404, 735808406720875611012241763694940348632818), (17531889488795031602605197, 735603445219974460833774891714300037389259), (17779807949008204640490364, 599213422400900960758247780348697929836765)]
  crossNum := 159
  secondNum := 229
  fireNum := 118

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end M

namespace N

abbrev inputs : Data where
  cap := 55336026449
  exps := [(12347985433667950280796111, 53568479658429773105025945474393022020047005), (12348222649363769204344272, 53557969470510510496691452815777538938400048), (12522838873562322534799666, 46354828136663866896079774429042523147478007), (14817582520401540336955333, 6945944736028626286860827598690064949838863), (14817867179236523045213126, 6944309406763803026368656727950582214470988), (15027406648274787041759599, 5839210196902649178424217307501824686694558), (17781099024481848404346400, 598573832454471796950440853604591454789170), (17781440615083827654255751, 598404725046614859041496296988828221249973), (18032887977929744450111519, 486032230274782225819454383851731661130717)]
  crossNum := 371
  secondNum := 340
  fireNum := 194

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end N

namespace O

abbrev inputs : Data where
  cap := 71761947897
  exps := [(12523616425387869174644160, 46325023419072802999205911139075676745853177), (12523857015110012636250983, 46315805140015898498845751272682040582759107), (12700956884984301893802743, 40004409586897260891728772748088053260445820), (15028339710465443009572992, 5834705169246018806696964698631567441124002), (15028628418132015163501180, 5833311929925805713327488933778312545642159), (15241148261981162272563292, 4892936470567728936188243242763944895017835), (18034007652558531611487590, 485582288669430452760474579130076570975208), (18034354101758418196201416, 485443152347189180795790638324119357180355), (18289377914377394727075950, 393118634941165917254651911468445892176331)]
  crossNum := 890
  secondNum := 576
  fireNum := 346

local instance : Data := inputs

private theorem ex_ok : ∀ k < 3, ∀ y < 3, ex1 k y * Y y ≤ (LD-128)*slot k*2^80 ∧ 2^160 * (Nat.factorial 89 * 2^(80*89)) ≤ ex2 k y * expsum (ex1 k y) := by decide +kernel
private theorem ends : ∀ k < 3, LD*slot k/Z = LD*slot k/Zm ∧ (∀ y < 2, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y) ∧ ∀ y < 3, 36 < Y y ∧ Y y ≤ Z ∧
    (1 + 1/10^9 : ℚ) * (36/Y y) ≤ 1/10^9 := by decide +kernel
private theorem ends_weak : ∀ k < 3, ∀ y < 3, (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 2) * Y y ∧
    ((Z : ℚ)/Y y - 1) * ((((LD-128)*slot k/Z + 1 : Nat) : ℚ) - ((LD-128)*slot k : Nat)/(Z : ℚ)) ≤ 1/501 ∨ (LD-128)*slot k ≤ ((LD-128)*slot k/Z + 1) * Y y := by decide +kernel
private theorem joint_main_0 : heavyM ≤ muLo := by decide +kernel
private theorem joint_main_1 : 2*shift + acc*heavyM ≤ 4*D := by decide +kernel
private theorem fire_num : acc * ((s3 fun k => sh 2 k * fireK k) + last 2) ≤ fire := by decide +kernel
private theorem x_num : (s3 fun k => sh 2 k * (slot k/Y 2 * xK k)) ≤ xM := by decide +kernel
private theorem m2C_nums_0 : m2X 1 xM ≤ m2C := by decide +kernel
private theorem m2C_nums_1 : m2X 2 xM ≤ 5*m2C := by decide +kernel
private theorem weak_num : c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c := by decide +kernel
private theorem mu_lt : acc * muLo < c := by decide +kernel
private theorem shift_nonneg : 0 ≤ shift := by decide +kernel
private theorem le_full : m2C ≤ Match2769.m2C := by decide +kernel

def cert : Certified :=
  ⟨inputs, ⟨ex_ok, ends, ends_weak, ⟨joint_main_0, joint_main_1⟩,
    fire_num, x_num, ⟨m2C_nums_0, m2C_nums_1⟩, weak_num, mu_lt, shift_nonneg⟩, le_full⟩

end O

def certificates : List Certified :=
  [G.cert, H.cert, I.cert, J.cert, K.cert, L.cert, M.cert, N.cert, O.cert]

def lookup (cap : Nat) := certificates.find? fun c => c.data.cap == cap

theorem lookup_cap {cap : Nat} {c : Certified} (h : lookup cap = some c) : c.data.cap = cap :=
  eq_of_beq (List.find?_some (p := fun x : Certified => x.data.cap == cap) h)

end Match92
