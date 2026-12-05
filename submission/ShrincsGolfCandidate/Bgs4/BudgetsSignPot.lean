import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,888 B` SIGN budget: the contracting-regime potential table (Wave 9B Tier 1B)

`Ujt j` (`j ≤ JJ = 24`) bounds the remaining sign moment of the memoized trial loop after `j` path rejections;
`LevelOK j` is the per-trial inequality of the contracting regime, checked exactly in `ℝ` for every `j < JJ`.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- Number of contracting levels. -/
def JJ : Nat := 80

/-- `1 - p_acc` (`failMass (decodeHMsgTarget ...)`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

/-- Potential table. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((345707525657551 : ℝ) / 17179869184)
  | 1 => ((43373514178461 : ℝ) / 2147483648)
  | 2 => ((174139112626943 : ℝ) / 8589934592)
  | 3 => ((174788983900465 : ℝ) / 8589934592)
  | 4 => ((350887449332995 : ℝ) / 17179869184)
  | 5 => ((44025847468907 : ℝ) / 2147483648)
  | 6 => ((353536070797117 : ℝ) / 17179869184)
  | 7 => ((177437720010181 : ℝ) / 8589934592)
  | 8 => ((22264068770833 : ℝ) / 1073741824)
  | 9 => ((357587388171711 : ℝ) / 17179869184)
  | 10 => ((359012537817209 : ℝ) / 17179869184)
  | 11 => ((180813944239801 : ℝ) / 8589934592)
  | 12 => ((390691176091071 : ℝ) / 17179869184)
  | 13 => ((252499222068163 : ℝ) / 4294967296)
  | 14 => ((7378185461657135 : ℝ) / 8589934592)
  | 15 => ((319336896975585329 : ℝ) / 17179869184)
  | 16 => ((7042668165722088593 : ℝ) / 17179869184)
  | 17 => ((154882153244718674121 : ℝ) / 17179869184)
  | 18 => ((1696572504535625604389 : ℝ) / 8589934592)
  | 19 => ((18512052205797197300239 : ℝ) / 4294967296)
  | 20 => ((1609647374083354159212235 : ℝ) / 17179869184)
  | 21 => ((17426683870497141630942469 : ℝ) / 8589934592)
  | 22 => ((187927498680888191465846093 : ℝ) / 4294967296)
  | 23 => ((8074417278112120928222727989 : ℝ) / 8589934592)
  | 24 => ((345550076791839835235822662267 : ℝ) / 17179869184)
  | 25 => ((3682335623873582705277818291419 : ℝ) / 8589934592)
  | 26 => ((78168516298853557620726299118331 : ℝ) / 8589934592)
  | 27 => ((3305445548393674923219484682878009 : ℝ) / 17179869184)
  | 28 => ((34803367142433751028303245202768671 : ℝ) / 8589934592)
  | 29 => ((729943148599281082776911930730812719 : ℝ) / 8589934592)
  | 30 => ((30494863259286701026836226410371628797 : ℝ) / 17179869184)
  | 31 => ((634406381241491201943614026625000735535 : ℝ) / 17179869184)
  | 32 => ((13144220817075559940656996151945321996657 : ℝ) / 17179869184)
  | 33 => ((67805014552222050113329715402696892145079 : ℝ) / 4294967296)
  | 34 => ((2786708687185060374632227980408393719063023 : ℝ) / 8589934592)
  | 35 => ((114058387550180226348938753300835650310563513 : ℝ) / 17179869184)
  | 36 => ((581128043854149662619049255503498040607482167 : ℝ) / 4294967296)
  | 37 => ((5897098144648576950684366408573235298676189903 : ℝ) / 2147483648)
  | 38 => ((476737934097511711707997217046975442720438923879 : ℝ) / 8589934592)
  | 39 => ((9594863202196098293050181276944807715562095085943 : ℝ) / 8589934592)
  | 40 => ((24036896930946421881365729210704708182081400752931 : ℝ) / 1073741824)
  | 41 => ((3837613774715697829213301310025560582523338677064295 : ℝ) / 8589934592)
  | 42 => ((19065584122453641043286212087425293840185366241792591 : ℝ) / 2147483648)
  | 43 => ((3018127221835428200386254056462677648066665048580005503 : ℝ) / 17179869184)
  | 44 => ((7433377051625898948822290904043033724019663905700133877 : ℝ) / 2147483648)
  | 45 => ((583335538874902595869023806436287468596284202095840618593 : ℝ) / 8589934592)
  | 46 => ((11395065822366632581750103666785694268602711461990307590379 : ℝ) / 8589934592)
  | 47 => ((443265302846453152912127011754824467403920824753115591152431 : ℝ) / 17179869184)
  | 48 => ((8584034618548949997183774905262716691516469573617895573555957 : ℝ) / 17179869184)
  | 49 => ((165509243718867287696639075162066312482679145638693191352633043 : ℝ) / 17179869184)
  | 50 => ((3177227443743038069723712151893167724215669732422349319276141791 : ℝ) / 17179869184)
  | 51 => ((3795261894190221982989940410438345908690607027641668098996554255 : ℝ) / 1073741824)
  | 52 => ((288864782345337512438274600429937604844590006469919560753930421595 : ℝ) / 4294967296)
  | 53 => ((21888643869684861667670198196153514185066416514956807400656169018337 : ℝ) / 17179869184)
  | 54 => ((412806424185693778652737552497030918013151223899311128007566937827283 : ℝ) / 17179869184)
  | 55 => ((3875245421888097011552447346821723475539417093594720507715584091834541 : ℝ) / 8589934592)
  | 56 => ((72431739054588152899416849202605227254651229265587831015400707664874227 : ℝ) / 8589934592)
  | 57 => ((1347712490797726475831595931788913948586056098101318554463493245855145071 : ℝ) / 8589934592)
  | 58 => ((12481473694465584691502055600563441019865114197611494198503076861052076653 : ℝ) / 4294967296)
  | 59 => ((460273836604207060665570765412425453805640148313563626361285462879057858577 : ℝ) / 8589934592)
  | 60 => ((4223962149503913647699255938883045391530938294369042911748143974171962654613 : ℝ) / 4294967296)
  | 61 => ((308687065518862454908854425073736943000002610506030813123711809646608009963907 : ℝ) / 17179869184)
  | 62 => ((5613747542115309868945797697003798098639955985886531766597593201954220131017333 : ℝ) / 17179869184)
  | 63 => ((50809462033123674915899095884294912546379655364849576476257121909309947766025109 : ℝ) / 8589934592)
  | 64 => ((1830942654091163581421815456606086355840878961487986016094465526041439537332634235 : ℝ) / 17179869184)
  | 65 => ((32835558992482271029372558387750339948851467718040313012427098265368203094944323927 : ℝ) / 17179869184)
  | 66 => ((36631493902589403268612222294940151661916206634214773561591404153724365191892328197 : ℝ) / 1073741824)
  | 67 => ((10412529900330498297581182542734225028103183826218433506772201091537359858985679950999 : ℝ) / 17179869184)
  | 68 => ((184111195646200886521164289075092402407384932302686229035193857791571315294940241199777 : ℝ) / 17179869184)
  | 69 => ((1619970783236454577440201511484580276741761703020142932672748843233651758763260256440035 : ℝ) / 8589934592)
  | 70 => ((56743728275923366794672027231348832433983452175501600009621222470528750591644335310867671 : ℝ) / 17179869184)
  | 71 => ((989037703405185981960237712135281862844093489389847244980876718098617037157499067244623413 : ℝ) / 17179869184)
  | 72 => ((8577932334219971123786374881855264045641955588445242632999728797450640535324569959855240477 : ℝ) / 8589934592)
  | 73 => ((296147152719561726430779913609132593669053417823157015851596397401061922024609372812724740843 : ℝ) / 17179869184)
  | 74 => ((1271826932383564151922393293511792125367415686250999596384976379599737678242340393220252953017 : ℝ) / 4294967296)
  | 75 => ((86964934205001969847847481738343090745800481293501199276371757626269538362071239548245054411891 : ℝ) / 17179869184)
  | 76 => ((1479333796291669022863024904224168577231004780176535702537118340323310851445968181909464787404337 : ℝ) / 17179869184)
  | 77 => ((25040561239106372108284720003447600545208751342601377561893462067424196584925050529931785189492307 : ℝ) / 17179869184)
  | 78 => ((52720286121173321567901757827719209299422081367753797658224028442266970033506450142463537769766615 : ℝ) / 2147483648)
  | 79 => ((7068496978854781305160374538936828602913690383557973849758348028963872742633489475352561084875962907 : ℝ) / 17179869184)
  | _ => (6861071369509416515175653495433540310025893056400209109808641025218028420784910448854040576 : ℝ)

def LevelOK (j : Nat) : Prop :=
  zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
      (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
      512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1))))) ≤ Ujt j ∧ 1 ≤ Ujt j

set_option maxRecDepth 20000 in
theorem lvl_0 : LevelOK 0 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_1 : LevelOK 1 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_2 : LevelOK 2 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_3 : LevelOK 3 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_4 : LevelOK 4 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_5 : LevelOK 5 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_6 : LevelOK 6 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_7 : LevelOK 7 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_8 : LevelOK 8 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_9 : LevelOK 9 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_10 : LevelOK 10 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_11 : LevelOK 11 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_12 : LevelOK 12 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_13 : LevelOK 13 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_14 : LevelOK 14 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_15 : LevelOK 15 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_16 : LevelOK 16 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_17 : LevelOK 17 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_18 : LevelOK 18 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_19 : LevelOK 19 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_20 : LevelOK 20 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_21 : LevelOK 21 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_22 : LevelOK 22 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_23 : LevelOK 23 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_24 : LevelOK 24 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_25 : LevelOK 25 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_26 : LevelOK 26 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_27 : LevelOK 27 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_28 : LevelOK 28 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_29 : LevelOK 29 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_30 : LevelOK 30 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_31 : LevelOK 31 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_32 : LevelOK 32 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_33 : LevelOK 33 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_34 : LevelOK 34 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_35 : LevelOK 35 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_36 : LevelOK 36 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_37 : LevelOK 37 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_38 : LevelOK 38 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_39 : LevelOK 39 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_40 : LevelOK 40 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_41 : LevelOK 41 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_42 : LevelOK 42 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_43 : LevelOK 43 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_44 : LevelOK 44 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_45 : LevelOK 45 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_46 : LevelOK 46 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_47 : LevelOK 47 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_48 : LevelOK 48 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_49 : LevelOK 49 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_50 : LevelOK 50 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_51 : LevelOK 51 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_52 : LevelOK 52 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_53 : LevelOK 53 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_54 : LevelOK 54 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_55 : LevelOK 55 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_56 : LevelOK 56 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_57 : LevelOK 57 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_58 : LevelOK 58 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_59 : LevelOK 59 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_60 : LevelOK 60 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_61 : LevelOK 61 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_62 : LevelOK 62 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_63 : LevelOK 63 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_64 : LevelOK 64 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_65 : LevelOK 65 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_66 : LevelOK 66 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_67 : LevelOK 67 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_68 : LevelOK 68 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_69 : LevelOK 69 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_70 : LevelOK 70 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_71 : LevelOK 71 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_72 : LevelOK 72 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_73 : LevelOK 73 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_74 : LevelOK 74 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_75 : LevelOK 75 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_76 : LevelOK 76 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_77 : LevelOK 77 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_78 : LevelOK 78 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_79 : LevelOK 79 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

theorem levelOK_all : ∀ j, j < JJ → LevelOK j
  | 0, _ => lvl_0
  | 1, _ => lvl_1
  | 2, _ => lvl_2
  | 3, _ => lvl_3
  | 4, _ => lvl_4
  | 5, _ => lvl_5
  | 6, _ => lvl_6
  | 7, _ => lvl_7
  | 8, _ => lvl_8
  | 9, _ => lvl_9
  | 10, _ => lvl_10
  | 11, _ => lvl_11
  | 12, _ => lvl_12
  | 13, _ => lvl_13
  | 14, _ => lvl_14
  | 15, _ => lvl_15
  | 16, _ => lvl_16
  | 17, _ => lvl_17
  | 18, _ => lvl_18
  | 19, _ => lvl_19
  | 20, _ => lvl_20
  | 21, _ => lvl_21
  | 22, _ => lvl_22
  | 23, _ => lvl_23
  | 24, _ => lvl_24
  | 25, _ => lvl_25
  | 26, _ => lvl_26
  | 27, _ => lvl_27
  | 28, _ => lvl_28
  | 29, _ => lvl_29
  | 30, _ => lvl_30
  | 31, _ => lvl_31
  | 32, _ => lvl_32
  | 33, _ => lvl_33
  | 34, _ => lvl_34
  | 35, _ => lvl_35
  | 36, _ => lvl_36
  | 37, _ => lvl_37
  | 38, _ => lvl_38
  | 39, _ => lvl_39
  | 40, _ => lvl_40
  | 41, _ => lvl_41
  | 42, _ => lvl_42
  | 43, _ => lvl_43
  | 44, _ => lvl_44
  | 45, _ => lvl_45
  | 46, _ => lvl_46
  | 47, _ => lvl_47
  | 48, _ => lvl_48
  | 49, _ => lvl_49
  | 50, _ => lvl_50
  | 51, _ => lvl_51
  | 52, _ => lvl_52
  | 53, _ => lvl_53
  | 54, _ => lvl_54
  | 55, _ => lvl_55
  | 56, _ => lvl_56
  | 57, _ => lvl_57
  | 58, _ => lvl_58
  | 59, _ => lvl_59
  | 60, _ => lvl_60
  | 61, _ => lvl_61
  | 62, _ => lvl_62
  | 63, _ => lvl_63
  | 64, _ => lvl_64
  | 65, _ => lvl_65
  | 66, _ => lvl_66
  | 67, _ => lvl_67
  | 68, _ => lvl_68
  | 69, _ => lvl_69
  | 70, _ => lvl_70
  | 71, _ => lvl_71
  | 72, _ => lvl_72
  | 73, _ => lvl_73
  | 74, _ => lvl_74
  | 75, _ => lvl_75
  | 76, _ => lvl_76
  | 77, _ => lvl_77
  | 78, _ => lvl_78
  | 79, _ => lvl_79
  | n + 80, h => absurd h (by unfold JJ; omega)

theorem Ujt_JJ : Ujt JJ = (6861071369509416515175653495433540310025893056400209109808641025218028420784910448854040576 : ℝ) := rfl

end ShrincsGolfCandidate.Bgs4.Budgets
