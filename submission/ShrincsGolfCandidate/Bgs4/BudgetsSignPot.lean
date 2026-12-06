import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,873 B` SIGN budget: the contracting-regime potential table (`W10-2873`)

`Ujt j` (`j ≤ JJ = 52`) bounds the remaining sign moment of the memoized trial loop after `j` path rejections;
`LevelOK j` is the per-trial inequality of the contracting regime, checked exactly in `ℝ` for every `j < JJ`.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- Number of contracting levels. -/
def JJ : Nat := 52

/-- `1 - p_acc` (`failMass (decodeHMsgTarget ...)`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 207 - HMSG_PASS : Nat) : ℝ) / 2 ^ 207

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 49 * BGS_NP ^ 9) : Nat) : ℝ) / 2 ^ 256

/-- Potential table. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((21845656629837 : ℝ) / 1073741824)
  | 1 => ((5481295362425 : ℝ) / 268435456)
  | 2 => ((11002643553751 : ℝ) / 536870912)
  | 3 => ((22085981989981 : ℝ) / 1073741824)
  | 4 => ((22168628592253 : ℝ) / 1073741824)
  | 5 => ((11498667688991 : ℝ) / 536870912)
  | 6 => ((183435782350777 : ℝ) / 536870912)
  | 7 => ((34118579261304355 : ℝ) / 268435456)
  | 8 => (44112735821 : ℝ)
  | 9 => (13619051958892 : ℝ)
  | 10 => (3783392504712006 : ℝ)
  | 11 => (954729651162445888 : ℝ)
  | 12 => (220575470549021810625 : ℝ)
  | 13 => (46966675516799719356934 : ℝ)
  | 14 => (9269100449175670742454105 : ℝ)
  | 15 => (1703830015841256197150693703 : ℝ)
  | 16 => (292962096950895421800646458580 : ℝ)
  | 17 => (47296265019282881572703176808972 : ℝ)
  | 18 => (7193195073284834699690130156268949 : ℝ)
  | 19 => (1033691182293632886581275542104722127 : ℝ)
  | 20 => (140733251616645463648712834770315292952 : ℝ)
  | 21 => (18196591923498150310505111266044650023202 : ℝ)
  | 22 => (2239362066233145585872261176413737588479219 : ℝ)
  | 23 => (262826285539255259105883315192522611861556368 : ℝ)
  | 24 => (29472650394876573740096168382625139876062804055 : ℝ)
  | 25 => (3163053296430229822387385355868852715355437070358 : ℝ)
  | 26 => (325390290154916936837190744344033245725100611122258 : ℝ)
  | 27 => (32131907184689339997443403932342882482836531617212185 : ℝ)
  | 28 => (3049860929671752525759623886965722210171008446692988983 : ℝ)
  | 29 => (278594408788555652127581430387535016651354551757539696816 : ℝ)
  | 30 => (24519651925995088219724493602247684882686050880479449375697 : ℝ)
  | 31 => (2081486165798817754781445926992968486414663439053209543017988 : ℝ)
  | 32 => (170603534402179398131877902312621317749934391787753931827480649 : ℝ)
  | 33 => (13513524164683901578778827308657686935309319538721849305858753980 : ℝ)
  | 34 => (1035384010248484321147873550467222371647273428073987318285237175398 : ℝ)
  | 35 => (76798028060106320719893915584563790276888048684834359685224632785434 : ℝ)
  | 36 => (5518961046035315207911867379893480113183070494995562179962394787442749 : ℝ)
  | 37 => (384544928248469550076452959769049439021118875464427769200520702488581918 : ℝ)
  | 38 => (25997147534299090928401558810143634259764320211001963134122757516320651427 : ℝ)
  | 39 => (1706409902081393457276163142310013707414509746718688694921457227796739807939 : ℝ)
  | 40 => (108816647658525219243256528164288065984688432151122336770557830862958215358791 : ℝ)
  | 41 => (6745638419239733740142989377098306636940009278010956145114894686010079165139229 : ℝ)
  | 42 => (406738308345203436240117826889592278009190600851056869558381889164736983723732716 : ℝ)
  | 43 => (23867559471257763230128831517913609687977189484669811384612176367979213806710985542 : ℝ)
  | 44 => (1363726677360015593999317978722893321346872959064822196285795734367942660270449981692 : ℝ)
  | 45 => (75908100006710303696596558970846819909926488227554464000841000772422777647231187638776 : ℝ)
  | 46 => (4118088940153233718480209578699955057294364459632868309434229213263449718738382447464118 : ℝ)
  | 47 => (217844396304363846767533952073821125337915780433012564741574693395385306101438453661955389 : ℝ)
  | 48 => (11241592921207229161377901921061387368578173694666773075161233878677138894661502424859917104 : ℝ)
  | 49 => (566134754258781538619790192042012222345064109390379434943332759183398849172528794215583666986 : ℝ)
  | 50 => (27835206972761953337670743790733225702003508330732480299357868222525982341430072747021952870217 : ℝ)
  | 51 => (1336647391672817784513027643544618368064743015670377456911643578295366427485893130944979147436866 : ℝ)
  | _ => (62711244382740469450316340404571694114663778086064852417663924704655482261590993648330402521153536 : ℝ)

def LevelOK (j : Nat) : Prop :=
  zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
      (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
      512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1))))) ≤ Ujt j ∧ 1 ≤ Ujt j

set_option maxRecDepth 20000 in
theorem lvl_0 : LevelOK 0 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_1 : LevelOK 1 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_2 : LevelOK 2 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_3 : LevelOK 3 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_4 : LevelOK 4 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_5 : LevelOK 5 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_6 : LevelOK 6 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_7 : LevelOK 7 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_8 : LevelOK 8 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_9 : LevelOK 9 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_10 : LevelOK 10 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_11 : LevelOK 11 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_12 : LevelOK 12 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_13 : LevelOK 13 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_14 : LevelOK 14 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_15 : LevelOK 15 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_16 : LevelOK 16 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_17 : LevelOK 17 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_18 : LevelOK 18 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_19 : LevelOK 19 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_20 : LevelOK 20 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_21 : LevelOK 21 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_22 : LevelOK 22 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_23 : LevelOK 23 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_24 : LevelOK 24 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_25 : LevelOK 25 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_26 : LevelOK 26 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_27 : LevelOK 27 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_28 : LevelOK 28 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_29 : LevelOK 29 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_30 : LevelOK 30 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_31 : LevelOK 31 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_32 : LevelOK 32 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_33 : LevelOK 33 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_34 : LevelOK 34 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_35 : LevelOK 35 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_36 : LevelOK 36 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_37 : LevelOK 37 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_38 : LevelOK 38 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_39 : LevelOK 39 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_40 : LevelOK 40 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_41 : LevelOK 41 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_42 : LevelOK 42 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_43 : LevelOK 43 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_44 : LevelOK 44 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_45 : LevelOK 45 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_46 : LevelOK 46 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_47 : LevelOK 47 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_48 : LevelOK 48 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_49 : LevelOK 49 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_50 : LevelOK 50 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
set_option maxRecDepth 20000 in
theorem lvl_51 : LevelOK 51 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, HMSG_FIBER, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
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
  | n + 52, h => absurd h (by unfold JJ; omega)

theorem Ujt_JJ : Ujt JJ = (62711244382740469450316340404571694114663778086064852417663924704655482261590993648330402521153536 : ℝ) := rfl

end ShrincsGolfCandidate.Bgs4.Budgets
