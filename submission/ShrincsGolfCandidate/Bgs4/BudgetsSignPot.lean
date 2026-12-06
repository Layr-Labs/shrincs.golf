import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,876 B` SIGN budget (gate carry; unchanged by the WOTS carry): the contracting-regime potential table (`9L5`, `K = 2300`, `JJ = 104`)
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

def JJ : Nat := 104
def OM_INT : Nat := 15043
def KPOW : Nat := 176
noncomputable def kappaR : ℝ := (6473 : ℝ) / 1000000000000

noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

noncomputable def Ujt : Nat → ℝ
  | 0 => ((1328943879 : ℝ) / 65536)
  | 1 => ((1333869879 : ℝ) / 65536)
  | 2 => ((669416255 : ℝ) / 32768)
  | 3 => ((1343832183 : ℝ) / 65536)
  | 4 => ((674434657 : ℝ) / 32768)
  | 5 => ((676972163 : ℝ) / 32768)
  | 6 => ((84941103 : ℝ) / 4096)
  | 7 => ((341052429 : ℝ) / 16384)
  | 8 => ((1369400973 : ℝ) / 65536)
  | 9 => ((687315933 : ℝ) / 32768)
  | 10 => ((1379902853 : ℝ) / 65536)
  | 11 => ((1385214395 : ℝ) / 65536)
  | 12 => ((347641741 : ℝ) / 16384)
  | 13 => ((348990259 : ℝ) / 16384)
  | 14 => ((1401397097 : ℝ) / 65536)
  | 15 => ((1406875639 : ℝ) / 65536)
  | 16 => ((706198581 : ℝ) / 32768)
  | 17 => ((708981087 : ℝ) / 32768)
  | 18 => ((1423571191 : ℝ) / 65536)
  | 19 => ((714612369 : ℝ) / 32768)
  | 20 => ((1434923347 : ℝ) / 65536)
  | 21 => ((180083445 : ℝ) / 8192)
  | 22 => ((1446457925 : ℝ) / 65536)
  | 23 => ((1452295003 : ℝ) / 65536)
  | 24 => ((1458179361 : ℝ) / 65536)
  | 25 => ((1464111577 : ℝ) / 65536)
  | 26 => ((367523059 : ℝ) / 16384)
  | 27 => ((738060967 : ℝ) / 32768)
  | 28 => ((1482201279 : ℝ) / 65536)
  | 29 => ((744165443 : ℝ) / 32768)
  | 30 => ((373627845 : ℝ) / 16384)
  | 31 => ((187592925 : ℝ) / 8192)
  | 32 => ((188378449 : ℝ) / 8192)
  | 33 => ((1513364615 : ℝ) / 65536)
  | 34 => ((759877569 : ℝ) / 32768)
  | 35 => ((1526199841 : ℝ) / 65536)
  | 36 => ((766349709 : ℝ) / 32768)
  | 37 => ((1539254573 : ℝ) / 65536)
  | 38 => ((1545866021 : ℝ) / 65536)
  | 39 => ((1552534493 : ℝ) / 65536)
  | 40 => ((194907591 : ℝ) / 8192)
  | 41 => ((1566045481 : ℝ) / 65536)
  | 42 => ((1572889521 : ℝ) / 65536)
  | 43 => ((1579793627 : ℝ) / 65536)
  | 44 => ((1586758595 : ℝ) / 65536)
  | 45 => ((796892617 : ℝ) / 32768)
  | 46 => ((800437183 : ℝ) / 32768)
  | 47 => ((1608026831 : ℝ) / 65536)
  | 48 => ((201905435 : ℝ) / 8192)
  | 49 => ((811262591 : ℝ) / 32768)
  | 50 => ((814936411 : ℝ) / 32768)
  | 51 => ((409321825 : ℝ) / 16384)
  | 52 => ((1644769533 : ℝ) / 65536)
  | 53 => ((1652320455 : ℝ) / 65536)
  | 54 => ((1659941015 : ℝ) / 65536)
  | 55 => ((208454023 : ℝ) / 8192)
  | 56 => ((1675394947 : ℝ) / 65536)
  | 57 => ((841615157 : ℝ) / 32768)
  | 58 => ((845569711 : ℝ) / 32768)
  | 59 => ((1699126733 : ℝ) / 65536)
  | 60 => ((426823383 : ℝ) / 16384)
  | 61 => ((1718520783 : ℝ) / 65536)
  | 62 => ((453475219 : ℝ) / 16384)
  | 63 => ((4231507943 : ℝ) / 65536)
  | 64 => ((34765030003 : ℝ) / 32768)
  | 65 => ((1804577004457 : ℝ) / 65536)
  | 66 => ((2939309995419 : ℝ) / 4096)
  | 67 => ((601744313675581 : ℝ) / 32768)
  | 68 => ((30221799822985811 : ℝ) / 65536)
  | 69 => (11365602847395 : ℝ)
  | 70 => (274980189493153 : ℝ)
  | 71 => (6532030194109592 : ℝ)
  | 72 => (152374147571988563 : ℝ)
  | 73 => (3491136037406217971 : ℝ)
  | 74 => (78575715169164082714 : ℝ)
  | 75 => (1737590613788128802953 : ℝ)
  | 76 => (37758386666440624306033 : ℝ)
  | 77 => (806405467472239021497649 : ℝ)
  | 78 => (16929057434981653087523570 : ℝ)
  | 79 => (349393368043372369259221306 : ℝ)
  | 80 => (7090233239864061658152638538 : ℝ)
  | 81 => (141491385325058838388762467199 : ℝ)
  | 82 => (2777032616948721942400484713373 : ℝ)
  | 83 => (53612947866062468180567127220752 : ℝ)
  | 84 => (1018241329637713600433044396699668 : ℝ)
  | 85 => (19027298014032654527196605978504986 : ℝ)
  | 86 => (349864931291013394780490356784699706 : ℝ)
  | 87 => (6330975940878963661456190273363640216 : ℝ)
  | 88 => (112755183855151049589548550834788289827 : ℝ)
  | 89 => (1976720431228901324117539157655177751554 : ℝ)
  | 90 => (34114798391249824516200933821308141777870 : ℝ)
  | 91 => (579660686154312528936686379558930336002645 : ℝ)
  | 92 => (9697990801581392205627874912677812355608166 : ℝ)
  | 93 => (159774976681028031425196972489021528572778192 : ℝ)
  | 94 => (2592363167414817047619546452255913806026578095 : ℝ)
  | 95 => (41426941553337762334772272839978315439488866452 : ℝ)
  | 96 => (652091595237103729802456234197563449149377270600 : ℝ)
  | 97 => (10111386347419037841665103283804701312002061666853 : ℝ)
  | 98 => (154463472459303183209632561277133664619646340756520 : ℝ)
  | 99 => (2324820685028065597373008773901754598392336381155737 : ℝ)
  | 100 => (34477542231578583001951891932299726026410788689286403 : ℝ)
  | 101 => (503848451681732350455258562401831183095727893577599929 : ℝ)
  | 102 => (7256263104568694756577623516820779244484074730635318041 : ℝ)
  | 103 => (102992909517680861732265075996765024270971407688371076366 : ℝ)
  | _ => (1440833151327847881017788395588881315573543288437995470848 : ℝ)

def LevelOK (j : Nat) : Prop :=
  zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
      (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
      512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1))))) ≤ Ujt j ∧ 1 ≤ Ujt j

set_option maxRecDepth 20000 in
theorem lvl_0 : LevelOK 0 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_1 : LevelOK 1 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_2 : LevelOK 2 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_3 : LevelOK 3 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_4 : LevelOK 4 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_5 : LevelOK 5 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_6 : LevelOK 6 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_7 : LevelOK 7 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_8 : LevelOK 8 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_9 : LevelOK 9 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_10 : LevelOK 10 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_11 : LevelOK 11 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_12 : LevelOK 12 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_13 : LevelOK 13 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_14 : LevelOK 14 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_15 : LevelOK 15 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_16 : LevelOK 16 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_17 : LevelOK 17 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_18 : LevelOK 18 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_19 : LevelOK 19 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_20 : LevelOK 20 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_21 : LevelOK 21 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_22 : LevelOK 22 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_23 : LevelOK 23 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_24 : LevelOK 24 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_25 : LevelOK 25 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_26 : LevelOK 26 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_27 : LevelOK 27 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_28 : LevelOK 28 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_29 : LevelOK 29 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_30 : LevelOK 30 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_31 : LevelOK 31 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_32 : LevelOK 32 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_33 : LevelOK 33 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_34 : LevelOK 34 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_35 : LevelOK 35 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_36 : LevelOK 36 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_37 : LevelOK 37 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_38 : LevelOK 38 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_39 : LevelOK 39 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_40 : LevelOK 40 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_41 : LevelOK 41 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_42 : LevelOK 42 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_43 : LevelOK 43 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_44 : LevelOK 44 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_45 : LevelOK 45 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_46 : LevelOK 46 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_47 : LevelOK 47 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_48 : LevelOK 48 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_49 : LevelOK 49 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_50 : LevelOK 50 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_51 : LevelOK 51 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_52 : LevelOK 52 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_53 : LevelOK 53 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_54 : LevelOK 54 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_55 : LevelOK 55 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_56 : LevelOK 56 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_57 : LevelOK 57 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_58 : LevelOK 58 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_59 : LevelOK 59 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_60 : LevelOK 60 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_61 : LevelOK 61 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_62 : LevelOK 62 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_63 : LevelOK 63 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_64 : LevelOK 64 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_65 : LevelOK 65 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_66 : LevelOK 66 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_67 : LevelOK 67 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_68 : LevelOK 68 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_69 : LevelOK 69 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_70 : LevelOK 70 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_71 : LevelOK 71 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_72 : LevelOK 72 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_73 : LevelOK 73 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_74 : LevelOK 74 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_75 : LevelOK 75 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_76 : LevelOK 76 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_77 : LevelOK 77 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_78 : LevelOK 78 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_79 : LevelOK 79 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_80 : LevelOK 80 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_81 : LevelOK 81 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_82 : LevelOK 82 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_83 : LevelOK 83 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_84 : LevelOK 84 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_85 : LevelOK 85 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_86 : LevelOK 86 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_87 : LevelOK 87 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_88 : LevelOK 88 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_89 : LevelOK 89 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_90 : LevelOK 90 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_91 : LevelOK 91 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_92 : LevelOK 92 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_93 : LevelOK 93 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_94 : LevelOK 94 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_95 : LevelOK 95 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_96 : LevelOK 96 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_97 : LevelOK 97 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_98 : LevelOK 98 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_99 : LevelOK 99 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_100 : LevelOK 100 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_101 : LevelOK 101 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_102 : LevelOK 102 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num
theorem lvl_103 : LevelOK 103 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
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
  | 80, _ => lvl_80
  | 81, _ => lvl_81
  | 82, _ => lvl_82
  | 83, _ => lvl_83
  | 84, _ => lvl_84
  | 85, _ => lvl_85
  | 86, _ => lvl_86
  | 87, _ => lvl_87
  | 88, _ => lvl_88
  | 89, _ => lvl_89
  | 90, _ => lvl_90
  | 91, _ => lvl_91
  | 92, _ => lvl_92
  | 93, _ => lvl_93
  | 94, _ => lvl_94
  | 95, _ => lvl_95
  | 96, _ => lvl_96
  | 97, _ => lvl_97
  | 98, _ => lvl_98
  | 99, _ => lvl_99
  | 100, _ => lvl_100
  | 101, _ => lvl_101
  | 102, _ => lvl_102
  | 103, _ => lvl_103
  | _ + 104, h => absurd h (by unfold JJ; omega)

theorem Ujt_JJ : Ujt JJ = (1440833151327847881017788395588881315573543288437995470848 : ℝ) := rfl

theorem fin_pot_le : zrR * Ujt 0 ≤ 65536 := by
  unfold zrR Ujt; norm_num

end ShrincsGolfCandidate.Bgs4.Budgets
