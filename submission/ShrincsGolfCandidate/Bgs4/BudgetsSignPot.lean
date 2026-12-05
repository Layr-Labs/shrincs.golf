import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,883 B` SIGN budget: the contracting-regime potential table (`9L5`, `K = 2300`, `JJ = 104`)
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

def JJ : Nat := 104
def OM_INT : Nat := 48315
def KPOW : Nat := 176
noncomputable def kappaR : ℝ := (6473 : ℝ) / 1000000000000

noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

noncomputable def Ujt : Nat → ℝ
  | 0 => ((4268586357 : ℝ) / 65536)
  | 1 => ((133887773 : ℝ) / 2048)
  | 2 => ((537543597 : ℝ) / 8192)
  | 3 => ((4316407795 : ℝ) / 65536)
  | 4 => ((4332587167 : ℝ) / 65536)
  | 5 => (66359 : ℝ)
  | 6 => (66610 : ℝ)
  | 7 => (66862 : ℝ)
  | 8 => (67117 : ℝ)
  | 9 => (67373 : ℝ)
  | 10 => (67632 : ℝ)
  | 11 => (67892 : ℝ)
  | 12 => (68154 : ℝ)
  | 13 => (68419 : ℝ)
  | 14 => (68685 : ℝ)
  | 15 => (68954 : ℝ)
  | 16 => (69224 : ℝ)
  | 17 => (69497 : ℝ)
  | 18 => (69772 : ℝ)
  | 19 => (70049 : ℝ)
  | 20 => (70328 : ℝ)
  | 21 => (70610 : ℝ)
  | 22 => (70894 : ℝ)
  | 23 => (71180 : ℝ)
  | 24 => (71468 : ℝ)
  | 25 => (71759 : ℝ)
  | 26 => (72052 : ℝ)
  | 27 => (72347 : ℝ)
  | 28 => (72645 : ℝ)
  | 29 => (72946 : ℝ)
  | 30 => (73249 : ℝ)
  | 31 => (73554 : ℝ)
  | 32 => (73862 : ℝ)
  | 33 => (74173 : ℝ)
  | 34 => (74486 : ℝ)
  | 35 => (74802 : ℝ)
  | 36 => (75120 : ℝ)
  | 37 => (75442 : ℝ)
  | 38 => (75766 : ℝ)
  | 39 => (76092 : ℝ)
  | 40 => (76422 : ℝ)
  | 41 => (76755 : ℝ)
  | 42 => (77090 : ℝ)
  | 43 => (77428 : ℝ)
  | 44 => (77770 : ℝ)
  | 45 => (78114 : ℝ)
  | 46 => (78462 : ℝ)
  | 47 => (78812 : ℝ)
  | 48 => (79166 : ℝ)
  | 49 => (79523 : ℝ)
  | 50 => (79883 : ℝ)
  | 51 => (80246 : ℝ)
  | 52 => (80613 : ℝ)
  | 53 => (80983 : ℝ)
  | 54 => (81357 : ℝ)
  | 55 => (81734 : ℝ)
  | 56 => (82114 : ℝ)
  | 57 => (82498 : ℝ)
  | 58 => (82886 : ℝ)
  | 59 => (83277 : ℝ)
  | 60 => (83677 : ℝ)
  | 61 => (84228 : ℝ)
  | 62 => (88902 : ℝ)
  | 63 => (207384 : ℝ)
  | 64 => (3407540 : ℝ)
  | 65 => (88438842 : ℝ)
  | 66 => (2304798556 : ℝ)
  | 67 => (58980654621 : ℝ)
  | 68 => (1481112074262 : ℝ)
  | 69 => (36503962078891 : ℝ)
  | 70 => (883179409353857 : ℝ)
  | 71 => (20979527941101535 : ℝ)
  | 72 => (489394199275745852 : ℝ)
  | 73 => (11212805799511568170 : ℝ)
  | 74 => (252368920978812144255 : ℝ)
  | 75 => (5580781127616754908605 : ℝ)
  | 76 => (121272116714617992600989 : ℝ)
  | 77 => (2590007322998688317445246 : ℝ)
  | 78 => (54372625802690451124425902 : ℝ)
  | 79 => (1122179124948049757783645241 : ℝ)
  | 80 => (22772360498292268042154538928 : ℝ)
  | 81 => (454441021194109298827986463675 : ℝ)
  | 82 => (8919253532202732790505887091150 : ℝ)
  | 83 => (172193683181174742341658854086936 : ℝ)
  | 84 => (3270380232697082098524493026903723 : ℝ)
  | 85 => (61111739914280457974756825049989549 : ℝ)
  | 86 => (1123693688427909667887151931519281972 : ℝ)
  | 87 => (20333783326355590677350394978933983735 : ℝ)
  | 88 => (362146294480785660678880087913339755811 : ℝ)
  | 89 => (6348816568064334824185867148820377815655 : ℝ)
  | 90 => (109569665907741785595997865499325078975714 : ℝ)
  | 91 => (1861750053259424839254700397153354321613016 : ℝ)
  | 92 => (31147937617016703005252041772933890824722045 : ℝ)
  | 93 => (513164129379708471071403220895670500006728807 : ℝ)
  | 94 => (8326133512756390706069853535574081944656778987 : ℝ)
  | 95 => (133054755110782430570648594415965100516746289088 : ℝ)
  | 96 => (2094383129936091222629512851865139173390604557182 : ℝ)
  | 97 => (32475678479833217569662586475401334309605555166405 : ℝ)
  | 98 => (496104678044702245612067175382582031568587867653206 : ℝ)
  | 99 => (7466842478001021789542840445393129153777874968456729 : ℝ)
  | 100 => (110734723985378987431207035802873974221094817869541529 : ℝ)
  | 101 => (1618256859863715229569697188561815723785112929775227781 : ℝ)
  | 102 => (23305614032874779928222725453694312553608572975383801355 : ℝ)
  | 103 => (330791891467245544915977223429603875708298346829845683885 : ℝ)
  | _ => (4627657628558463761973971038547949262908711293018796195840 : ℝ)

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

theorem Ujt_JJ : Ujt JJ = (4627657628558463761973971038547949262908711293018796195840 : ℝ) := rfl

theorem fin_pot_le : zrR * Ujt 0 ≤ 65536 := by
  unfold zrR Ujt; norm_num

end ShrincsGolfCandidate.Bgs4.Budgets
