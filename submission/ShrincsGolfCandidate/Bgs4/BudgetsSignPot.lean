import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,880 B` SIGN budget (gate carry): the contracting-regime potential table (generated)

`Ujt j` (`j ≤ JJ = 50`) bounds the remaining sign moment of the memoized trial loop after `j` path rejections;
`LevelOK j` is the per-trial inequality of the contracting regime checked exactly in `ℝ` for every `j < JJ`.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- Number of contracting levels. -/
def JJ : Nat := 50

/-- `1 - p_acc` (`failMass decodeHMsg`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 207 - HMSG_PASS : Nat) : ℝ) / 2 ^ 207

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 49 * BGS_NP ^ 9) : Nat) : ℝ) / 2 ^ 256

/-- Potential table. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((10577475061779 : ℝ) / 536870912)
  | 1 => ((21232460221035 : ℝ) / 1073741824)
  | 2 => ((10655270108373 : ℝ) / 536870912)
  | 3 => ((10694598210383 : ℝ) / 536870912)
  | 4 => ((85873740946777 : ℝ) / 4294967296)
  | 5 => ((86193052653579 : ℝ) / 4294967296)
  | 6 => ((43257373593547 : ℝ) / 2147483648)
  | 7 => ((86838851326389 : ℝ) / 4294967296)
  | 8 => ((43582696126709 : ℝ) / 2147483648)
  | 9 => ((43747198780311 : ℝ) / 2147483648)
  | 10 => ((87825895258715 : ℝ) / 4294967296)
  | 11 => ((88159913784637 : ℝ) / 4294967296)
  | 12 => ((88496482009701 : ℝ) / 4294967296)
  | 13 => ((88835629247911 : ℝ) / 4294967296)
  | 14 => ((22294346316123 : ℝ) / 1073741824)
  | 15 => ((89521780284601 : ℝ) / 4294967296)
  | 16 => ((89868845002249 : ℝ) / 4294967296)
  | 17 => ((90218610589433 : ℝ) / 4294967296)
  | 18 => ((22642777176369 : ℝ) / 1073741824)
  | 19 => ((45463185753295 : ℝ) / 2147483648)
  | 20 => ((91284431655669 : ℝ) / 4294967296)
  | 21 => ((11455665291543 : ℝ) / 536870912)
  | 22 => ((11501134656187 : ℝ) / 536870912)
  | 23 => ((92375731689017 : ℝ) / 4294967296)
  | 24 => ((23186370818929 : ℝ) / 1073741824)
  | 25 => ((93142829878779 : ℝ) / 4294967296)
  | 26 => ((24273024509209 : ℝ) / 1073741824)
  | 27 => ((592184671355791 : ℝ) / 4294967296)
  | 28 => (15470182 : ℝ)
  | 29 => (1980241400 : ℝ)
  | 30 => (244642197214 : ℝ)
  | 31 => (29159996938229 : ℝ)
  | 32 => (3356661695934472 : ℝ)
  | 33 => (373500671872712260 : ℝ)
  | 34 => (40208223566508626581 : ℝ)
  | 35 => (4191140955488260395102 : ℝ)
  | 36 => (423328744977104682848016 : ℝ)
  | 37 => (41463620933704153660026195 : ℝ)
  | 38 => (3940938008810085530979564327 : ℝ)
  | 39 => (363712472380917293467226760795 : ℝ)
  | 40 => (32614582610304204741491490969872 : ℝ)
  | 41 => (2843255575917458809967999195824055 : ℝ)
  | 42 => (241108958492530596391252993374721787 : ℝ)
  | 43 => (19899193930349884861099206701718373127 : ℝ)
  | 44 => (1599200070999025048949094668246399108302 : ℝ)
  | 45 => (125206152177176611120719572483036335428224 : ℝ)
  | 46 => (9554434847343202664121847119021108072368891 : ℝ)
  | 47 => (710939838659009836313072318870323903919080483 : ℝ)
  | 48 => (51605138073771134781934602565539341411563889785 : ℝ)
  | 49 => (3655621304440099886279582676435778751666499860849 : ℝ)
  | _ => (252816947295162909491140543484405770478294205988864 : ℝ)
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

set_option maxRecDepth 20000 in
theorem lvl_1 : LevelOK 1 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_2 : LevelOK 2 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_3 : LevelOK 3 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_4 : LevelOK 4 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_5 : LevelOK 5 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_6 : LevelOK 6 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_7 : LevelOK 7 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_8 : LevelOK 8 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_9 : LevelOK 9 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_10 : LevelOK 10 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_11 : LevelOK 11 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_12 : LevelOK 12 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_13 : LevelOK 13 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_14 : LevelOK 14 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_15 : LevelOK 15 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_16 : LevelOK 16 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_17 : LevelOK 17 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_18 : LevelOK 18 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_19 : LevelOK 19 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_20 : LevelOK 20 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_21 : LevelOK 21 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_22 : LevelOK 22 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_23 : LevelOK 23 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_24 : LevelOK 24 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_25 : LevelOK 25 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_26 : LevelOK 26 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_27 : LevelOK 27 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_28 : LevelOK 28 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_29 : LevelOK 29 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_30 : LevelOK 30 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_31 : LevelOK 31 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_32 : LevelOK 32 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_33 : LevelOK 33 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_34 : LevelOK 34 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_35 : LevelOK 35 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_36 : LevelOK 36 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_37 : LevelOK 37 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_38 : LevelOK 38 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_39 : LevelOK 39 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_40 : LevelOK 40 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_41 : LevelOK 41 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_42 : LevelOK 42 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_43 : LevelOK 43 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_44 : LevelOK 44 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_45 : LevelOK 45 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_46 : LevelOK 46 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_47 : LevelOK 47 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_48 : LevelOK 48 := by
  unfold LevelOK
  simp only [Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R, HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q5, BGS_Q4,
    BGS_NP, POS_LIMIT]
  norm_num

set_option maxRecDepth 20000 in
theorem lvl_49 : LevelOK 49 := by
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
  | n + 50, h => absurd h (by unfold JJ; omega)

theorem Ujt_JJ : Ujt JJ = (252816947295162909491140543484405770478294205988864 : ℝ) := rfl

end ShrincsGolfCandidate.Bgs4.Budgets
