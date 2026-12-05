import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,882 B` SIGN budget: the contracting-regime potential table (generated)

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
  | 0 => ((134811357773117 : ℝ) / 2147483648)
  | 1 => ((270610592276831 : ℝ) / 4294967296)
  | 2 => ((271605732437903 : ℝ) / 4294967296)
  | 3 => ((272608216452215 : ℝ) / 4294967296)
  | 4 => ((17101132870907 : ℝ) / 268435456)
  | 5 => ((137317771856847 : ℝ) / 2147483648)
  | 6 => ((34457569231935 : ℝ) / 536870912)
  | 7 => ((69173310421397 : ℝ) / 1073741824)
  | 8 => ((277733693813437 : ℝ) / 4294967296)
  | 9 => ((139390999078193 : ℝ) / 2147483648)
  | 10 => ((279838243964519 : ℝ) / 4294967296)
  | 11 => ((280902521846009 : ℝ) / 4294967296)
  | 12 => ((281974923793049 : ℝ) / 4294967296)
  | 13 => ((283055543208389 : ℝ) / 4294967296)
  | 14 => ((284144474932485 : ℝ) / 4294967296)
  | 15 => ((142620907635635 : ℝ) / 2147483648)
  | 16 => ((286347662024585 : ℝ) / 4294967296)
  | 17 => ((71865528628815 : ℝ) / 1073741824)
  | 18 => ((36073159202361 : ℝ) / 536870912)
  | 19 => ((289717241794297 : ℝ) / 4294967296)
  | 20 => ((72714530778685 : ℝ) / 1073741824)
  | 21 => ((292008023299865 : ℝ) / 4294967296)
  | 22 => ((73291762438665 : ℝ) / 1073741824)
  | 23 => ((147167656314091 : ℝ) / 2147483648)
  | 24 => ((295513085610981 : ℝ) / 4294967296)
  | 25 => ((296724943859509 : ℝ) / 4294967296)
  | 26 => ((150747646141027 : ℝ) / 2147483648)
  | 27 => ((398707785656049 : ℝ) / 2147483648)
  | 28 => ((66649988008195155 : ℝ) / 4294967296)
  | 29 => ((4252639478344268091 : ℝ) / 2147483648)
  | 30 => ((525365222004234411727 : ℝ) / 2147483648)
  | 31 => (29159996986800 : ℝ)
  | 32 => (3356661695983243 : ℝ)
  | 33 => (373500671872761234 : ℝ)
  | 34 => (40208223566508675759 : ℝ)
  | 35 => (4191140955488260444485 : ℝ)
  | 36 => (423328744977104682897607 : ℝ)
  | 37 => (41463620933704153660075995 : ℝ)
  | 38 => (3940938008810085530979614339 : ℝ)
  | 39 => (363712472380917293467226811019 : ℝ)
  | 40 => (32614582610304204741491491020311 : ℝ)
  | 41 => (2843255575917458809967999195874711 : ℝ)
  | 42 => (241108958492530596391252993374772662 : ℝ)
  | 43 => (19899193930349884861099206701718424221 : ℝ)
  | 44 => (1599200070999025048949094668246399159618 : ℝ)
  | 45 => (125206152177176611120719572483036335479765 : ℝ)
  | 46 => (9554434847343202664121847119021108072420658 : ℝ)
  | 47 => (710939838659009836313072318870323903919132478 : ℝ)
  | 48 => (51605138073771134781934602565539341411563942000 : ℝ)
  | 49 => (3655621304440099886279582676435778751666499912545 : ℝ)
  | _ => (252816947295162909491140543484405770478294205988864 : ℝ)

/-- Contracting-regime per-trial inequality at level `j`. -/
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
