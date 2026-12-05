import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,887 B` SIGN budget: the contracting-regime potential table

`Ujt j` (`j ≤ JJ = 24`) bounds the remaining sign moment of the memoized trial loop after `j` path rejections;
`LevelOK j` is the per-trial inequality of the contracting regime, checked exactly in `ℝ` for every `j < JJ`.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- Number of contracting levels. -/
def JJ : Nat := 24

/-- `1 - p_acc` (`failMass (decodeHMsgTarget ...)`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

/-- Potential table. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((21748635782641 : ℝ) / 1073741824)
  | 1 => ((21830461137973 : ℝ) / 1073741824)
  | 2 => ((10957038523433 : ℝ) / 536870912)
  | 3 => ((5545527369325 : ℝ) / 268435456)
  | 4 => ((12773848535441 : ℝ) / 268435456)
  | 5 => ((2259624082029749 : ℝ) / 536870912)
  | 6 => ((10829434098631267 : ℝ) / 16777216)
  | 7 => (98912617001 : ℝ)
  | 8 => (15071811191622 : ℝ)
  | 9 => (2283540244300116 : ℝ)
  | 10 => (344014254678142020 : ℝ)
  | 11 => (51530440697244240708 : ℝ)
  | 12 => (7674780713523920624341 : ℝ)
  | 13 => (1136521852984137049099373 : ℝ)
  | 14 => (167337871940365663215018793 : ℝ)
  | 15 => (24496848203418484727652696759 : ℝ)
  | 16 => (3565500684307732443822095380855 : ℝ)
  | 17 => (515964650302979406055695506091294 : ℝ)
  | 18 => (74234056400804226761575035610330929 : ℝ)
  | 19 => (10618542424387020565692969645745103806 : ℝ)
  | 20 => (1510079042914061210404317016304678366545 : ℝ)
  | 21 => (213502047299029078456662315559740911958346 : ℝ)
  | 22 => (30010032497785712849003605866191038180427851 : ℝ)
  | 23 => (4193603374222625179337071129832939807807047528 : ℝ)
  | _ => (582584667566413998949479104154665795982232387584 : ℝ)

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
  | n + 24, h => absurd h (by unfold JJ; omega)

theorem Ujt_JJ : Ujt JJ = (582584667566413998949479104154665795982232387584 : ℝ) := rfl

end ShrincsGolfCandidate.Bgs4.Budgets
