import ShrincsGolfCandidate.Bgs4.CarryBudgetsNum

/-!
# `S = 2,892 B` SIGN budget: the contracting-regime potential table

`Ujt j` (`j ≤ JJ = 24`) bounds the remaining sign moment of the memoized trial loop after `j` path rejections;
`LevelOK j` is the per-trial inequality of the contracting regime, checked exactly in `ℝ` for every `j < JJ`.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryBudgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Budgets

/-- Number of contracting levels. -/
def JJ : Nat := 24

/-- `1 - p_acc` (`failMass decodeHMsg`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

/-- Potential table. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((331610479963019 : ℝ) / 17179869184)
  | 1 => ((332823305014865 : ℝ) / 17179869184)
  | 2 => ((334045654485133 : ℝ) / 17179869184)
  | 3 => ((167874838222463 : ℝ) / 8589934592)
  | 4 => ((305926722978261 : ℝ) / 8589934592)
  | 5 => ((65036970458704899 : ℝ) / 8589934592)
  | 6 => ((51361356888418154345 : ℝ) / 17179869184)
  | 7 => ((2189440372762071316755 : ℝ) / 2147483648)
  | 8 => ((2621014783411402980129741 : ℝ) / 8589934592)
  | 9 => ((1396705674546510625539340655 : ℝ) / 17179869184)
  | 10 => ((20945550661098437261097904745 : ℝ) / 1073741824)
  | 11 => ((36546375555689813769275793271697 : ℝ) / 8589934592)
  | 12 => ((7301823939012548321029484921040809 : ℝ) / 8589934592)
  | 13 => ((2690397591038666438613072503132375917 : ℝ) / 17179869184)
  | 14 => ((459591299971959554782175611166079749771 : ℝ) / 17179869184)
  | 15 => ((73152847828448614405233332182283652846403 : ℝ) / 17179869184)
  | 16 => ((10895133249960604321845212619867169495131063 : ℝ) / 17179869184)
  | 17 => ((23813036548385765081989830887508821242523571 : ℝ) / 268435456)
  | 18 => ((12555526491809969770363742076098188260182796737 : ℝ) / 1073741824)
  | 19 => ((25026323878997931387534125159041503991138437780581 : ℝ) / 17179869184)
  | 20 => ((1477220571053121457713821286162279239238725798312313 : ℝ) / 8589934592)
  | 21 => ((82827145699665617276020831192108571768347137356850617 : ℝ) / 4294967296)
  | 22 => ((35368453848507242440465692171400331889187456884708021927 : ℝ) / 17179869184)
  | 23 => ((3601547357676909288250405788362083392177338620204889146643 : ℝ) / 17179869184)
  | _ => (20399651271846284579966081361341633984318597496832 : ℝ)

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

theorem Ujt_JJ : Ujt JJ = (20399651271846284579966081361341633984318597496832 : ℝ) := rfl

end ShrincsGolfCandidate.Bgs4.CarryBudgets
