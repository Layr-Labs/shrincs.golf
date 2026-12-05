import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
# `S = 2,892 B` SIGN budget: the contracting-regime potential table

`Ujt j` (`j ≤ JJ = 24`) bounds the remaining sign moment of the memoized trial loop after `j` path rejections;
`LevelOK j` is the per-trial inequality of the contracting regime, checked exactly in `ℝ` for every `j < JJ`.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- Number of contracting levels. -/
def JJ : Nat := 24

/-- `1 - p_acc` (`failMass decodeHMsg`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

/-- Potential table. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((127000112026171 : ℝ) / 2147483648)
  | 1 => ((254892863174367 : ℝ) / 4294967296)
  | 2 => ((63947948942417 : ℝ) / 1073741824)
  | 3 => ((256697101194743 : ℝ) / 4294967296)
  | 4 => ((128809812794127 : ℝ) / 2147483648)
  | 5 => ((133069757787739 : ℝ) / 2147483648)
  | 6 => ((4677834060043 : ℝ) / 4194304)
  | 7 => ((35614865268409 : ℝ) / 65536)
  | 8 => ((31555113781627 : ℝ) / 128)
  | 9 => (99857897534824 : ℝ)
  | 10 => (36509635245202816 : ℝ)
  | 11 => (12156674496108101632 : ℝ)
  | 12 => (3713989577109340684288 : ℝ)
  | 13 => (1047673037541894430654464 : ℝ)
  | 14 => (274359853050688111955148800 : ℝ)
  | 15 => (67013627849612914578052612096 : ℝ)
  | 16 => (15329832061056675783220414906368 : ℝ)
  | 17 => (3296232174671178083269062466469888 : ℝ)
  | 18 => (668350097753399837379600693317337088 : ℝ)
  | 19 => (128158818172729520855437741726292246528 : ℝ)
  | 20 => (23301205678337959403246135272695062855680 : ℝ)
  | 21 => (4026367716234055088943231480354885651660800 : ℝ)
  | 22 => (662644333166009512895216010635801298219302912 : ℝ)
  | 23 => (104070018842224035993325662454864201173180612608 : ℝ)
  | _ => (15625150927821672287855850222040710379334214352896 : ℝ)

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

theorem Ujt_JJ : Ujt JJ = (15625150927821672287855850222040710379334214352896 : ℝ) := rfl

end ShrincsGolfCandidate.Bgs4.Budgets
