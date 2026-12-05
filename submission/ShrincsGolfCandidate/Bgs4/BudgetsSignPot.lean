import ShrincsGolfCandidate.Bgs4.BudgetsSignNum

/-!
The potential bounds each remaining signing loop by the number of counted path rejections.
After the cap is reached the loop halts, so the final continuation has moment one.
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook

/-- `1 - p_acc` (`failMass (decodeHMsgTarget ...)`). -/
noncomputable def fmMsgR : ℝ := ((2 ^ 205 - HMSG_PASS : Nat) : ℝ) / 2 ^ 205

/-- Uniform weight of one position (`posWeight`). -/
noncomputable def pwR : ℝ := ((HMSG_MULT * (2 ^ 51 * BGS_NP ^ 8) : Nat) : ℝ) / 2 ^ 256

/-- Upper bounds for the remaining signing moment, rounded upward. -/
noncomputable def Ujt : Nat → ℝ
  | 0 => ((5090783645242671 : ℝ) / 250000000000)
  | 1 => ((4087929881438131 : ℝ) / 200000000000)
  | 2 => ((20516741419923051 : ℝ) / 1000000000000)
  | 3 => ((20594417175111373 : ℝ) / 1000000000000)
  | 4 => ((826907333134693 : ℝ) / 40000000000)
  | 5 => ((20751546636872147 : ℝ) / 1000000000000)
  | 6 => ((20831013961321643 : ℝ) / 1000000000000)
  | 7 => ((10455546133958039 : ℝ) / 500000000000)
  | 8 => ((20991788630396153 : ℝ) / 1000000000000)
  | 9 => ((263413877901579 : ℝ) / 12500000000)
  | 10 => ((2115506436822671 : ℝ) / 100000000000)
  | 11 => ((4247531689551003 : ℝ) / 200000000000)
  | 12 => ((21320899995939687 : ℝ) / 1000000000000)
  | 13 => ((10702398328232937 : ℝ) / 500000000000)
  | 14 => ((21489356193815551 : ℝ) / 1000000000000)
  | 15 => ((10787293247831671 : ℝ) / 500000000000)
  | 16 => ((10830247787664799 : ℝ) / 500000000000)
  | 17 => ((21747091574292327 : ℝ) / 1000000000000)
  | 18 => ((1364648922797477 : ℝ) / 62500000000)
  | 19 => ((10961188776152181 : ℝ) / 500000000000)
  | 20 => ((11005542239281369 : ℝ) / 500000000000)
  | 21 => ((4420102444799751 : ℝ) / 200000000000)
  | 22 => ((22190669610732803 : ℝ) / 1000000000000)
  | 23 => ((22281565604963049 : ℝ) / 1000000000000)
  | 24 => ((11186604627057507 : ℝ) / 500000000000)
  | 25 => ((5616400180343263 : ℝ) / 250000000000)
  | 26 => ((22557516372499683 : ℝ) / 1000000000000)
  | 27 => ((22482882085320037 : ℝ) / 1000000000000)
  | _ => 1

def LevelOK (j : Nat) : Prop :=
  zrR * (fmMsgR * Ujt j + pwR * (2 ^ 28 * (j : ℝ) * Ujt j +
      (POS_LIMIT : ℝ) * (zFr * (a0R + b0R * Ujt (j + 1))) +
      512 * (j : ℝ) * (zFr * (a2R + b2R * Ujt (j + 1))))) ≤ Ujt j ∧ 1 ≤ Ujt j

set_option maxRecDepth 20000 in
theorem levelOK_all (j : Nat) (hj : j ≤ Scheme.REJ_CAP) : LevelOK j := by
  unfold Scheme.REJ_CAP at hj
  interval_cases j <;> norm_num [LevelOK, Ujt, fmMsgR, pwR, zrR, zFr, a0R, b0R, a2R, b2R,
    HMSG_PASS, HMSG_MULT, T_GATE, HT_INST, BGS_Q4, BGS_NP, POS_LIMIT]

end ShrincsGolfCandidate.Bgs4.Budgets
