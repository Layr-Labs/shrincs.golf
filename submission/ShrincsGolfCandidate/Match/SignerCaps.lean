import ShrincsGolfCandidate.Match.SignerRand
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.SkelScheme

/-!
# The trees of the entry (`SignerCaps.lean`)

The seven shapes use the quarter-nonce caps. Each join is checked separately.
Only the top HT search uses batch recovery. The other six error bounds are
for the list model, before charging lazy twins and refused words.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp errF pT pE pr_nonneg pr_le_one Num.check_sound)
open ShrincsGolfCandidate.Match.Caps
open scoped ENNReal

/-! ### Certificates -/

/-- `jt_le` for lists up to 16,000. -/
theorem jt_big (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 176) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10))
    (h2 : pT (Fin (2 ^ b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a1 : (1 : ℝ) / 2 ^ 126 * pE b m n ≤ 1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10)) := mul_le_mul_of_nonneg_left ((pE_le b m n).trans h2) (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (176 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (176 + 10) ≤ 1 / 2 ^ (e + 10) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

/-- `jt_big` for a search that may fail more often: no second certificate. -/
theorem jt_small (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 80) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have p1 : pE b m n ≤ 1 := (pE_le b m n).trans (by unfold pT; exact pr_le_one _)
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * 1) := by gcongr
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * 1) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (80 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (80 + 10) ≤ 1 / 2 ^ (e + 10) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

section certs
set_option maxRecDepth 100000

section
set_option maxHeartbeats 2000000
open ShrincsGolfCandidate.Match.Num

-- Carry the index, weight, exponential argument and partial sum.  The last
-- (doubled) term is still handled by phiU, even at an exact block boundary.
set_option quotPrecheck false in
local notation "capStep" m:max z:max g:max =>
  (fun r : ℕ × ℕ × ℕ × ℕ =>
    (r.1 + 1, r.2.1 * m / (Match.Num.D * (r.1 + 1)) + 1, r.2.2.1 * z / Match.Num.D + 1,
      r.2.2.2 + (r.2.1 * expU r.2.2.1 g 0 S / S + 1)))

private theorem phiBlock (m z g d f : ℕ) (r : ℕ × ℕ × ℕ × ℕ) :
    r.2.2.2 + phiU m z g (f + d) r.1 r.2.1 r.2.2.1 =
      let s := (capStep m z g)^[d] r
      s.2.2.2 + phiU m z g f s.1 s.2.1 s.2.2.1 := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, phiU, ← Nat.add_assoc]
    exact ih ((capStep m z g) r)

private theorem checkBlocks (b n T m z g e count rest : ℕ)
    (rs : List (ℕ × ℕ × ℕ × ℕ))
    (hg : g = rest + 24 * count)
    (init : rs.getD 0 default = (0, S, S * m / Match.Num.D + 1, 0))
    (steps : ∀ i < count, (capStep m z g)^[24] (rs.getD i default) = rs.getD (i+1) default)
    (last :
      let r := rs.getD count default
      let p := r.2.2.2 + phiU m z g rest r.1 r.2.1 r.2.2.1
      let L := exL (2 ^ b * m) n 0 S
      (Nat.ble (powU b p * S * Match.Num.D ^ T * 2 ^ (e + 10)) (1023 * z ^ T * (L * L)) &&
        Nat.ble 1 L && Nat.ble 1 z && Nat.ble z Match.Num.D && Nat.ble (2 * m) ((g + 1) * Match.Num.D)) = true) :
    check b n T m z g e = true := by
  have unwind (i : ℕ) (hi : i ≤ count) (f : ℕ) :
      phiU m z g (f + 24 * i) 0 S (S * m / Match.Num.D + 1) =
        let r := rs.getD i default
        r.2.2.2 + phiU m z g f r.1 r.2.1 r.2.2.1 := by
    induction i generalizing f with
    | zero => simp only [init, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    | succ i ih =>
      rw [show f + 24 * (i+1) = f + 24 + 24 * i by omega, ih (by omega)]
      exact (phiBlock m z g 24 f (rs.getD i default)).trans (by rw [steps i hi])
  have hp := unwind count le_rfl rest
  rw [← hg] at hp
  unfold check
  rw [hp]
  exact last

-- The generated checkpoints are witnesses only. The kernel checks the initial
-- state, every 24-step transition and the final inequality independently.
private theorem s1_blocks : check 6 8758 1184950 1148854 4074 621 53 = true := by
  refine checkBlocks _ _ _ _ _ _ _ 25 21 (by run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `caps fun _ _ =>
      pure (Lean.toExpr ((List.range 25).scanl
        (fun r _ => (capStep 1148854 4074 621)^[24] r) (0, S, S * 1148854 / Match.Num.D + 1, 0)))) rfl
      (by decide +kernel) ?_ (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

private theorem s2_blocks : check 6 9148 1293502 1197327 4075 645 52 = true := by
  refine checkBlocks _ _ _ _ _ _ _ 26 21 (by run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `caps fun _ _ =>
      pure (Lean.toExpr ((List.range 26).scanl
        (fun r _ => (capStep 1197327 4075 645)^[24] r) (0, S, S * 1197327 / Match.Num.D + 1, 0)))) rfl
      (by decide +kernel) ?_ (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

private theorem s0_blocks : check 6 8735 1179379 1134589 4075 614 49 = true := by
  refine checkBlocks _ _ _ _ _ _ _ 25 14 (by run_tac
    Lean.Elab.Tactic.closeMainGoalUsing `caps fun _ _ =>
      pure (Lean.toExpr ((List.range 25).scanl
        (fun r _ => (capStep 1134589 4075 614)^[24] r) (0, S, S * 1134589 / Match.Num.D + 1, 0)))) rfl
      (by decide +kernel) ?_ (by decide +kernel)
  intro i hi
  interval_cases i <;> decide +kernel

end

theorem s0_6_8735_1179380 : jt (1 / 2 ^ 126) 6 8735 1179380 ≤ 1 / 2 ^ 49 :=
  jt_small 6 8735 1179380 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8735 1179379 1134589 4075 614 49 s0_blocks)
theorem s0_9_2222_8735 : jt (1 / 2 ^ 126) 9 2222 8735 ≤ 1 / 2 ^ 49 :=
  jt_small 9 2222 8735 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2222 8734 25231 3762 73 49 (by decide +kernel))
theorem s0_8_833_2222 : jt (1 / 2 ^ 126) 8 833 2222 ≤ 1 / 2 ^ 49 :=
  jt_small 8 833 2222 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 833 2221 20935 3511 71 49 (by decide +kernel))
theorem s0_7_385_833 : jt (1 / 2 ^ 126) 7 385 833 ≤ 1 / 2 ^ 49 :=
  jt_small 7 385 833 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 385 832 21609 3282 71 49 (by decide +kernel))
theorem s0_5_147_385 : jt (1 / 2 ^ 126) 5 147 385 ≤ 1 / 2 ^ 49 :=
  jt_small 5 147 385 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 147 384 40231 3284 80 49 (by decide +kernel))
theorem s0_5_105_147 : jt (1 / 2 ^ 126) 5 105 147 ≤ 1 / 2 ^ 49 :=
  jt_small 5 105 147 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 105 146 28110 2891 74 49 (by decide +kernel))
theorem s0_4_71_105 : jt (1 / 2 ^ 126) 4 71 105 ≤ 1 / 2 ^ 49 :=
  jt_small 4 71 105 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 71 104 40252 3005 80 49 (by decide +kernel))
theorem s0_4_64_71 : jt (1 / 2 ^ 126) 4 64 71 ≤ 1 / 2 ^ 49 :=
  jt_small 4 64 71 49 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 64 70 35749 2831 78 49 (by decide +kernel))
theorem s0_0_8_64 : jt (1 / 2 ^ 126) 0 8 64 ≤ 19342813113834066795298817 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 8 64 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_6_8758_1184951 : jt (1 / 2 ^ 126) 6 8758 1184951 ≤ 1 / 2 ^ 53 :=
  jt_small 6 8758 1184951 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8758 1184950 1148854 4074 621 53 s1_blocks)
theorem s1_9_2229_8758 : jt (1 / 2 ^ 126) 9 2229 8758 ≤ 1 / 2 ^ 53 :=
  jt_small 9 2229 8758 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2229 8757 25564 3753 73 53 (by decide +kernel))
theorem s1_8_837_2229 : jt (1 / 2 ^ 126) 8 837 2229 ≤ 1 / 2 ^ 53 :=
  jt_small 8 837 2229 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 837 2228 21285 3498 71 53 (by decide +kernel))
theorem s1_7_388_837 : jt (1 / 2 ^ 126) 7 388 837 ≤ 1 / 2 ^ 53 :=
  jt_small 7 388 837 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 388 836 22047 3269 71 53 (by decide +kernel))
theorem s1_5_149_388 : jt (1 / 2 ^ 126) 5 149 388 ≤ 1 / 2 ^ 53 :=
  jt_small 5 149 388 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 149 387 41161 3280 81 53 (by decide +kernel))
theorem s1_5_107_149 : jt (1 / 2 ^ 126) 5 107 149 ≤ 1 / 2 ^ 53 :=
  jt_small 5 107 149 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 107 148 28944 2889 75 53 (by decide +kernel))
theorem s1_4_73_107 : jt (1 / 2 ^ 126) 4 73 107 ≤ 1 / 2 ^ 53 :=
  jt_small 4 73 107 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 73 106 41590 3012 81 53 (by decide +kernel))
theorem s1_4_66_73 : jt (1 / 2 ^ 126) 4 66 73 ≤ 1 / 2 ^ 53 :=
  jt_small 4 66 73 53 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 66 72 37115 2845 79 53 (by decide +kernel))
theorem s1_0_9_66 : jt (1 / 2 ^ 126) 0 9 66 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 66 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_0_9_73 : jt (1 / 2 ^ 126) 0 9 73 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 73 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_0_3_9 : jt (1 / 2 ^ 126) 0 3 9 ≤ 2720083094132915643088897 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 3 9 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s2_6_9148_1293503 : jt (1 / 2 ^ 126) 6 9148 1293503 ≤ 1 / 2 ^ 52 :=
  jt_small 6 9148 1293503 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 9148 1293502 1197327 4075 645 52 s2_blocks)
theorem s2_9_2275_9148 : jt (1 / 2 ^ 126) 9 2275 9148 ≤ 1 / 2 ^ 52 :=
  jt_small 9 2275 9148 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2275 9147 26029 3762 73 52 (by decide +kernel))
theorem s2_8_844_2275 : jt (1 / 2 ^ 126) 8 844 2275 ≤ 1 / 2 ^ 52 :=
  jt_small 8 844 2275 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 844 2274 21406 3507 71 52 (by decide +kernel))
theorem s2_7_389_844 : jt (1 / 2 ^ 126) 7 389 844 ≤ 1 / 2 ^ 52 :=
  jt_small 7 389 844 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 389 843 22030 3275 71 52 (by decide +kernel))
theorem s2_6_204_389 : jt (1 / 2 ^ 126) 6 204 389 ≤ 1 / 2 ^ 52 :=
  jt_small 6 204 389 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 204 388 25654 3110 73 52 (by decide +kernel))
theorem s2_5_118_204 : jt (1 / 2 ^ 126) 5 118 204 ≤ 1 / 2 ^ 52 :=
  jt_small 5 118 204 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 118 203 32149 3032 76 52 (by decide +kernel))
theorem s2_3_59_118 : jt (1 / 2 ^ 126) 3 59 118 ≤ 1 / 2 ^ 52 :=
  jt_small 3 59 118 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 59 117 67951 3317 94 52 (by decide +kernel))
theorem s2_4_62_59 : jt (1 / 2 ^ 126) 4 62 59 ≤ 1 / 2 ^ 52 :=
  jt_small 4 62 59 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 62 58 34711 2745 77 52 (by decide +kernel))
theorem s2_0_8_62 : jt (1 / 2 ^ 126) 0 8 62 ≤ 19342813113834066795298817 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 8 62 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s3_19_7260_1 : jt (1 / 2 ^ 126) 19 7260 1 ≤ 1 / 2 ^ 143 :=
  jt_big 19 7260 1 143 (by norm_num) (by norm_num) (ckRoot_sound 19 7260 18193065730498303071 143 (by decide +kernel))
    (ckRoot_sound 19 7258 18193135131734957006 100 (by decide +kernel))
theorem s3_8_1501_7260 : jt (1 / 2 ^ 126) 8 1501 7260 ≤ 1 / 2 ^ 143 :=
  jt_big 8 1501 7260 143 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1501 7259 44821 3643 82 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1499 7259 41676 3681 81 100 (by decide +kernel))
theorem s3_7_546_1501 : jt (1 / 2 ^ 126) 7 546 1501 ≤ 1 / 2 ^ 143 :=
  jt_big 7 546 1501 143 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 546 1500 35936 3319 78 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 544 1500 32909 3364 77 100 (by decide +kernel))
theorem s3_5_208_546 : jt (1 / 2 ^ 126) 5 208 546 ≤ 1 / 2 ^ 143 :=
  jt_big 5 208 546 143 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 208 545 61473 3351 91 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 5 206 545 55411 3357 88 100 (by decide +kernel))
theorem s3_5_158_208 : jt (1 / 2 ^ 126) 5 158 208 ≤ 1 / 2 ^ 143 :=
  jt_big 5 158 208 143 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 158 207 45513 3008 83 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 5 156 207 39871 3003 80 100 (by decide +kernel))
theorem s3_4_120_158 : jt (1 / 2 ^ 126) 4 120 158 ≤ 1 / 2 ^ 143 :=
  jt_big 4 120 158 143 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 120 157 68677 3225 94 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 118 157 58924 3185 89 100 (by decide +kernel))
theorem s3_4_114_120 : jt (1 / 2 ^ 126) 4 114 120 ≤ 1 / 2 ^ 143 :=
  jt_big 4 114 120 143 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 114 119 64544 3140 92 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 112 119 54776 3089 87 100 (by decide +kernel))
theorem s3_0_12_114 : jt (1 / 2 ^ 126) 0 12 114 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 12 114 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0_12_120 : jt (1 / 2 ^ 126) 0 12 120 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 12 120 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0_5_12 : jt (1 / 2 ^ 126) 0 5 12 ≤ 1 / 2 ^ 200 :=
  jt_zero _ (by positivity) le_rfl 5 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_6_8758_1184951 : jt (1 / 2 ^ 126) 6 8758 1184951 ≤ 1 / 2 ^ 52 :=
  s1_6_8758_1184951.trans (by norm_num)
theorem s4_9_2228_8758 : jt (1 / 2 ^ 126) 9 2228 8758 ≤ 1 / 2 ^ 52 :=
  jt_small 9 2228 8758 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2228 8757 25490 3756 73 52 (by decide +kernel))
theorem s4_8_836_2228 : jt (1 / 2 ^ 126) 8 836 2228 ≤ 1 / 2 ^ 52 :=
  jt_small 8 836 2228 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 836 2227 21202 3501 71 52 (by decide +kernel))
theorem s4_8_543_836 : jt (1 / 2 ^ 126) 8 543 836 ≤ 1 / 2 ^ 52 :=
  jt_small 8 543 836 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 543 835 13667 3183 67 52 (by decide +kernel))
theorem s4_0_24_543 : jt (1 / 2 ^ 126) 0 24 543 ≤ 174085318024506601157689345 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 24 543 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s4_0_5_24 : jt (1 / 2 ^ 126) 0 5 24 ≤ 7555786372591432341913601 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 5 24 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s4_4_147_836 : jt (1 / 2 ^ 126) 4 147 836 ≤ 1 / 2 ^ 52 :=
  jt_small 4 147 836 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 147 835 87508 3642 103 52 (by decide +kernel))
theorem s4_8_275_147 : jt (1 / 2 ^ 126) 8 275 147 ≤ 1 / 2 ^ 52 :=
  jt_small 8 275 147 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 275 146 6775 2311 64 52 (by decide +kernel))
theorem s4_0_17_275 : jt (1 / 2 ^ 126) 0 17 275 ≤ 87344890467156957872521217 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 17 275 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s4_0_5_17 : jt (1 / 2 ^ 126) 0 5 17 ≤ 7555786372591432341913601 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 5 17 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s4_4_80_147 : jt (1 / 2 ^ 126) 4 80 147 ≤ 1 / 2 ^ 52 :=
  jt_small 4 80 147 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 80 146 45746 3139 83 52 (by decide +kernel))
theorem s4_8_225_80 : jt (1 / 2 ^ 126) 8 225 80 ≤ 1 / 2 ^ 52 :=
  jt_small 8 225 80 52 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 225 79 5479 1925 63 52 (by decide +kernel))
theorem s4_0_15_225 : jt (1 / 2 ^ 126) 0 15 225 ≤ 68002077353322891077222401 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 15 225 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s4_0_5_15 : jt (1 / 2 ^ 126) 0 5 15 ≤ 7555786372591432341913601 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 5 15 (by norm_num) (by norm_num)).trans (by norm_num)

end certs

theorem err_ht0 : errF (1 / 2 ^ 126) (shp (htShape 0)) ≤ 1 / 2 ^ 41 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8735, 1179380, 2854495385411919762116571938898990272765493248), (9, 2222, 8735, 2854495385411919762116571938898990272765493248), (8, 833, 2222, 2854495385411919762116571938898990272765493248), (7, 385, 833, 2854495385411919762116571938898990272765493248), (5, 147, 385, 2854495385411919762116571938898990272765493248), (5, 105, 147, 2854495385411919762116571938898990272765493248), (4, 71, 105, 2854495385411919762116571938898990272765493248), (4, 64, 71, 2854495385411919762116571938898990272765493248), (0, 8, 64, 19342813113834066795298817)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_6_8735_1179380.trans (by norm_num), s0_9_2222_8735.trans (by norm_num), s0_8_833_2222.trans (by norm_num), s0_7_385_833.trans (by norm_num), s0_5_147_385.trans (by norm_num), s0_5_105_147.trans (by norm_num), s0_4_71_105.trans (by norm_num), s0_4_64_71.trans (by norm_num), s0_0_8_64.trans (by norm_num)⟩) _ 727896323280039539344677604576384040654797275392 (by decide +kernel)).trans ?_
  norm_num

theorem err_ht1 : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 45 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8758, 1184951, 178405961588244985132285746181186892047843328), (9, 2229, 8758, 178405961588244985132285746181186892047843328), (8, 837, 2229, 178405961588244985132285746181186892047843328), (7, 388, 837, 178405961588244985132285746181186892047843328), (5, 149, 388, 178405961588244985132285746181186892047843328), (5, 107, 149, 178405961588244985132285746181186892047843328), (4, 73, 107, 178405961588244985132285746181186892047843328), (4, 66, 73, 178405961588244985132285746181186892047843328), (0, 9, 66, 24480747847196240787800065), (0, 9, 73, 24480747847196240787800065), (0, 3, 9, 2720083094132915643088897)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_6_8758_1184951.trans (by norm_num), s1_9_2229_8758.trans (by norm_num), s1_8_837_2229.trans (by norm_num), s1_7_388_837.trans (by norm_num), s1_5_149_388.trans (by norm_num), s1_5_107_149.trans (by norm_num), s1_4_73_107.trans (by norm_num), s1_4_66_73.trans (by norm_num), s1_0_9_66.trans (by norm_num), s1_0_9_73.trans (by norm_num), s1_0_3_9.trans (by norm_num)⟩) _ 44066272512296511335094965987547756210163811048 (by decide +kernel)).trans ?_
  norm_num

theorem err_ht2 : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 9148, 1293503, 356811923176489970264571492362373784095686656), (9, 2275, 9148, 356811923176489970264571492362373784095686656), (8, 844, 2275, 356811923176489970264571492362373784095686656), (7, 389, 844, 356811923176489970264571492362373784095686656), (6, 204, 389, 356811923176489970264571492362373784095686656), (5, 118, 204, 356811923176489970264571492362373784095686656), (3, 59, 118, 356811923176489970264571492362373784095686656), (4, 62, 59, 356811923176489970264571492362373784095686656), (0, 8, 62, 19342813113834066795298817)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_6_9148_1293503.trans (by norm_num), s2_9_2275_9148.trans (by norm_num), s2_8_844_2275.trans (by norm_num), s2_7_389_844.trans (by norm_num), s2_6_204_389.trans (by norm_num), s2_5_118_204.trans (by norm_num), s2_3_59_118.trans (by norm_num), s2_4_62_59.trans (by norm_num), s2_0_8_62.trans (by norm_num)⟩) _ 90987040410004942422417490709546836043996594432 (by decide +kernel)).trans ?_
  norm_num

theorem err_ht3_exact : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 14699749183737299253 / 2 ^ 200 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7260, 1, 144115188075855872), (8, 1501, 7260, 144115188075855872), (7, 546, 1501, 144115188075855872), (5, 208, 546, 144115188075855872), (5, 158, 208, 144115188075855872), (4, 120, 158, 144115188075855872), (4, 114, 120, 144115188075855872), (0, 12, 114, 1), (0, 12, 120, 1), (0, 5, 12, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_19_7260_1.trans (by norm_num), s3_8_1501_7260.trans (by norm_num), s3_7_546_1501.trans (by norm_num), s3_5_208_546.trans (by norm_num), s3_5_158_208.trans (by norm_num), s3_4_120_158.trans (by norm_num), s3_4_114_120.trans (by norm_num), s3_0_12_114.trans (by norm_num), s3_0_12_120.trans (by norm_num), s3_0_5_12.trans (by norm_num)⟩) _ 14699749183737299253 (by decide +kernel)).trans ?_
  norm_num

theorem err_ht3 : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 136 :=
  err_ht3_exact.trans (by norm_num)

theorem err_fts4 : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ 1 / 2 ^ 48 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8758, 1184951, 356811923176489970264571492362373784095686656), (9, 2228, 8758, 356811923176489970264571492362373784095686656), (8, 836, 2228, 356811923176489970264571492362373784095686656), (8, 543, 836, 356811923176489970264571492362373784095686656), (0, 24, 543, 174085318024506601157689345), (0, 5, 24, 7555786372591432341913601)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_6_8758_1184951.trans (by norm_num), s4_9_2228_8758.trans (by norm_num), s4_8_836_2228.trans (by norm_num), s4_8_543_836.trans (by norm_num), s4_0_24_543.trans (by norm_num), s4_0_5_24.trans (by norm_num)⟩) _ 5352178847647349556995722637750638214899564592 (by decide +kernel)).trans ?_
  norm_num

theorem err_fts5 : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ 1 / 2 ^ 47 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8758, 1184951, 356811923176489970264571492362373784095686656), (9, 2228, 8758, 356811923176489970264571492362373784095686656), (8, 836, 2228, 356811923176489970264571492362373784095686656), (4, 147, 836, 356811923176489970264571492362373784095686656), (8, 275, 147, 356811923176489970264571492362373784095686656), (0, 17, 275, 87344890467156957872521217), (0, 5, 17, 7555786372591432341913601)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_6_8758_1184951.trans (by norm_num), s4_9_2228_8758.trans (by norm_num), s4_8_836_2228.trans (by norm_num), s4_4_147_836.trans (by norm_num), s4_8_275_147.trans (by norm_num), s4_0_17_275.trans (by norm_num), s4_0_5_17.trans (by norm_num)⟩) _ 11061169618471189081480323086028461628769435744 (by decide +kernel)).trans ?_
  norm_num

theorem err_fts6 : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ 1 / 2 ^ 46 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8758, 1184951, 356811923176489970264571492362373784095686656), (9, 2228, 8758, 356811923176489970264571492362373784095686656), (8, 836, 2228, 356811923176489970264571492362373784095686656), (4, 147, 836, 356811923176489970264571492362373784095686656), (4, 80, 147, 356811923176489970264571492362373784095686656), (8, 225, 80, 356811923176489970264571492362373784095686656), (0, 15, 225, 68002077353322891077222401), (0, 5, 15, 7555786372591432341913601)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_6_8758_1184951.trans (by norm_num), s4_9_2228_8758.trans (by norm_num), s4_8_836_2228.trans (by norm_num), s4_4_147_836.trans (by norm_num), s4_4_80_147.trans (by norm_num), s4_8_225_80.trans (by norm_num), s4_0_15_225.trans (by norm_num), s4_0_5_15.trans (by norm_num)⟩) _ 22479151160118868131987277625133916766735433920 (by decide +kernel)).trans ?_
  norm_num


/-! ### Shapes -/

/-- All nonces fit the step field. -/
def nCapLo (_lo : Nat) : Nat := 128

/-- Everything that a shape must satisfy; nonce nodes have heights from `lo` to `hi`. -/
def okb (lo hi : Nat) : Tr → Nat → Bool
  | .tip r, k => decide (r ≤ nCapLo lo) && decide (lo ≤ k) && decide (k ≤ hi)
  | .join b n l r, k => decide (0 < k) && decide (lo ≤ k) && decide (b ≤ 120) && decide (0 < n) && decide (0 < l.cap) && decide (l.cap = r.cap) &&
      okb lo hi l (k - 1) && okb lo hi r (k - 1)

theorem okb_sound {lo hi : Nat} : ∀ {t : Tr} {k : Nat}, okb lo hi t k = true → Fits t k ∧ WFt t ∧ Bits t ∧
    ∀ i j i' n, At t k i j i' n → lo ≤ j ∧ n < nCapLo lo ∧ (hi < j → n = 0)
  | .tip r, k, e => by
    simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at e
    refine ⟨trivial, trivial, trivial, fun i j i' n g => ?_⟩
    obtain ⟨rfl, rfl, g⟩ := g
    omega
  | .join b n l r, k, e => by
    simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := e
    obtain ⟨l1, l2, l3, l4⟩ := okb_sound e7
    obtain ⟨r1, r2, r3, r4⟩ := okb_sound e8
    refine ⟨⟨e1, l1, r1⟩, ⟨e4, e5, e6, l2, r2⟩, ⟨e3, l3, r3⟩, fun i j i' n g => ?_⟩
    rcases g with ⟨rfl, rfl, rfl⟩ | g | g
    exacts [⟨e2, by unfold nCapLo; norm_num, fun _ => rfl⟩, l4 _ _ _ _ g, r4 _ _ _ _ g]

theorem ok_ht : ∀ l < 4, okb 0 1 (htShape l) (htHeight l) = true ∧ 0 < (htShape l).hard := by decide +kernel
theorem ok_fts : ∀ u < 7, 4 ≤ u → okb 0 0 (ftsShape u) (u + 2) = true ∧ 0 < (ftsShape u).hard := by decide +kernel

theorem idx_lt {t : Tr} {k j i n : Nat} (hf : Fits t k) (hk : k ≤ 10) (g : At t k 0 j i n) : j ≤ 10 ∧ i < 4096 := by
  obtain ⟨g1, g2⟩ := g.anc hf
  refine ⟨by omega, ((Nat.div_eq_zero_iff_lt (by positivity)).1 g2).trans_le ?_⟩
  exact (Nat.pow_le_pow_right (by norm_num) (by omega : k - j ≤ 10)).trans (by norm_num)

def htSites (l : Nat) : Tr → Nat → Nat → Bool
  | .tip _, k, i => decide (k = 0 ∧ i < htDeep l ∨ k = 1 ∧ htDeep l ≤ 2*i)
  | .join _ _ tl tr, k, i =>
    decide (0 < k ∧ (k = 1 → 2*i < htDeep l)) &&
      htSites l tl (k-1) (2*i) && htSites l tr (k-1) (2*i+1)

theorem htSites_ok : ∀ l < 4, htSites l (htShape l) (htHeight l) 0 = true := by decide +kernel

theorem htSites_at (l : Nat) : ∀ {t k i j x n}, htSites l t k i = true → At t k i j x n →
    (j = 0 → x < htDeep l) ∧ (¬ (j = 0 ∨ j = 1 ∧ htDeep l ≤ 2*x) → n = 0)
  | .tip _, _, _, _, _, _, e, g => by
    simp only [htSites, decide_eq_true_eq] at e
    rw [At] at g
    omega
  | .join .., _, _, _, _, _, e, g => by
    simp only [htSites, Bool.and_eq_true, decide_eq_true_eq] at e
    rcases g with ⟨rfl, rfl, rfl⟩ | g | g
    · exact ⟨by omega, fun _ => rfl⟩
    · exact htSites_at l e.1.2 g
    · exact htSites_at l e.2 g

theorem htSites_join (l : Nat) : ∀ {t k i j x}, htSites l t k i = true → JoinAt t k i j x →
    ¬ (j = 0 ∨ j = 1 ∧ htDeep l ≤ 2*x)
  | .tip _, _, _, _, _, _, g => g.elim
  | .join .., _, _, _, _, e, g => by
    simp only [htSites, Bool.and_eq_true, decide_eq_true_eq] at e
    rcases g with ⟨rfl, rfl⟩ | g | g
    · omega
    · exact htSites_join l e.1.2 g
    · exact htSites_join l e.2 g

/-- Only the header matters for folded leaves. No length assumption on the supplied ends. -/
private theorem address {k k' l tr x x' y y' n n' : Nat} {xs ys : List Node}
    (hk : k < 16) (hk' : k' < 16) (hl : l < 4) (hx : x < 4096) (hx' : x' < 4096)
    (hy : y < 32) (hy' : y' < 32) (hn : n < 128) (hn' : n' < 128)
    (e : wireCircuit 1 (by decide) k l tr x y n xs = wireCircuit 1 (by decide) k' l tr x' y' n' ys) :
    k = k' ∧ x = x' ∧ y = y' ∧ n = n' := by
  have he := congrArg (fun q : Query => unpackWord q.2 0) e
  have hh : packHdr0 TAG_CIRCUIT k l x y n (hiMaskOf xs % 2^24) =
      packHdr0 TAG_CIRCUIT k' l x' y' n' (hiMaskOf ys % 2^24) := by
    simp only [wireCircuit, query_word 1 (by decide) _ (by decide : 0 < 8 * 1), if_true] at he
    simpa only [packHdr0, Nat.mod_mod] using he
  obtain ⟨_, a, _, b, c, d, _⟩ := packHdr0_fields (by decide) hk (by omega) hx hy hn
    (Nat.mod_lt _ (by decide)) (by decide) hk' (by omega) hx' hy' hn' (Nat.mod_lt _ (by decide)) hh
  exact ⟨a,b,c,d⟩

theorem ask_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List (List Node)) :
    AskInjAt (htCtx l tree nds) (htShape l) (htHeight l) 0 ∧ Fits (htShape l) (htHeight l) := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound (ok_ht l hl).1
  have hk : htHeight l ≤ 10 := by unfold htHeight; split <;> norm_num
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  have u2 : n < 128 := (f4 _ _ _ _ g).2.1
  have v2 : n' < 128 := (f4 _ _ _ _ g').2.1
  obtain ⟨w1,w2⟩ := idx_lt f1 hk g
  obtain ⟨x1,x2⟩ := idx_lt f1 hk g'
  have ii : i < 1024 := ((Nat.div_eq_zero_iff_lt (by positivity)).1 (g.anc f1).2).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : htHeight l - j ≤ 10))
  have ii2 : i' < 1024 := ((Nat.div_eq_zero_iff_lt (by positivity)).1 (g'.anc f1).2).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : htHeight l - j' ≤ 10))
  have si := htSites_ok l hl
  obtain ⟨al, an⟩ := htSites_at l si g
  obtain ⟨bl, bn⟩ := htSites_at l si g'
  have dd : htDeep l ≤ 960 := by unfold htDeep; split <;> norm_num
  have la : j = 0 ∨ j = 1 ∧ htDeep l ≤ 2*i → leafAtIdx l j i < 4096 := by
    intro h
    unfold leafAtIdx
    split <;> omega
  have lb : j' = 0 ∨ j' = 1 ∧ htDeep l ≤ 2*i' → leafAtIdx l j' i' < 4096 := by
    intro h
    unfold leafAtIdx
    split <;> omega
  simp only [htCtx, wireHN, Fold.wireFoldLeaf] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨_, he, _, hn⟩ := address (by decide) (by decide) hl (la h1) (lb h2)
      (by decide) (by decide) u2 v2 e
    refine ⟨?_, ?_, hn, fun hj => False.elim (htSites_join l si hj h1)⟩ <;>
      unfold leafAtIdx at he <;> split_ifs at he <;> omega
  · exact False.elim ((by decide : (1:Nat) ≠ 2) (address (by decide) (by decide) hl (la h1)
      x2 (by decide) (by omega) u2 (by decide) e).1)
  · exact False.elim ((by decide : (2:Nat) ≠ 1) (address (by decide) (by decide) hl w2
      (lb h2) (by omega) (by decide) (by decide) v2 e).1)
  · obtain ⟨_, _, _, _, hi, hj, _, he⟩ := wireCircuit_inj (by decide) (by decide) (by omega)
      (by omega) ht ht w2 x2 (by omega) (by omega) (by decide) (by decide) (by rfl) (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at he
    exact ⟨by omega, hi, (an h1).trans (bn h2).symm, fun _ => he⟩

private def fOwner (k i : Nat) := if k = 0 then i / 4 else if k = 1 then i / 2 else if k = 2 then i else 0
private def fIdx (k i : Nat) := if k = 0 then i % 4 else if k = 1 then i % 2 else if k = 2 then 0 else i
private def fDepth (k : Nat) := if k < 3 then 2 - k else k - 3

private theorem fAddr (pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (k i n : Nat) (a b : Node) (hn : 0 < k → n = 0) :
    (ftsCtx pos tops ds).ask k i n a b =
    wireCircuit 1 (by decide) (if k < 3 then 5 else 6) 0 (bgsWord1 pos 0 (fOwner k i))
      (fIdx k i) (fDepth k) n [a, b] := by
  match k with
  | 0 => rfl
  | 1 | 2 | _ + 3 => rw [hn (by omega)]; rfl

theorem ask_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) (ds : List Nat) :
    AskInjAt (ftsCtx pos tops ds) (ftsShape u) (u+2) 0 ∧ Fits (ftsShape u) (u+2) := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound (ok_fts u h7 h4).1
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  obtain ⟨_, u2, u3⟩ := f4 _ _ _ _ g
  obtain ⟨_, v2, v3⟩ := f4 _ _ _ _ g'
  obtain ⟨w1,w2⟩ := idx_lt f1 (by omega) g
  obtain ⟨x1,x2⟩ := idx_lt f1 (by omega) g'
  rw [fAddr _ _ _ _ _ _ _ _ u3, fAddr _ _ _ _ _ _ _ _ v3] at e
  have bi (k x : Nat) (hx : x < 4096) : fIdx k x < 4096 ∧ fOwner k x < 2^16 := by
    unfold fIdx fOwner; split_ifs <;> omega
  obtain ⟨_, hk, _, ht, hi, hd, hn, he⟩ := wireCircuit_inj (by split <;> decide) (by split <;> decide)
    (by decide) (by decide) (bgsWord1_lt ..) (bgsWord1_lt ..) (bi j i w2).1 (bi j' i' x2).1
    (by unfold fDepth; split <;> omega) (by unfold fDepth; split <;> omega)
    u2 v2 (by rfl) (by simp) (by simp) e
  simp only [List.cons.injEq, and_true] at he
  have hj : j = j' := by
    unfold fDepth at hd
    split_ifs at hk hd <;> omega
  subst j'
  unfold bgsWord1 at ht
  rw [Nat.mod_eq_of_lt (bi j i w2).2, Nat.mod_eq_of_lt (bi j i' x2).2] at ht
  refine ⟨rfl, ?_, hn, fun _ => he⟩
  unfold fIdx at hi
  unfold fOwner at ht
  split_ifs at hi ht <;> omega

noncomputable def wHt : Nat → ℝ
  | 0 => 1 / 2 ^ 41 | 1 => 1 / 2 ^ 45 | 2 => 1 / 2 ^ 44 | _ => 1 / 2 ^ 136

/-- Two-phase HT failure. Only tree 3 invokes this search in the signer. -/
theorem fail_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List (List Node))
    {c0 : RCache} (h0 : Fresh (htCtx l tree nds) (htShape l) (htHeight l) c0) :
    Pr[fun x => x.1 = none | roRun (searchM (htCtx l tree nds) (htShape l) (htHeight l)) c0] ≤
      ENNReal.ofReal (wHt l) := by
  obtain ⟨a1, a2⟩ := ask_ht l tree hl ht nds
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht l hl).1
  refine (search2_fail _ (fun _ _ _ => rfl) (ok_ht l hl).2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases l
  exacts [err_ht0, err_ht1, err_ht2, err_ht3]

theorem fail_sum : wHt 3 + 1 / 2 ^ 146 ≤ (1 / 2 ^ 128 : ℝ) := by
  norm_num [wHt]

end ShrincsGolfCandidate.S2769.Signer
