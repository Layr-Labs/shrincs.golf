import ShrincsGolfCandidate.Match.SignerRand
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.SkelScheme

/-!
# The trees of the entry (`SignerCaps.lean`)

`htShape l` and `ftsShape uLog` with the caps and nonce ranges of `SkelParams.lean`. `fail_ht`, `fail_fts`: failure per tree, with
the random oracle. `fail_sum`: the top tree stays below `3.3 / 2 ^ 130`.
Trees 0 to 2 fail with `2 ^ -33, -38, -44`, the few-time tops with `2 ^ -29` (`wFts`): 100 spare offers of `mTop` pay for that.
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

theorem s0_0 : jt (1 / 2 ^ 126) 6 8113 888935 ≤ 1 / 2 ^ 40 :=
  jt_small 6 8113 888935 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8113 888934 522079 4092 340 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1649 8113 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1649 8113 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1649 8112 26705 3999 63 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 8 800 1649 ≤ 1 / 2 ^ 40 :=
  jt_small 8 800 1649 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 800 1648 13023 3804 53 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 6 317 800 ≤ 1 / 2 ^ 40 :=
  jt_small 6 317 800 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 317 799 20851 3746 59 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 220 317 ≤ 1 / 2 ^ 40 :=
  jt_small 6 220 317 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 220 316 14549 3465 54 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 145 220 ≤ 1 / 2 ^ 40 :=
  jt_small 5 145 220 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 145 219 19321 3418 58 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 4 97 145 ≤ 1 / 2 ^ 40 :=
  jt_small 4 97 145 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 97 144 26077 3356 62 40 (by decide +kernel))
theorem s0_z97 : jt (1 / 2 ^ 126) 0 11 97 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 8233 904030 ≤ 1 / 2 ^ 46 :=
  jt_small 6 8233 904030 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 8233 904029 529779 4092 344 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1676 8233 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1676 8233 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1676 8232 27139 3994 63 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 8 818 1676 ≤ 1 / 2 ^ 46 :=
  jt_small 8 818 1676 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 818 1675 13314 3789 53 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 6 327 818 ≤ 1 / 2 ^ 46 :=
  jt_small 6 327 818 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 327 817 21499 3732 59 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 5 173 327 ≤ 1 / 2 ^ 46 :=
  jt_small 5 173 327 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 173 326 22975 3535 60 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 4 107 173 ≤ 1 / 2 ^ 46 :=
  jt_small 4 107 173 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 107 172 28700 3399 64 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 92 107 ≤ 1 / 2 ^ 46 :=
  jt_small 4 92 107 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 92 106 24764 3192 61 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 88 92 ≤ 1 / 2 ^ 46 :=
  jt_small 4 88 92 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 88 91 23714 3118 61 46 (by decide +kernel))
theorem s1_z88 : jt (1 / 2 ^ 126) 0 11 88 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 88 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_z92 : jt (1 / 2 ^ 126) 0 11 92 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 92 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 7226 1314029 ≤ 1 / 2 ^ 51 :=
  jt_small 5 7226 1314029 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 7226 1314028 930301 4092 554 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 8 1591 7226 ≤ 1 / 2 ^ 51 :=
  jt_small 8 1591 7226 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1591 7225 25771 3979 62 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 8 809 1591 ≤ 1 / 2 ^ 51 :=
  jt_small 8 809 1591 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 809 1590 13169 3764 53 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 6 332 809 ≤ 1 / 2 ^ 51 :=
  jt_small 6 332 809 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 332 808 21824 3713 59 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 235 332 ≤ 1 / 2 ^ 51 :=
  jt_small 6 235 332 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 235 331 15524 3428 55 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 4 122 235 ≤ 1 / 2 ^ 51 :=
  jt_small 4 122 235 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 122 234 32628 3494 67 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 4 99 122 ≤ 1 / 2 ^ 51 :=
  jt_small 4 99 122 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 99 121 26602 3230 63 51 (by decide +kernel))
theorem s2_z99 : jt (1 / 2 ^ 126) 0 11 99 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 99 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 7 1296 7183 ≤ 1 / 2 ^ 140 :=
  jt_big 7 1296 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 1296 7182 42041 3939 73 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 1294 7182 42041 3939 73 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 6 493 1296 ≤ 1 / 2 ^ 140 :=
  jt_big 6 493 1296 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 493 1295 32254 3674 66 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 491 1295 32254 3674 66 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 5 276 493 ≤ 1 / 2 ^ 140 :=
  jt_big 5 276 493 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 276 492 36378 3456 69 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 5 274 492 36378 3456 69 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 188 276 ≤ 1 / 2 ^ 140 :=
  jt_big 4 188 276 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 188 275 49861 3380 78 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 186 275 49861 3380 78 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 3 144 188 ≤ 1 / 2 ^ 140 :=
  jt_big 3 144 188 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 144 187 76762 3446 94 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 3 142 187 76762 3446 94 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 162 144 ≤ 1 / 2 ^ 140 :=
  jt_big 4 162 144 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 162 143 43081 3135 74 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 160 143 43081 3135 74 100 (by decide +kernel))
theorem s3_z144 : jt (1 / 2 ^ 126) 0 14 144 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 14 144 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z162 : jt (1 / 2 ^ 126) 0 14 162 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 14 162 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6909 655524 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6909 655524 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6909 655523 442176 4093 251 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 8 1540 6909 ≤ 1 / 2 ^ 36 :=
  jt_small 8 1540 6909 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1540 6908 24640 3992 45 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 10 1487 1540 ≤ 1 / 2 ^ 36 :=
  jt_small 10 1487 1540 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 10 1487 1539 5948 3715 45 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 231 1487 ≤ 1 / 2 ^ 36 :=
  jt_small 4 231 1487 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 231 1486 59136 3937 55 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 115 231 ≤ 1 / 2 ^ 36 :=
  jt_small 4 115 231 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 115 230 29440 3553 45 36 (by decide +kernel))
theorem s4_z1487 : jt (1 / 2 ^ 126) 0 40 1487 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 40 1487 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_z231  : jt (1 / 2 ^ 126) 0 40 231  ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 40 231  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_z115  : jt (1 / 2 ^ 126) 0 40 115  ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 40 115  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end certs

/-! ### Shapes -/

/-- Everything that a shape must satisfy; nonce nodes have heights from `lo` to `hi`. -/
def okb (lo hi : Nat) : Tr → Nat → Bool
  | .tip r, k => decide (r ≤ 128) && decide (lo ≤ k) && decide (k ≤ hi)
  | .join b n l r, k => decide (0 < k) && decide (lo ≤ k) && decide (b ≤ 120) && decide (0 < n) && decide (0 < l.cap) && decide (l.cap = r.cap) &&
      okb lo hi l (k - 1) && okb lo hi r (k - 1)

theorem okb_sound {lo hi : Nat} : ∀ {t : Tr} {k : Nat}, okb lo hi t k = true → Fits t k ∧ WFt t ∧ Bits t ∧
    ∀ i j i' n, At t k i j i' n → lo ≤ j ∧ n < 128 ∧ (hi < j → n = 0)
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
    exacts [⟨e2, by norm_num, fun _ => rfl⟩, l4 _ _ _ _ g, r4 _ _ _ _ g]

theorem ok_ht : ∀ l < 4, okb 1 2 (htShape l) (htHeight l) = true ∧ 0 < (htShape l).hard := by decide +kernel
theorem ok_fts : ∀ u < 7, 4 ≤ u → okb 0 0 (ftsShape u) u = true ∧ 0 < (ftsShape u).hard := by decide +kernel

theorem idx_lt {t : Tr} {k j i n : Nat} (hf : Fits t k) (hk : k ≤ 10) (g : At t k 0 j i n) : j ≤ 10 ∧ i < 4096 := by
  obtain ⟨g1, g2⟩ := g.anc hf
  refine ⟨by omega, ((Nat.div_eq_zero_iff_lt (by positivity)).1 g2).trans_le ?_⟩
  exact (Nat.pow_le_pow_right (by norm_num) (by omega : k - j ≤ 10)).trans (by norm_num)

/-- Calls of a hypertree tree do not collide. -/
theorem ask_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List Node) :
    AskInjAt (htCtx l tree nds) (htShape l) (htHeight l) 0 ∧ Fits (htShape l) (htHeight l) := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound (ok_ht l hl).1
  have hk : htHeight l ≤ 10 := by unfold htHeight; split <;> norm_num
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  obtain ⟨u1, u2, _⟩ := f4 _ _ _ _ g
  obtain ⟨v1, v2, _⟩ := f4 _ _ _ _ g'
  obtain ⟨w1, w2⟩ := idx_lt f1 hk g
  obtain ⟨x1, x2⟩ := idx_lt f1 hk g'
  simp only [htCtx, wireHN] at e
  obtain ⟨_, _, _, _, rfl, e1, rfl, e2⟩ := wireCircuit_inj (by decide) (by decide) (by omega) (by omega) ht ht w2 x2 (by omega) (by omega) u2 v2 (by rfl)
    (by simp) (by simp) e
  simp only [List.cons.injEq, and_true] at e2
  exact ⟨by omega, rfl, rfl, e2.1, e2.2⟩

/-- Calls of a few-time top do not collide. -/
theorem ask_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) : AskInjAt (ftsCtx pos tops) (ftsShape u) u 0 ∧ Fits (ftsShape u) u := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound (ok_fts u h7 h4).1
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  obtain ⟨_, u2, u3⟩ := f4 _ _ _ _ g
  obtain ⟨_, v2, v3⟩ := f4 _ _ _ _ g'
  obtain ⟨w1, w2⟩ := idx_lt f1 (by omega) g
  obtain ⟨x1, x2⟩ := idx_lt f1 (by omega) g'
  have bl : ∀ x y z, bgsWord1 x y z < 2 ^ 64 := fun x y z => by
    have := Nat.mod_lt x (show 0 < 2 ^ 40 by norm_num); have := Nat.mod_lt y (show 0 < 2 ^ 8 by norm_num); have := Nat.mod_lt z (show 0 < 2 ^ 16 by norm_num)
    unfold bgsWord1; omega
  simp only [ftsCtx, wireRootN, wireBgsMerkle] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨_, _, _, e0, _, _, rfl, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by decide) (by decide) (by decide) (by decide) u2 v2 (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    unfold bgsWord1 at e0
    exact ⟨by omega, by omega, rfl, e2.1, e2.2⟩
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by decide) x2 (by decide) (by omega) u2 (by decide) (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 (by decide) (by omega) (by decide) (by decide) v2 (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · obtain ⟨_, _, _, _, rfl, e1, _, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 x2 (by omega) (by omega) (by decide) (by decide) (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    exact ⟨by omega, rfl, by rw [u3 (by omega), v3 (by omega)], e2.1, e2.2⟩

/-! ### Failure per tree -/


theorem err_ht0 : errF (1 / 2 ^ 126) (shp (htShape 0)) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8113, 888935, 1461501637330902918203684832716283019655932542976), (8, 1649, 8113, 1461501637330902918203684832716283019655932542976), (8, 800, 1649, 1461501637330902918203684832716283019655932542976), (6, 317, 800, 1461501637330902918203684832716283019655932542976), (6, 220, 317, 1461501637330902918203684832716283019655932542976), (5, 145, 220, 1461501637330902918203684832716283019655932542976), (4, 97, 145, 1461501637330902918203684832716283019655932542976), (0, 11, 97, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z97.trans (by norm_num)⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht1 : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 8233, 904030, 22835963083295358096932575511191922182123945984), (8, 1676, 8233, 22835963083295358096932575511191922182123945984), (8, 818, 1676, 22835963083295358096932575511191922182123945984), (6, 327, 818, 22835963083295358096932575511191922182123945984), (5, 173, 327, 22835963083295358096932575511191922182123945984), (4, 107, 173, 22835963083295358096932575511191922182123945984), (4, 92, 107, 22835963083295358096932575511191922182123945984), (4, 88, 92, 22835963083295358096932575511191922182123945984), (0, 11, 88, 1), (0, 11, 92, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z88.trans (by norm_num), s1_z92.trans (by norm_num)⟩) _ 5457795176907590585166885547174869401527623090416 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht2 : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 7226, 1314029, 713623846352979940529142984724747568191373312), (8, 1591, 7226, 713623846352979940529142984724747568191373312), (8, 809, 1591, 713623846352979940529142984724747568191373312), (6, 332, 809, 713623846352979940529142984724747568191373312), (6, 235, 332, 713623846352979940529142984724747568191373312), (4, 122, 235, 713623846352979940529142984724747568191373312), (4, 99, 122, 713623846352979940529142984724747568191373312), (0, 11, 99, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z99.trans (by norm_num)⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht3 : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (7, 1296, 7183, 1152921504606846976), (6, 493, 1296, 1152921504606846976), (5, 276, 493, 1152921504606846976), (4, 188, 276, 1152921504606846976), (3, 144, 188, 1152921504606846976), (4, 162, 144, 1152921504606846976), (0, 14, 144, 1), (0, 14, 162, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z144.trans (by norm_num), s3_z162.trans (by norm_num)⟩) _ 118750914974505238632 (by decide +kernel)).trans ?_
  norm_num
/-- Failure of a few-time top. It is the tree below layer 0: a failed search is a failed leaf of layer 0, paid by the 100 spare offers of `mTop 4`. -/
noncomputable def wFts : ℝ := 1 / 2 ^ 29

theorem err_fts4 : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ wFts := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6909, 655524, 23384026197294446691258957323460528314494920687616), (8, 1540, 6909, 23384026197294446691258957323460528314494920687616), (10, 1487, 1540, 23384026197294446691258957323460528314494920687616), (4, 231, 1487, 23384026197294446691258957323460528314494920687616), (4, 115, 231, 23384026197294446691258957323460528314494920687616), (0, 40, 1487, 1), (0, 40, 231, 1), (0, 40, 115, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z1487.trans (by norm_num), s4_z231.trans (by norm_num), s4_z115.trans (by norm_num)⟩) _ 163688183381061126838812701264223698201464444813320 (by decide +kernel)).trans ?_
  norm_num [wFts]
theorem err_fts5 : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ wFts := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6909, 655524, 23384026197294446691258957323460528314494920687616), (8, 1540, 6909, 23384026197294446691258957323460528314494920687616), (10, 1487, 1540, 23384026197294446691258957323460528314494920687616), (4, 231, 1487, 23384026197294446691258957323460528314494920687616), (4, 115, 231, 23384026197294446691258957323460528314494920687616), (0, 40, 1487, 1), (0, 40, 231, 1), (0, 40, 115, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z1487.trans (by norm_num), s4_z231.trans (by norm_num), s4_z115.trans (by norm_num)⟩) _ 350760392959416700368884359851907924717423810314256 (by decide +kernel)).trans ?_
  norm_num [wFts]
theorem err_fts6 : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ wFts := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6909, 655524, 23384026197294446691258957323460528314494920687616), (8, 1540, 6909, 23384026197294446691258957323460528314494920687616), (10, 1487, 1540, 23384026197294446691258957323460528314494920687616), (4, 231, 1487, 23384026197294446691258957323460528314494920687616), (4, 115, 231, 23384026197294446691258957323460528314494920687616), (0, 40, 1487, 1), (0, 40, 231, 1), (0, 40, 115, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z1487.trans (by norm_num), s4_z231.trans (by norm_num), s4_z115.trans (by norm_num)⟩) _ 724904812116127847429027677027276377749342541316128 (by decide +kernel)).trans ?_
  norm_num [wFts]

/-- Failure per tree of layer `l`. -/
noncomputable def wHt : Nat → ℝ | 0 => 1 / 2 ^ 33 | 1 => 1 / 2 ^ 38 | 2 => 1 / 2 ^ 44 | _ => 1 / 2 ^ 132

/-- **A hypertree tree**: chance that the search fails, from any cache without its calls. -/
theorem fail_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List Node) {c0 : RCache} (h0 : Fresh (htCtx l tree nds) (htShape l) (htHeight l) c0) :
    Pr[fun x => x.1 = none | roRun (searchM (htCtx l tree nds) (htShape l) (htHeight l)) c0] ≤ ENNReal.ofReal (wHt l) := by
  obtain ⟨a1, a2⟩ := ask_ht l tree hl ht nds
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht l hl).1
  refine (search2_fail _ (ok_ht l hl).2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases l
  exacts [err_ht0, err_ht1, err_ht2, err_ht3]

/-- **A few-time top.** -/
theorem fail_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) {c0 : RCache} (h0 : Fresh (ftsCtx pos tops) (ftsShape u) u c0) :
    Pr[fun x => x.1 = none | roRun (searchM (ftsCtx pos tops) (ftsShape u) u) c0] ≤ ENNReal.ofReal wFts := by
  obtain ⟨a1, a2⟩ := ask_fts pos u h4 h7 tops
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_fts u h7 h4).1
  refine (search2_fail _ (ok_fts u h7 h4).2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases u
  exacts [err_fts4, err_fts5, err_fts6]

/-- **All searches that stop the signer**: the top tree. A failed search below, few-time tops included, is a failed leaf. -/
theorem fail_sum : wHt 3 ≤ (33 / 10 / 2 ^ 130 : ℝ) := by
  norm_num [wHt]

end ShrincsGolfCandidate.S2769.Signer
