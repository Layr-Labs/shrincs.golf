import ShrincsGolfCandidate.Match.SignerRand
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.SkelScheme

/-!
# The trees of the entry (`SignerCaps.lean`)

`htShape l` and `ftsShape uLog` with the caps and nonce ranges of `SkelParams.lean`; the certificates are those of `Next60Num.lean`. `fail_ht`, `fail_fts`:
failure per tree, with the random oracle. Trees 0 to 2 fail with `2 ^ -33, -38, -44`, the few-time tops with `2 ^ -31`: 100 spare offers of `mTop` pay for
that, since a failed search there is a failed leaf of the layer above. `fail_sum`: only the top tree stops the signer.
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

theorem s0_0 : jt (1 / 2 ^ 126) 6 7552 871952 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7552 871952 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7552 871951 608282 4088 342 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1464 7552 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1464 7552 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1464 7551 33573 3834 61 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 8 683 1464 ≤ 1 / 2 ^ 40 :=
  jt_small 8 683 1464 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 683 1463 16680 3429 53 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 348 683 ≤ 1 / 2 ^ 40 :=
  jt_small 7 348 683 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 348 682 18599 3271 54 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 189 348 ≤ 1 / 2 ^ 40 :=
  jt_small 6 189 348 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 189 347 22670 3118 56 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 110 189 ≤ 1 / 2 ^ 40 :=
  jt_small 5 110 189 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 110 188 26389 3074 57 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 4 69 110 ≤ 1 / 2 ^ 40 :=
  jt_small 4 69 110 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 69 109 33106 3061 61 40 (by decide +kernel))
theorem s0_z69 : jt (1 / 2 ^ 126) 0 10 69 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 69 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7785 925608 ≤ 1 / 2 ^ 46 :=
  jt_small 6 7785 925608 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7785 925607 631372 4088 353 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1488 7785 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1488 7785 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1488 7784 36491 3789 62 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 8 693 1488 ≤ 1 / 2 ^ 46 :=
  jt_small 8 693 1488 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 693 1487 17243 3408 53 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 354 693 ≤ 1 / 2 ^ 46 :=
  jt_small 7 354 693 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 354 692 19532 3238 54 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 194 354 ≤ 1 / 2 ^ 46 :=
  jt_small 6 194 354 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 194 353 23270 3112 56 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 4 86 194 ≤ 1 / 2 ^ 46 :=
  jt_small 4 86 194 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 86 193 41262 3278 65 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 67 86 ≤ 1 / 2 ^ 46 :=
  jt_small 4 67 86 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 67 85 32146 2937 60 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 63 67 ≤ 1 / 2 ^ 46 :=
  jt_small 4 63 67 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 63 66 30227 2816 59 46 (by decide +kernel))
theorem s1_z63 : jt (1 / 2 ^ 126) 0 10 63 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_z67 : jt (1 / 2 ^ 126) 0 10 67 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 6482 1288924 ≤ 1 / 2 ^ 51 :=
  jt_small 5 6482 1288924 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 6482 1288923 1231540 4088 646 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 1932 6482 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1932 6482 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1932 6481 22746 3677 56 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 8 785 1932 ≤ 1 / 2 ^ 51 :=
  jt_small 8 785 1932 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 785 1931 18473 3568 54 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 377 785 ≤ 1 / 2 ^ 51 :=
  jt_small 7 377 785 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 377 784 21387 3248 55 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 201 377 ≤ 1 / 2 ^ 51 :=
  jt_small 6 201 377 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 201 376 24109 3129 56 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 118 201 ≤ 1 / 2 ^ 51 :=
  jt_small 5 118 201 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 118 200 28308 3076 58 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 5 99 118 ≤ 1 / 2 ^ 51 :=
  jt_small 5 99 118 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 99 117 23750 2821 56 51 (by decide +kernel))
theorem s2_z99 : jt (1 / 2 ^ 126) 0 11 99 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 11 99 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7026 1 ≤ 1 / 2 ^ 134 :=
  jt_big 19 7026 1 134 (by norm_num) (by norm_num) (ckRoot_sound 19 7026 18201187472012280732 134 (by decide +kernel))
    (ckRoot_sound 19 7024 18201256904231008453 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1488 7026 ≤ 1 / 2 ^ 142 :=
  jt_big 8 1488 7026 142 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1488 7025 45253 3623 23 142 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1486 7025 45253 3623 23 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 540 1488 ≤ 1 / 2 ^ 135 :=
  jt_big 7 540 1488 135 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 540 1487 35293 3323 18 135 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 538 1487 35293 3323 18 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 272 540 ≤ 1 / 2 ^ 138 :=
  jt_big 6 272 540 138 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 272 539 38282 3128 19 138 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 270 539 38282 3128 19 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 134 272 ≤ 1 / 2 ^ 141 :=
  jt_big 4 134 272 141 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 134 271 78585 3379 39 141 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 132 271 78585 3379 39 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 114 134 ≤ 1 / 2 ^ 138 :=
  jt_big 4 114 134 138 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 114 133 65069 3169 32 138 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 112 133 65069 3169 32 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 110 114 ≤ 1 / 2 ^ 136 :=
  jt_big 4 110 114 136 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 110 113 62415 3115 31 136 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 108 113 62415 3115 31 100 (by decide +kernel))
theorem s3_z110 : jt (1 / 2 ^ 126) 0 12 110 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 110 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z114 : jt (1 / 2 ^ 126) 0 12 114 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 114 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6348 614387 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6348 614387 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6348 614386 505643 4086 291 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 1898 6348 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1898 6348 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1898 6347 22050 3691 55 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1079 1898 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1079 1898 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1079 1897 11717 3491 50 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 158 1079 ≤ 1 / 2 ^ 36 :=
  jt_small 4 158 1079 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 158 1078 75807 3758 82 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 76 158 ≤ 1 / 2 ^ 36 :=
  jt_small 4 76 158 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 76 157 36464 3219 62 36 (by decide +kernel))
theorem s4_t76 : jt (1 / 2 ^ 126) 3 117 76 ≤ 1 / 2 ^ 80 :=
  jt_small 3 117 76 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 117 75 124820 3458 61 80 (by decide +kernel))
theorem s4_t158 : jt (1 / 2 ^ 126) 3 117 158 ≤ 1 / 2 ^ 80 :=
  jt_small 3 117 158 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 117 157 129048 3550 64 80 (by decide +kernel))
theorem s4_t1079 : jt (1 / 2 ^ 126) 3 117 1079 ≤ 1 / 2 ^ 42 :=
  jt_small 3 117 1079 42 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 3 117 1078 145278 3794 71 42 (by decide +kernel))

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
  refine (errF_le (1 / 2 ^ 126) [(6, 7552, 871952, 1461501637330902918203684832716283019655932542976), (8, 1464, 7552, 1461501637330902918203684832716283019655932542976), (8, 683, 1464, 1461501637330902918203684832716283019655932542976), (7, 348, 683, 1461501637330902918203684832716283019655932542976), (6, 189, 348, 1461501637330902918203684832716283019655932542976), (5, 110, 189, 1461501637330902918203684832716283019655932542976), (4, 69, 110, 1461501637330902918203684832716283019655932542976), (0, 10, 69, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z69.trans (by norm_num)⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht1 : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7785, 925608, 22835963083295358096932575511191922182123945984), (8, 1488, 7785, 22835963083295358096932575511191922182123945984), (8, 693, 1488, 22835963083295358096932575511191922182123945984), (7, 354, 693, 22835963083295358096932575511191922182123945984), (6, 194, 354, 22835963083295358096932575511191922182123945984), (4, 86, 194, 22835963083295358096932575511191922182123945984), (4, 67, 86, 22835963083295358096932575511191922182123945984), (4, 63, 67, 22835963083295358096932575511191922182123945984), (0, 10, 63, 1), (0, 10, 67, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z63.trans (by norm_num), s1_z67.trans (by norm_num)⟩) _ 5640482881573953449942346151264404778984614658296 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht2 : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 6482, 1288924, 713623846352979940529142984724747568191373312), (9, 1932, 6482, 713623846352979940529142984724747568191373312), (8, 785, 1932, 713623846352979940529142984724747568191373312), (7, 377, 785, 713623846352979940529142984724747568191373312), (6, 201, 377, 713623846352979940529142984724747568191373312), (5, 118, 201, 713623846352979940529142984724747568191373312), (5, 99, 118, 713623846352979940529142984724747568191373312), (0, 11, 99, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z99.trans (by norm_num)⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht3 : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 130 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7026, 1, 73786976294838206464), (8, 1488, 7026, 288230376151711744), (7, 540, 1488, 36893488147419103232), (6, 272, 540, 4611686018427387904), (4, 134, 272, 576460752303423488), (4, 114, 134, 4611686018427387904), (4, 110, 114, 18446744073709551616), (0, 12, 110, 1), (0, 12, 114, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z110.trans (by norm_num), s3_z114.trans (by norm_num)⟩) _ 1135051221285440847975 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts4 : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6348, 614387, 23384026197294446691258957323460528314494920687616), (9, 1898, 6348, 23384026197294446691258957323460528314494920687616), (9, 1079, 1898, 23384026197294446691258957323460528314494920687616), (4, 158, 1079, 23384026197294446691258957323460528314494920687616), (4, 76, 158, 23384026197294446691258957323460528314494920687616), (3, 117, 76, 1329227995784915872903807060280344576), (3, 117, 158, 1329227995784915872903807060280344576), (3, 117, 1079, 365375409332725729550921208179070754913983135744)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t76.trans (by norm_num), s4_t158.trans (by norm_num), s4_t1079.trans (by norm_num)⟩) _ 166611186655722932675220070929656264240776309899264 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts5 : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6348, 614387, 23384026197294446691258957323460528314494920687616), (9, 1898, 6348, 23384026197294446691258957323460528314494920687616), (9, 1079, 1898, 23384026197294446691258957323460528314494920687616), (4, 158, 1079, 23384026197294446691258957323460528314494920687616), (4, 76, 158, 23384026197294446691258957323460528314494920687616), (3, 117, 76, 1329227995784915872903807060280344576), (3, 117, 158, 1329227995784915872903807060280344576), (3, 117, 1079, 365375409332725729550921208179070754913983135744)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t76.trans (by norm_num), s4_t158.trans (by norm_num), s4_t1079.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts6 : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6348, 614387, 23384026197294446691258957323460528314494920687616), (9, 1898, 6348, 23384026197294446691258957323460528314494920687616), (9, 1079, 1898, 23384026197294446691258957323460528314494920687616), (4, 158, 1079, 23384026197294446691258957323460528314494920687616), (4, 76, 158, 23384026197294446691258957323460528314494920687616), (3, 117, 76, 1329227995784915872903807060280344576), (3, 117, 158, 1329227995784915872903807060280344576), (3, 117, 1079, 365375409332725729550921208179070754913983135744)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t76.trans (by norm_num), s4_t158.trans (by norm_num), s4_t1079.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
  norm_num

/-- Failure per tree of layer `l`. -/
noncomputable def wHt : Nat → ℝ | 0 => 1 / 2 ^ 33 | 1 => 1 / 2 ^ 38 | 2 => 1 / 2 ^ 44 | _ => 1 / 2 ^ 130

/-- **A hypertree tree**: chance that the search fails, from any cache without its calls. -/
theorem fail_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List Node) {c0 : RCache} (h0 : Fresh (htCtx l tree nds) (htShape l) (htHeight l) c0) :
    Pr[fun x => x.1 = none | roRun (searchM (htCtx l tree nds) (htShape l) (htHeight l)) c0] ≤ ENNReal.ofReal (wHt l) := by
  obtain ⟨a1, a2⟩ := ask_ht l tree hl ht nds
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht l hl).1
  refine (search2_fail _ (ok_ht l hl).2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases l
  exacts [err_ht0, err_ht1, err_ht2, err_ht3]

/-- **A few-time top**, searched alone (the signer offers its pairs to layer 0: `ftsOfferM`). -/
theorem fail_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) {c0 : RCache} (h0 : Fresh (ftsCtx pos tops) (ftsShape u) u c0) :
    Pr[fun x => x.1 = none | roRun (searchM (ftsCtx pos tops) (ftsShape u) u) c0] ≤ ENNReal.ofReal (1 / 2 ^ 31) := by
  obtain ⟨a1, a2⟩ := ask_fts pos u h4 h7 tops
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_fts u h7 h4).1
  refine (search2_fail _ (ok_fts u h7 h4).2 a1 a2 f2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases u
  exacts [err_fts4, err_fts5, err_fts6]

/-- **The only search that stops the signer**: the top tree, with the `2 ^ -146` of `BudFTab.table_le`. A failed search below is a failed leaf. -/
theorem fail_sum : wHt 3 + 1 / 2 ^ 146 ≤ (1 / 2 ^ 128 : ℝ) := by
  norm_num [wHt]

end ShrincsGolfCandidate.S2769.Signer
