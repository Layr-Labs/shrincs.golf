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

theorem s0_0 : jt (1 / 2 ^ 126) 6 7549 871445 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7549 871445 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7549 871444 850386 4076 501 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1471 7549 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1471 7549 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1471 7548 37914 3752 65 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 8 694 1471 ≤ 1 / 2 ^ 40 :=
  jt_small 8 694 1471 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 694 1470 17726 3371 54 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 358 694 ≤ 1 / 2 ^ 40 :=
  jt_small 7 358 694 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 358 693 20473 3194 55 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 198 358 ≤ 1 / 2 ^ 40 :=
  jt_small 6 198 358 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 198 357 25226 3066 58 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 121 198 ≤ 1 / 2 ^ 40 :=
  jt_small 5 121 198 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 121 197 33864 3002 63 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 5 104 121 ≤ 1 / 2 ^ 40 :=
  jt_small 5 104 121 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 104 120 28838 2773 60 40 (by decide +kernel))
theorem s0_z104 : jt (1 / 2 ^ 126) 0 12 104 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 104 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7737 912607 ≤ 1 / 2 ^ 46 :=
  jt_small 6 7737 912607 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7737 912606 616898 4088 352 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1488 7737 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1488 7737 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1488 7736 33568 3835 40 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 8 693 1488 ≤ 1 / 2 ^ 46 :=
  jt_small 8 693 1488 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 693 1487 16590 3448 40 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 355 693 ≤ 1 / 2 ^ 46 :=
  jt_small 7 355 693 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 355 692 18398 3295 40 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 196 355 ≤ 1 / 2 ^ 46 :=
  jt_small 6 196 355 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 196 354 20316 3230 40 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 4 89 196 ≤ 1 / 2 ^ 46 :=
  jt_small 4 89 196 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 89 195 36900 3332 40 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 70 89 ≤ 1 / 2 ^ 46 :=
  jt_small 4 70 89 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 70 88 29023 2979 40 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 67 70 ≤ 1 / 2 ^ 46 :=
  jt_small 4 67 70 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 67 69 27779 2857 40 46 (by decide +kernel))
theorem s1_z67 : jt (1 / 2 ^ 126) 0 10 67 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s1_z70 : jt (1 / 2 ^ 126) 0 10 70 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 70 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 5 6520 1288176 ≤ 1 / 2 ^ 51 :=
  jt_small 5 6520 1288176 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 6520 1288175 1039725 4091 579 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 1940 6520 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1940 6520 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1940 6519 20317 3782 40 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 8 785 1940 ≤ 1 / 2 ^ 51 :=
  jt_small 8 785 1940 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 785 1939 19073 3512 40 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 377 785 ≤ 1 / 2 ^ 51 :=
  jt_small 7 377 785 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 377 784 19635 3321 40 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 204 377 ≤ 1 / 2 ^ 51 :=
  jt_small 6 204 377 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 204 376 21145 3230 40 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 121 204 ≤ 1 / 2 ^ 51 :=
  jt_small 5 121 204 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 121 203 25209 3156 40 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 4 79 121 ≤ 1 / 2 ^ 51 :=
  jt_small 4 79 121 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 79 120 32754 3119 40 51 (by decide +kernel))
theorem s2_z79 : jt (1 / 2 ^ 126) 0 10 79 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 10 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1756 7183 ≤ 1 / 2 ^ 140 :=
  jt_big 8 1756 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1756 7182 28427 3910 64 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1754 7182 28427 3910 64 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 730 1756 ≤ 1 / 2 ^ 140 :=
  jt_big 7 730 1756 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 730 1755 23787 3688 61 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 728 1755 23787 3688 61 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 403 730 ≤ 1 / 2 ^ 140 :=
  jt_big 6 403 730 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 403 729 26426 3494 63 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 401 729 26426 3494 63 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 208 403 ≤ 1 / 2 ^ 140 :=
  jt_big 4 208 403 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 208 402 55071 3505 81 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 206 402 55071 3505 81 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 176 208 ≤ 1 / 2 ^ 140 :=
  jt_big 4 176 208 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 176 207 46733 3277 76 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 174 207 46733 3277 76 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 169 176 ≤ 1 / 2 ^ 140 :=
  jt_big 4 169 176 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 169 175 44907 3214 75 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 167 175 44907 3214 75 100 (by decide +kernel))
theorem s3_z169 : jt (1 / 2 ^ 126) 0 15 169 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 15 169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z176 : jt (1 / 2 ^ 126) 0 15 176 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 15 176 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6380 619301 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6380 619301 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6380 619300 498725 4087 288 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 1902 6380 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1902 6380 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1902 6379 19820 3791 40 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1080 1902 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1080 1902 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1080 1901 11593 3507 40 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 161 1080 ≤ 1 / 2 ^ 36 :=
  jt_small 4 161 1080 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 161 1079 67085 3801 57 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 81 161 ≤ 1 / 2 ^ 36 :=
  jt_small 4 81 161 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 81 160 33583 3274 40 36 (by decide +kernel))
theorem s4_z81 : jt (1 / 2 ^ 126) 0 34 81 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 34 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_z161 : jt (1 / 2 ^ 126) 0 34 161 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 34 161 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_z1080 : jt (1 / 2 ^ 126) 0 34 1080 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 34 1080 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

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
  refine (errF_le (1 / 2 ^ 126) [(6, 7549, 871445, 1461501637330902918203684832716283019655932542976), (8, 1471, 7549, 1461501637330902918203684832716283019655932542976), (8, 694, 1471, 1461501637330902918203684832716283019655932542976), (7, 358, 694, 1461501637330902918203684832716283019655932542976), (6, 198, 358, 1461501637330902918203684832716283019655932542976), (5, 121, 198, 1461501637330902918203684832716283019655932542976), (5, 104, 121, 1461501637330902918203684832716283019655932542976), (0, 12, 104, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z104.trans (by norm_num)⟩) _ 185610707941024670611867973754967943496303432958080 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht1 : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7737, 912607, 22835963083295358096932575511191922182123945984), (8, 1488, 7737, 22835963083295358096932575511191922182123945984), (8, 693, 1488, 22835963083295358096932575511191922182123945984), (7, 355, 693, 22835963083295358096932575511191922182123945984), (6, 196, 355, 22835963083295358096932575511191922182123945984), (4, 89, 196, 22835963083295358096932575511191922182123945984), (4, 70, 89, 22835963083295358096932575511191922182123945984), (4, 67, 70, 22835963083295358096932575511191922182123945984), (0, 10, 67, 1), (0, 10, 70, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z67.trans (by norm_num), s1_z70.trans (by norm_num)⟩) _ 5640482881573953449942346151264404778984614658296 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht2 : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(5, 6520, 1288176, 713623846352979940529142984724747568191373312), (9, 1940, 6520, 713623846352979940529142984724747568191373312), (8, 785, 1940, 713623846352979940529142984724747568191373312), (7, 377, 785, 713623846352979940529142984724747568191373312), (6, 204, 377, 713623846352979940529142984724747568191373312), (5, 121, 204, 713623846352979940529142984724747568191373312), (4, 79, 121, 713623846352979940529142984724747568191373312), (0, 10, 79, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z79.trans (by norm_num)⟩) _ 90630228486828452447201159060042941160304410752 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht3 : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (8, 1756, 7183, 1152921504606846976), (7, 730, 1756, 1152921504606846976), (6, 403, 730, 1152921504606846976), (4, 208, 403, 1152921504606846976), (4, 176, 208, 1152921504606846976), (4, 169, 176, 1152921504606846976), (0, 15, 169, 1), (0, 15, 176, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z169.trans (by norm_num), s3_z176.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts4 : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6380, 619301, 23384026197294446691258957323460528314494920687616), (9, 1902, 6380, 23384026197294446691258957323460528314494920687616), (9, 1080, 1902, 23384026197294446691258957323460528314494920687616), (4, 161, 1080, 23384026197294446691258957323460528314494920687616), (4, 81, 161, 23384026197294446691258957323460528314494920687616), (0, 34, 81, 1), (0, 34, 161, 1), (0, 34, 1080, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z81.trans (by norm_num), s4_z161.trans (by norm_num), s4_z1080.trans (by norm_num)⟩) _ 163688183381061126838812701264223698201464444813320 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts5 : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6380, 619301, 23384026197294446691258957323460528314494920687616), (9, 1902, 6380, 23384026197294446691258957323460528314494920687616), (9, 1080, 1902, 23384026197294446691258957323460528314494920687616), (4, 161, 1080, 23384026197294446691258957323460528314494920687616), (4, 81, 161, 23384026197294446691258957323460528314494920687616), (0, 34, 81, 1), (0, 34, 161, 1), (0, 34, 1080, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z81.trans (by norm_num), s4_z161.trans (by norm_num), s4_z1080.trans (by norm_num)⟩) _ 350760392959416700368884359851907924717423810314256 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts6 : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6380, 619301, 23384026197294446691258957323460528314494920687616), (9, 1902, 6380, 23384026197294446691258957323460528314494920687616), (9, 1080, 1902, 23384026197294446691258957323460528314494920687616), (4, 161, 1080, 23384026197294446691258957323460528314494920687616), (4, 81, 161, 23384026197294446691258957323460528314494920687616), (0, 34, 81, 1), (0, 34, 161, 1), (0, 34, 1080, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_z81.trans (by norm_num), s4_z161.trans (by norm_num), s4_z1080.trans (by norm_num)⟩) _ 724904812116127847429027677027276377749342541316128 (by decide +kernel)).trans ?_
  norm_num

/-- Failure per tree of layer `l`. -/
noncomputable def wHt : Nat → ℝ | 0 => 1 / 2 ^ 33 | 1 => 1 / 2 ^ 38 | 2 => 1 / 2 ^ 44 | _ => 1 / 2 ^ 132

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
