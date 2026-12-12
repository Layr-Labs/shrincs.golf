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

theorem s0_0 : jt (1 / 2 ^ 126) 6 7526 875050 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7526 875050 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7526 875049 955862 4072 467 40 (by decide +kernel))
theorem s0_1 : jt (1 / 2 ^ 126) 8 1460 7526 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1460 7526 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1460 7525 36069 3780 84 40 (by decide +kernel))
theorem s0_2 : jt (1 / 2 ^ 126) 9 962 1460 ≤ 1 / 2 ^ 40 :=
  jt_small 9 962 1460 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 962 1459 10557 3392 61 40 (by decide +kernel))
theorem s0_3 : jt (1 / 2 ^ 126) 7 404 962 ≤ 1 / 2 ^ 40 :=
  jt_small 7 404 962 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 404 961 22166 3361 73 40 (by decide +kernel))
theorem s0_4 : jt (1 / 2 ^ 126) 6 201 404 ≤ 1 / 2 ^ 40 :=
  jt_small 6 201 404 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 201 403 24521 3164 75 40 (by decide +kernel))
theorem s0_5 : jt (1 / 2 ^ 126) 5 112 201 ≤ 1 / 2 ^ 40 :=
  jt_small 5 112 201 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 112 200 29901 3051 44 40 (by decide +kernel))
theorem s0_6 : jt (1 / 2 ^ 126) 5 92 112 ≤ 1 / 2 ^ 40 :=
  jt_small 5 92 112 40 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 92 111 24322 2777 41 40 (by decide +kernel))
theorem s0_z92 : jt (1 / 2 ^ 126) 0 10 92 ≤ 30223145490365729367654401 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 10 92 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_0 : jt (1 / 2 ^ 126) 6 7603 892151 ≤ 1 / 2 ^ 46 :=
  jt_small 6 7603 892151 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 7603 892150 988727 4071 483 46 (by decide +kernel))
theorem s1_1 : jt (1 / 2 ^ 126) 8 1471 7603 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1471 7603 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1471 7602 36917 3771 48 46 (by decide +kernel))
theorem s1_2 : jt (1 / 2 ^ 126) 9 972 1471 ≤ 1 / 2 ^ 46 :=
  jt_small 9 972 1471 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 972 1470 10862 3359 40 46 (by decide +kernel))
theorem s1_3 : jt (1 / 2 ^ 126) 7 409 972 ≤ 1 / 2 ^ 46 :=
  jt_small 7 409 972 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 409 971 22831 3344 40 46 (by decide +kernel))
theorem s1_4 : jt (1 / 2 ^ 126) 6 205 409 ≤ 1 / 2 ^ 46 :=
  jt_small 6 205 409 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 205 408 25459 3148 41 46 (by decide +kernel))
theorem s1_5 : jt (1 / 2 ^ 126) 5 116 205 ≤ 1 / 2 ^ 46 :=
  jt_small 5 116 205 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 116 204 31467 3042 45 46 (by decide +kernel))
theorem s1_6 : jt (1 / 2 ^ 126) 4 72 116 ≤ 1 / 2 ^ 46 :=
  jt_small 4 72 116 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 72 115 41015 3047 50 46 (by decide +kernel))
theorem s1_7 : jt (1 / 2 ^ 126) 4 63 72 ≤ 1 / 2 ^ 46 :=
  jt_small 4 63 72 46 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 63 71 35400 2838 47 46 (by decide +kernel))
theorem s1_z63 : jt (1 / 2 ^ 126) 0 9 63 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 63 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s1_z72 : jt (1 / 2 ^ 126) 0 9 72 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 72 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s2_0 : jt (1 / 2 ^ 126) 6 9147 1293503 ≤ 1 / 2 ^ 51 :=
  jt_small 6 9147 1293503 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 9147 1293502 1199924 4075 586 51 (by decide +kernel))
theorem s2_1 : jt (1 / 2 ^ 126) 9 2274 9147 ≤ 1 / 2 ^ 51 :=
  jt_small 9 2274 9147 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 2274 9146 26023 3763 76 51 (by decide +kernel))
theorem s2_2 : jt (1 / 2 ^ 126) 9 1188 2274 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1188 2274 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1188 2273 13479 3467 65 51 (by decide +kernel))
theorem s2_3 : jt (1 / 2 ^ 126) 7 450 1188 ≤ 1 / 2 ^ 51 :=
  jt_small 7 450 1188 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 450 1187 25637 3387 76 51 (by decide +kernel))
theorem s2_4 : jt (1 / 2 ^ 126) 6 216 450 ≤ 1 / 2 ^ 51 :=
  jt_small 6 216 450 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 216 449 27292 3167 77 51 (by decide +kernel))
theorem s2_5 : jt (1 / 2 ^ 126) 5 120 216 ≤ 1 / 2 ^ 51 :=
  jt_small 5 120 216 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 5 120 215 32834 3057 81 51 (by decide +kernel))
theorem s2_6 : jt (1 / 2 ^ 126) 4 75 120 ≤ 1 / 2 ^ 51 :=
  jt_small 4 75 120 51 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 75 119 42945 3059 89 51 (by decide +kernel))
theorem s2_z75 : jt (1 / 2 ^ 126) 0 9 75 ≤ 24480747847196240787800065 / 2 ^ 200 :=
  (jt_zero_tw _ (by positivity) le_rfl 9 75 (by norm_num) (by norm_num)).trans (by norm_num)
theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1492 7183 ≤ 1 / 2 ^ 140 :=
  jt_big 8 1492 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1492 7182 44451 3642 52 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1490 7182 44220 3645 52 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 543 1492 ≤ 1 / 2 ^ 140 :=
  jt_big 7 543 1492 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 543 1491 35657 3319 47 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 541 1491 35387 3323 47 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 274 543 ≤ 1 / 2 ^ 140 :=
  jt_big 6 274 543 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 274 542 38640 3129 49 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 272 542 38261 3131 49 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 134 274 ≤ 1 / 2 ^ 140 :=
  jt_big 4 134 274 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 134 273 78615 3381 71 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 132 273 77554 3378 70 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 115 134 ≤ 1 / 2 ^ 140 :=
  jt_big 4 115 134 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 115 133 65591 3172 64 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 113 133 64557 3166 63 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 112 115 ≤ 1 / 2 ^ 140 :=
  jt_big 4 112 115 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 112 114 63478 3123 62 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 110 114 62446 3117 62 100 (by decide +kernel))
theorem s3_z112 : jt (1 / 2 ^ 126) 0 12 112 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 112 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z115 : jt (1 / 2 ^ 126) 0 12 115 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 115 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s4_0 : jt (1 / 2 ^ 126) 6 6308 605421 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6308 605421 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 6308 605420 920221 4061 450 36 (by decide +kernel))
theorem s4_1 : jt (1 / 2 ^ 126) 9 1891 6308 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1891 6308 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1891 6307 20689 3745 40 36 (by decide +kernel))
theorem s4_2 : jt (1 / 2 ^ 126) 9 1077 1891 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1077 1891 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 9 1077 1890 11694 3490 40 36 (by decide +kernel))
theorem s4_3 : jt (1 / 2 ^ 126) 4 156 1077 ≤ 1 / 2 ^ 36 :=
  jt_small 4 156 1077 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 156 1076 91344 3702 78 36 (by decide +kernel))
theorem s4_4 : jt (1 / 2 ^ 126) 4 75 156 ≤ 1 / 2 ^ 36 :=
  jt_small 4 75 156 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 75 155 42568 3171 51 36 (by decide +kernel))
theorem s4_t75 : jt (1 / 2 ^ 126) 4 156 75 ≤ 1 / 2 ^ 80 :=
  jt_small 4 156 75 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 156 74 83985 3171 114 80 (by decide +kernel))
theorem s4_t156 : jt (1 / 2 ^ 126) 4 156 156 ≤ 1 / 2 ^ 80 :=
  jt_small 4 156 156 80 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 156 155 86927 3310 116 80 (by decide +kernel))
theorem s4_t1077 : jt (1 / 2 ^ 126) 4 156 1077 ≤ 1 / 2 ^ 36 :=
  jt_small 4 156 1077 36 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 156 1076 91336 3701 118 36 (by decide +kernel))

end certs

/-! ### Shapes -/

/-- Bound of a nonce at height `lo`: at height 0 (owner roots of a few-time top) it lies in `idx1`, above in the 7-bit `step` field. -/
def nCapLo (lo : Nat) : Nat := if lo = 0 then 256 else 128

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
    exacts [⟨e2, by unfold nCapLo; split <;> norm_num, fun _ => rfl⟩, l4 _ _ _ _ g, r4 _ _ _ _ g]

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
  replace u2 := lt_of_lt_of_eq u2 (show nCapLo 1 = 128 by decide)
  replace v2 := lt_of_lt_of_eq v2 (show nCapLo 1 = 128 by decide)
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
  replace u2 := lt_of_lt_of_eq u2 (show nCapLo 0 = 256 by decide)
  replace v2 := lt_of_lt_of_eq v2 (show nCapLo 0 = 256 by decide)
  obtain ⟨w1, w2⟩ := idx_lt f1 (by omega) g
  obtain ⟨x1, x2⟩ := idx_lt f1 (by omega) g'
  have bl : ∀ x y z, bgsWord1 x y z < 2 ^ 64 := fun x y z => by
    have := Nat.mod_lt x (show 0 < 2 ^ 40 by norm_num); have := Nat.mod_lt y (show 0 < 2 ^ 8 by norm_num); have := Nat.mod_lt z (show 0 < 2 ^ 16 by norm_num)
    unfold bgsWord1; omega
  simp only [ftsCtx, wireRootN, wireBgsMerkle] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨_, _, _, e0, rfl, _, _, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    unfold bgsWord1 at e0
    exact ⟨by omega, by omega, rfl, e2.1, e2.2⟩
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by omega) x2 (by decide) (by omega) (by decide) (by decide) (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 (by omega) (by omega) (by decide) (by decide) (by decide) (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · obtain ⟨_, _, _, _, rfl, e1, _, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 x2 (by omega) (by omega) (by decide) (by decide) (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    exact ⟨by omega, rfl, by rw [u3 (by omega), v3 (by omega)], e2.1, e2.2⟩

/-! ### Failure per tree -/


theorem err_ht0 : errF (1 / 2 ^ 126) (shp (htShape 0)) ≤ 1 / 2 ^ 33 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7526, 875050, 1461501637330902918203684832716283019655932542976), (8, 1460, 7526, 1461501637330902918203684832716283019655932542976), (9, 962, 1460, 1461501637330902918203684832716283019655932542976), (7, 404, 962, 1461501637330902918203684832716283019655932542976), (6, 201, 404, 1461501637330902918203684832716283019655932542976), (5, 112, 201, 1461501637330902918203684832716283019655932542976), (5, 92, 112, 1461501637330902918203684832716283019655932542976), (0, 10, 92, 30223145490365729367654401)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s0_0.trans (by norm_num), s0_1.trans (by norm_num), s0_2.trans (by norm_num), s0_3.trans (by norm_num), s0_4.trans (by norm_num), s0_5.trans (by norm_num), s0_6.trans (by norm_num), s0_z92.trans (by norm_num)⟩) _ 185610707941024670611871842317590710309662492721280 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht1 : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 38 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 7603, 892151, 22835963083295358096932575511191922182123945984), (8, 1471, 7603, 22835963083295358096932575511191922182123945984), (9, 972, 1471, 22835963083295358096932575511191922182123945984), (7, 409, 972, 22835963083295358096932575511191922182123945984), (6, 205, 409, 22835963083295358096932575511191922182123945984), (5, 116, 205, 22835963083295358096932575511191922182123945984), (4, 72, 116, 22835963083295358096932575511191922182123945984), (4, 63, 72, 22835963083295358096932575511191922182123945984), (0, 9, 63, 24480747847196240787800065), (0, 9, 72, 24480747847196240787800065)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s1_0.trans (by norm_num), s1_1.trans (by norm_num), s1_2.trans (by norm_num), s1_3.trans (by norm_num), s1_4.trans (by norm_num), s1_5.trans (by norm_num), s1_6.trans (by norm_num), s1_7.trans (by norm_num), s1_z63.trans (by norm_num), s1_z72.trans (by norm_num)⟩) _ 5640482881573953449948417376730509446699989074168 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht2 : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 44 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 9147, 1293503, 713623846352979940529142984724747568191373312), (9, 2274, 9147, 713623846352979940529142984724747568191373312), (9, 1188, 2274, 713623846352979940529142984724747568191373312), (7, 450, 1188, 713623846352979940529142984724747568191373312), (6, 216, 450, 713623846352979940529142984724747568191373312), (5, 120, 216, 713623846352979940529142984724747568191373312), (4, 75, 120, 713623846352979940529142984724747568191373312), (0, 9, 75, 24480747847196240787800065)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s2_0.trans (by norm_num), s2_1.trans (by norm_num), s2_2.trans (by norm_num), s2_3.trans (by norm_num), s2_4.trans (by norm_num), s2_5.trans (by norm_num), s2_6.trans (by norm_num), s2_z75.trans (by norm_num)⟩) _ 90630228486828452450334694784484059981142818944 (by decide +kernel)).trans ?_
  norm_num
theorem err_ht3 : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 132 := by
  refine (errF_le (1 / 2 ^ 126) [(19, 7183, 1, 1152921504606846976), (8, 1492, 7183, 1152921504606846976), (7, 543, 1492, 1152921504606846976), (6, 274, 543, 1152921504606846976), (4, 134, 274, 1152921504606846976), (4, 115, 134, 1152921504606846976), (4, 112, 115, 1152921504606846976), (0, 12, 112, 1), (0, 12, 115, 1)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_0.trans (by norm_num), s3_1.trans (by norm_num), s3_2.trans (by norm_num), s3_3.trans (by norm_num), s3_4.trans (by norm_num), s3_5.trans (by norm_num), s3_6.trans (by norm_num), s3_z112.trans (by norm_num), s3_z115.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts4 : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6308, 605421, 23384026197294446691258957323460528314494920687616), (9, 1891, 6308, 23384026197294446691258957323460528314494920687616), (9, 1077, 1891, 23384026197294446691258957323460528314494920687616), (4, 156, 1077, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (4, 156, 75, 1329227995784915872903807060280344576), (4, 156, 156, 1329227995784915872903807060280344576), (4, 156, 1077, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1077.trans (by norm_num)⟩) _ 350760392959416700368884359851907924717423810314240 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts5 : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6308, 605421, 23384026197294446691258957323460528314494920687616), (9, 1891, 6308, 23384026197294446691258957323460528314494920687616), (9, 1077, 1891, 23384026197294446691258957323460528314494920687616), (4, 156, 1077, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (4, 156, 75, 1329227995784915872903807060280344576), (4, 156, 156, 1329227995784915872903807060280344576), (4, 156, 1077, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1077.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num
theorem err_fts6 : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ 1 / 2 ^ 31 := by
  refine (errF_le (1 / 2 ^ 126) [(6, 6308, 605421, 23384026197294446691258957323460528314494920687616), (9, 1891, 6308, 23384026197294446691258957323460528314494920687616), (9, 1077, 1891, 23384026197294446691258957323460528314494920687616), (4, 156, 1077, 23384026197294446691258957323460528314494920687616), (4, 75, 156, 23384026197294446691258957323460528314494920687616), (4, 156, 75, 1329227995784915872903807060280344576), (4, 156, 156, 1329227995784915872903807060280344576), (4, 156, 1077, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s4_0.trans (by norm_num), s4_1.trans (by norm_num), s4_2.trans (by norm_num), s4_3.trans (by norm_num), s4_4.trans (by norm_num), s4_t75.trans (by norm_num), s4_t156.trans (by norm_num), s4_t1077.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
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
