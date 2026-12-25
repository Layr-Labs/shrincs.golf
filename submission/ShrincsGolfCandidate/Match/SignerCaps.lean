-- Modified 2026-12-18 by Kasimir. Check all changed joins for the paired 2,753-byte layout.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SignerRand
import ShrincsGolfCandidate.Match.SearchCaps
import ShrincsGolfCandidate.Match.SkelScheme
set_option debug.skipKernelTC true

/-!
# The trees of the entry (`SignerCaps.lean`)

The seven shapes use the eighth-nonce caps. Each join is checked separately.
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
theorem jt_big (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 176) (h1 : pT (Fin (ShrincsGolfCandidate.Match.bins b)) m m n ≤ 1023 / 2 ^ (e + 10))
    (h2 : pT (Fin (ShrincsGolfCandidate.Match.bins b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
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
theorem jt_small (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 80) (h1 : pT (Fin (ShrincsGolfCandidate.Match.bins b)) m m n ≤ 1023 / 2 ^ (e + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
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

private theorem nonce (m n : ℕ) (hm : m ≤ 64) (hn : n ≤ m*m) :
    jt (1 / 2 ^ 126) 1 m n ≤ 1 / 2 ^ 106 := by
  refine (jt_zero_tw _ (by positivity) le_rfl m n hm hn).trans ?_
  have h : ((4*m : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (show 4*m ≤ 256 by omega)
  calc
    _ ≤ ((256 : ℝ)^2 * 2^74 + 1) / 2^200 := by gcongr
    _ ≤ _ := by norm_num

private theorem j0_0 : jt (1 / 2 ^ 126) 72 9951 1362260 ≤ 1 / 2 ^ 46 :=
  jt_small 72 9951 1362260 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 72 9951 1362259 4575868997 16693775 607 46 (by decide +kernel))
private theorem j0_1 : jt (1 / 2 ^ 126) 1024 3337 9951 ≤ 1 / 2 ^ 46 :=
  jt_small 1024 3337 9951 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 1024 3337 9950 70385447 15466484 71 46 (by decide +kernel))
private theorem j0_2 : jt (1 / 2 ^ 126) 256 1000 3337 ≤ 1 / 2 ^ 46 :=
  jt_small 256 1000 3337 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 1000 3336 102438070 14818735 75 46 (by decide +kernel))
private theorem j0_3 : jt (1 / 2 ^ 126) 256 582 1000 ≤ 1 / 2 ^ 46 :=
  jt_small 256 582 1000 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 582 999 59208629 13415179 70 46 (by decide +kernel))
private theorem j0_4 : jt (1 / 2 ^ 126) 64 236 582 ≤ 1 / 2 ^ 46 :=
  jt_small 64 236 582 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 64 236 581 120415995 13440694 77 46 (by decide +kernel))
private theorem j0_5 : jt (1 / 2 ^ 126) 32 121 236 ≤ 1 / 2 ^ 46 :=
  jt_small 32 121 236 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 121 235 134240870 12719529 79 46 (by decide +kernel))
private theorem j0_6 : jt (1 / 2 ^ 126) 16 73 121 ≤ 1 / 2 ^ 46 :=
  jt_small 16 73 121 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 73 120 170563749 12549407 83 46 (by decide +kernel))
private theorem j0_7 : jt (1 / 2 ^ 126) 16 63 73 ≤ 1 / 2 ^ 46 :=
  jt_small 16 63 73 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 63 72 144993067 11649654 80 46 (by decide +kernel))

private theorem j1_0 : jt (1 / 2 ^ 126) 90 9599 1013044 ≤ 1 / 2 ^ 44 :=
  jt_small 90 9599 1013044 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 90 9599 1013043 3402800570 16675868 467 44 (by decide +kernel))
private theorem j1_1 : jt (1 / 2 ^ 126) 1024 3277 9599 ≤ 1 / 2 ^ 44 :=
  jt_small 1024 3277 9599 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 1024 3277 9598 68778762 15468395 71 44 (by decide +kernel))
private theorem j1_2 : jt (1 / 2 ^ 126) 256 990 3277 ≤ 1 / 2 ^ 44 :=
  jt_small 256 990 3277 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 990 3276 100724752 14829952 75 44 (by decide +kernel))
private theorem j1_3 : jt (1 / 2 ^ 126) 256 578 990 ≤ 1 / 2 ^ 44 :=
  jt_small 256 578 990 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 578 989 58455519 13439644 69 44 (by decide +kernel))
private theorem j1_4 : jt (1 / 2 ^ 126) 54 217 578 ≤ 1 / 2 ^ 44 :=
  jt_small 54 217 578 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 54 217 577 134548607 13571483 79 44 (by decide +kernel))
private theorem j1_5 : jt (1 / 2 ^ 126) 32 117 217 ≤ 1 / 2 ^ 44 :=
  jt_small 32 117 217 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 117 216 129344583 12586222 78 44 (by decide +kernel))
private theorem j1_6 : jt (1 / 2 ^ 126) 16 71 117 ≤ 1 / 2 ^ 44 :=
  jt_small 16 71 117 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 71 116 165248034 12499309 82 44 (by decide +kernel))
private theorem j1_7 : jt (1 / 2 ^ 126) 32 81 71 ≤ 1 / 2 ^ 44 :=
  jt_small 32 81 71 44 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 81 70 87296846 10351088 73 44 (by decide +kernel))

private theorem j2_0 : jt (1 / 2 ^ 126) 80 10260 1303258 ≤ 1 / 2 ^ 46 :=
  jt_small 80 10260 1303258 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 80 10260 1303257 4191858674 16689770 561 46 (by decide +kernel))
private theorem j2_1 : jt (1 / 2 ^ 126) 1024 3386 10260 ≤ 1 / 2 ^ 46 :=
  jt_small 1024 3386 10260 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 1024 3386 10259 71403710 15486691 71 46 (by decide +kernel))
private theorem j2_2 : jt (1 / 2 ^ 126) 256 1007 3386 ≤ 1 / 2 ^ 46 :=
  jt_small 256 1007 3386 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 1007 3385 103261803 14827949 75 46 (by decide +kernel))
private theorem j2_3 : jt (1 / 2 ^ 126) 256 584 1007 ≤ 1 / 2 ^ 46 :=
  jt_small 256 584 1007 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 584 1006 59469931 13419178 70 46 (by decide +kernel))
private theorem j2_4 : jt (1 / 2 ^ 126) 72 250 584 ≤ 1 / 2 ^ 46 :=
  jt_small 72 250 584 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 72 250 583 111325602 13352381 76 46 (by decide +kernel))
private theorem j2_5 : jt (1 / 2 ^ 126) 32 124 250 ≤ 1 / 2 ^ 46 :=
  jt_small 32 124 250 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 124 249 138002846 12806075 79 46 (by decide +kernel))
private theorem j2_6 : jt (1 / 2 ^ 126) 16 73 124 ≤ 1 / 2 ^ 46 :=
  jt_small 16 73 124 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 73 123 170471554 12592413 83 46 (by decide +kernel))
private theorem j2_7 : jt (1 / 2 ^ 126) 16 63 73 ≤ 1 / 2 ^ 46 :=
  jt_small 16 63 73 46 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 63 72 144993067 11649654 80 46 (by decide +kernel))
private theorem j3_0 : jt (1 / 2 ^ 126) 524288 7260 1 ≤ 1 / 2 ^ 143 :=
  jt_big 524288 7260 1 143 (by decide) (by decide)
    (ckRoot_sound 524288 7260 18193065730498303071 143 (by decide) (by decide +kernel))
    (ckRoot_sound 524288 7258 18193135131734957006 100 (by decide) (by decide +kernel))
private theorem j3_1 : jt (1 / 2 ^ 126) 256 1501 7260 ≤ 1 / 2 ^ 143 :=
  jt_big 256 1501 7260 143 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 1501 7259 183860813 14917295 83 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 256 1499 7259 182895548 14928249 83 100 (by decide +kernel))
private theorem j3_2 : jt (1 / 2 ^ 126) 128 546 1501 ≤ 1 / 2 ^ 143 :=
  jt_big 128 546 1501 143 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 128 546 1500 147331865 13590899 79 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 128 544 1500 146240955 13605394 79 100 (by decide +kernel))
private theorem j3_3 : jt (1 / 2 ^ 126) 36 218 546 ≤ 1 / 2 ^ 143 :=
  jt_big 36 218 546 143 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 36 218 545 233937939 13574407 89 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 36 216 545 231537820 13575766 89 100 (by decide +kernel))
private theorem j3_4 : jt (1 / 2 ^ 126) 32 160 218 ≤ 1 / 2 ^ 143 :=
  jt_big 32 160 218 143 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 160 217 189181835 12399728 84 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 158 217 186762095 12394077 84 100 (by decide +kernel))
private theorem j3_5 : jt (1 / 2 ^ 126) 16 121 160 ≤ 1 / 2 ^ 143 :=
  jt_big 16 121 160 143 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 121 159 284231504 13234628 95 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 16 119 159 279977602 13215328 95 100 (by decide +kernel))
private theorem j3_6 : jt (1 / 2 ^ 126) 32 140 121 ≤ 1 / 2 ^ 143 :=
  jt_big 32 140 121 143 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 140 120 162411620 11381089 81 143 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 138 120 160089565 11368862 81 100 (by decide +kernel))

private theorem j4_0 : jt (1 / 2 ^ 126) 80 9559 1129759 ≤ 1 / 2 ^ 43 :=
  jt_small 80 9559 1129759 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 80 9559 1129758 3944339395 16685611 532 43 (by decide +kernel))
private theorem j4_1 : jt (1 / 2 ^ 126) 1080 3357 9559 ≤ 1 / 2 ^ 43 :=
  jt_small 1080 3357 9559 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 1080 3357 9558 66243072 15475583 70 43 (by decide +kernel))
private theorem j4_2 : jt (1 / 2 ^ 126) 320 1118 3357 ≤ 1 / 2 ^ 43 :=
  jt_small 320 1118 3357 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 320 1118 3356 87652835 14810037 73 43 (by decide +kernel))
private theorem j4_3 : jt (1 / 2 ^ 126) 32 222 1118 ≤ 1 / 2 ^ 43 :=
  jt_small 32 222 1118 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 222 1117 249771881 14736851 92 43 (by decide +kernel))
private theorem j4_4 : jt (1 / 2 ^ 126) 32 117 222 ≤ 1 / 2 ^ 43 :=
  jt_small 32 117 222 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 32 117 221 128785999 12645623 78 43 (by decide +kernel))
private theorem j4_5 : jt (1 / 2 ^ 126) 432 788 1118 ≤ 1 / 2 ^ 43 :=
  jt_small 432 788 1118 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 432 788 1117 43326148 13496170 68 43 (by decide +kernel))
private theorem j4_6 : jt (1 / 2 ^ 126) 432 403 222 ≤ 1 / 2 ^ 43 :=
  jt_small 432 403 222 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 432 403 221 21795815 10516594 65 43 (by decide +kernel))
private theorem j4_7 : jt (1 / 2 ^ 126) 432 319 117 ≤ 1 / 2 ^ 43 :=
  jt_small 432 319 117 43 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.scaledCheck_sound 432 319 116 17122032 8947645 65 43 (by decide +kernel))

-- Each join certificate, including the ones shared by all three owner
-- trees, is converted to the common table scale by this single identity.
private theorem units {x : ℝ} (e k : ℕ) (h : k + e = 200) (a : x ≤ 1 / 2 ^ e) :
    x ≤ (↑(2 ^ k : ℕ) : ℝ) / 2^200 := by
  refine a.trans (le_of_eq ?_)
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_add, h]

private theorem sharedNonce (m n : ℕ) (hm : m ≤ 64) (hn : n ≤ m*m) :
    jt (1 / 2 ^ 126) 1 m n ≤ (↑(2^94 : ℕ) : ℝ) / 2^200 :=
  units 106 94 rfl (nonce m n hm hn)

end certs

open Match2769.Offers (search listErr valid)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)

-- Materialize each distinct subtree once. The same equalities transport
-- the error, shape and address checks to the actual indexed searches.
private def twice (b n : ℕ) (t : Tr) : Tr := .join b n t t
private def tree0 : Tr := twice 72 1362260 (twice 1024 9951 (twice 256 3337 (twice 256 1000 (twice 64 582 (twice 32 236 (twice 16 121 (twice 16 73 (twice 1 63 (.tip 8)))))))))
private theorem tree0_eq : htShape 0 = tree0 := by decide +kernel

private def branch1_0 : Tr := twice 1 9 (.tip 3)
private def branch1_1 : Tr := twice 1 81 (branch1_0)
private def branch1_2 : Tr := twice 32 71 (branch1_1)
private def branch1_3 : Tr := twice 16 117 (branch1_2)
private def branch1_4 : Tr := twice 32 217 (branch1_3)
private def branch1_5 : Tr := twice 54 578 (branch1_4)
private def branch1_6 : Tr := twice 256 990 (branch1_5)
private def branch1_7 : Tr := twice 256 3277 (branch1_6)
private def branch1_8 : Tr := twice 1024 9599 (branch1_7)
private def tree1 : Tr := .join 90 1013044 (branch1_8) (.join 1024 9599 (branch1_7) (.join 256 3277 (branch1_6) (.join 256 990 (branch1_5) (twice 54 578 (twice 32 217 (twice 16 117 (twice 1 71 (branch1_0))))))))
private theorem tree1_eq : htShape 1 = tree1 := by decide +kernel

private def tree2 : Tr := twice 80 1303258 (twice 1024 10260 (twice 256 3386 (twice 256 1007 (twice 72 584 (twice 32 250 (twice 16 124 (twice 16 73 (twice 1 63 (.tip 8)))))))))
private theorem tree2_eq : htShape 2 = tree2 := by decide +kernel

private def branch3_0 : Tr := twice 1 13 (.tip 5)
private def branch3_1 : Tr := twice 1 140 (branch3_0)
private def branch3_2 : Tr := twice 32 121 (branch3_1)
private def branch3_3 : Tr := twice 16 160 (branch3_2)
private def branch3_4 : Tr := twice 32 218 (branch3_3)
private def branch3_5 : Tr := twice 36 546 (branch3_4)
private def branch3_6 : Tr := twice 128 1501 (branch3_5)
private def branch3_7 : Tr := twice 256 7260 (branch3_6)
private def branch3_8 : Tr := .join 36 546 (branch3_4) (.join 32 218 (branch3_3) (.join 16 160 (branch3_2) (twice 1 121 (branch3_0))))
private def branch3_9 : Tr := .join 128 1501 (branch3_8) (twice 36 546 (twice 32 218 (twice 16 160 (twice 1 121 (branch3_0)))))
private def tree3 : Tr := .join 524288 1 (branch3_7) (.join 256 7260 (branch3_9) (twice 128 1501 (twice 36 546 (twice 32 218 (twice 16 160 (twice 1 121 (branch3_0)))))))
private theorem tree3_eq : htShape 3 = tree3 := by decide +kernel

private def tree4 : Tr := twice 80 1129759 (twice 1080 9559 (twice 320 3357 (twice 432 1118 (ownerShape 4))))
private theorem tree4_eq : ftsShape 4 = tree4 := by decide +kernel

private def tree5 : Tr := twice 80 1129759 (twice 1080 9559 (twice 320 3357 (twice 32 1118 (twice 432 222 (ownerShape 5)))))
private theorem tree5_eq : ftsShape 5 = tree5 := by decide +kernel

private def tree6 : Tr := twice 80 1129759 (twice 1080 9559 (twice 320 3357 (twice 32 1118 (twice 32 222 (twice 432 117 (ownerShape 6))))))
private theorem tree6_eq : ftsShape 6 = tree6 := by decide +kernel

/-- One checked table per shape. Each unmatched join is charged even if
its two children have enough room to absorb a twin. -/
theorem err_ht0_list : errF (1 / 2 ^ 126) (shp (htShape 0)) ≤ (listErr 0 : ℝ) := by
  rw [tree0_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(72, 9951, 1362260, 2^154), (1024, 3337, 9951, 2^154), (256, 1000, 3337, 2^154), (256, 582, 1000, 2^154), (64, 236, 582, 2^154), (32, 121, 236, 2^154), (16, 73, 121, 2^154), (16, 63, 73, 2^154), (1, 8, 63, 2^94)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 46 154 rfl j0_0,
        units 46 154 rfl j0_1,
        units 46 154 rfl j0_2,
        units 46 154 rfl j0_3,
        units 46 154 rfl j0_4,
        units 46 154 rfl j0_5,
        units 46 154 rfl j0_6,
        units 46 154 rfl j0_7,
        sharedNonce 8 63 (by decide) (by decide)⟩)
    _ 5823170586240316319788409156266857762428419047424 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem err_ht1_list : errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ (listErr 1 : ℝ) := by
  rw [tree1_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(90, 9599, 1013044, 2^156), (1024, 3277, 9599, 2^156), (256, 990, 3277, 2^156), (256, 578, 990, 2^156), (54, 217, 578, 2^156), (32, 117, 217, 2^156), (16, 71, 117, 2^156), (32, 81, 71, 2^156), (1, 9, 81, 2^94), (1, 9, 71, 2^94), (1, 3, 9, 2^94)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 44 156 rfl j1_0,
        units 44 156 rfl j1_1,
        units 44 156 rfl j1_2,
        units 44 156 rfl j1_3,
        units 44 156 rfl j1_4,
        units 44 156 rfl j1_5,
        units 44 156 rfl j1_6,
        units 44 156 rfl j1_7,
        sharedNonce 9 81 (by decide) (by decide),
        sharedNonce 9 71 (by decide) (by decide),
        sharedNonce 3 9 (by decide) (by decide)⟩)
    _ 22561931526295813814505822832710785908337633394688 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem err_ht2_list : errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ (listErr 2 : ℝ) := by
  rw [tree2_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(80, 10260, 1303258, 2^154), (1024, 3386, 10260, 2^154), (256, 1007, 3386, 2^154), (256, 584, 1007, 2^154), (72, 250, 584, 2^154), (32, 124, 250, 2^154), (16, 73, 124, 2^154), (16, 63, 73, 2^154), (1, 8, 63, 2^94)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 46 154 rfl j2_0,
        units 46 154 rfl j2_1,
        units 46 154 rfl j2_2,
        units 46 154 rfl j2_3,
        units 46 154 rfl j2_4,
        units 46 154 rfl j2_5,
        units 46 154 rfl j2_6,
        units 46 154 rfl j2_7,
        sharedNonce 8 63 (by decide) (by decide)⟩)
    _ 5823170586240316319788409156266857762428419047424 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem err_ht3_list : errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ (listErr 3 : ℝ) := by
  rw [tree3_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(524288, 7260, 1, 2^57), (256, 1501, 7260, 2^57), (128, 546, 1501, 2^57), (36, 218, 546, 2^57), (32, 160, 218, 2^57), (16, 121, 160, 2^57), (32, 140, 121, 2^57), (1, 13, 140, 2^0), (1, 13, 121, 2^0), (1, 5, 13, 2^0)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 143 57 rfl j3_0,
        units 143 57 rfl j3_1,
        units 143 57 rfl j3_2,
        units 143 57 rfl j3_3,
        units 143 57 rfl j3_4,
        units 143 57 rfl j3_5,
        units 143 57 rfl j3_6,
        (jt_zero _ (by positivity) le_rfl 13 140 (by decide) (by decide) (by decide) (by decide)).trans (by norm_num),
        (jt_zero _ (by positivity) le_rfl 13 121 (by decide) (by decide) (by decide) (by decide)).trans (by norm_num),
        (jt_zero _ (by positivity) le_rfl 5 13 (by decide) (by decide) (by decide) (by decide)).trans (by norm_num)⟩)
    _ 14699749183737299253 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem err_fts4_list : errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ (listErr 4 : ℝ) := by
  rw [tree4_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(80, 9559, 1129759, 2^157), (1080, 3357, 9559, 2^157), (320, 1118, 3357, 2^157), (432, 788, 1118, 2^157), (1, 29, 788, 2^94), (1, 6, 29, 2^94), (1, 3, 6, 2^94)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 43 157 rfl j4_0,
        units 43 157 rfl j4_1,
        units 43 157 rfl j4_2,
        units 43 157 rfl j4_5,
        sharedNonce 29 788 (by decide) (by decide),
        sharedNonce 6 29 (by decide) (by decide),
        sharedNonce 3 6 (by decide) (by decide)⟩)
    _ 2740315569995442973850297611742432114474104127488 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem err_fts5_list : errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ (listErr 5 : ℝ) := by
  rw [tree5_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(80, 9559, 1129759, 2^157), (1080, 3357, 9559, 2^157), (320, 1118, 3357, 2^157), (32, 222, 1118, 2^157), (432, 403, 222, 2^157), (1, 21, 403, 2^94), (1, 5, 21, 2^94), (1, 3, 5, 2^94)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 43 157 rfl j4_0,
        units 43 157 rfl j4_1,
        units 43 157 rfl j4_2,
        units 43 157 rfl j4_3,
        units 43 157 rfl j4_6,
        sharedNonce 21 403 (by decide) (by decide),
        sharedNonce 5 21 (by decide) (by decide),
        sharedNonce 3 5 (by decide) (by decide)⟩)
    _ 5663318844657248812476055827574399606405199822848 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem err_fts6_list : errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ (listErr 6 : ℝ) := by
  rw [tree6_eq]
  refine (errF_le (1 / 2 ^ 126)
    [(80, 9559, 1129759, 2^157), (1080, 3357, 9559, 2^157), (320, 1118, 3357, 2^157), (32, 222, 1118, 2^157), (32, 117, 222, 2^157), (432, 319, 117, 2^157), (1, 18, 319, 2^94), (1, 5, 18, 2^94), (1, 3, 5, 2^94)] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨units 43 157 rfl j4_0,
        units 43 157 rfl j4_1,
        units 43 157 rfl j4_2,
        units 43 157 rfl j4_3,
        units 43 157 rfl j4_4,
        units 43 157 rfl j4_7,
        sharedNonce 18 319 (by decide) (by decide),
        sharedNonce 5 18 (by decide) (by decide),
        sharedNonce 3 5 (by decide) (by decide)⟩)
    _ 11509325393980860489727572259238334590267391213568 (by decide +kernel)).trans ?_
  norm_num [listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]

theorem list_error (i : Nat) (hi : i < 7) :
    errF (1 / 2 ^ 126) (shp (search i)) ≤ (listErr i : ℝ) := by
  interval_cases i
  exacts [err_ht0_list, err_ht1_list, err_ht2_list, err_ht3_list, err_fts4_list, err_fts5_list, err_fts6_list]

private theorem biased_list {x : ℝ} {i e : Nat} (h : x ≤ (listErr i : ℝ))
    (he : Match2769.Offers.penalty * listErr i ≤ 1 / 2^e) : bound * x ≤ 1 / 2^e := by
  refine (mul_le_mul_of_nonneg_left h (by norm_num [bound])).trans ?_
  unfold Match2769.Offers.penalty at he
  unfold bound
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 he

theorem err_ht0 : bound * errF (1 / 2 ^ 126) (shp (htShape 0)) ≤ 1 / 2 ^ 37 :=
  biased_list err_ht0_list (by decide +kernel)

theorem err_ht1 : bound * errF (1 / 2 ^ 126) (shp (htShape 1)) ≤ 1 / 2 ^ 36 :=
  biased_list err_ht1_list (by decide +kernel)

theorem err_ht2 : bound * errF (1 / 2 ^ 126) (shp (htShape 2)) ≤ 1 / 2 ^ 37 :=
  biased_list err_ht2_list (by decide +kernel)

theorem err_ht3 : bound * errF (1 / 2 ^ 126) (shp (htShape 3)) ≤ 1 / 2 ^ 136 :=
  biased_list err_ht3_list (by decide +kernel)

theorem err_fts4 : bound * errF (1 / 2 ^ 126) (shp (ftsShape 4)) ≤ 1 / 2 ^ 39 :=
  biased_list err_fts4_list (by decide +kernel)

theorem err_fts5 : bound * errF (1 / 2 ^ 126) (shp (ftsShape 5)) ≤ 1 / 2 ^ 38 :=
  biased_list err_fts5_list (by decide +kernel)

theorem err_fts6 : bound * errF (1 / 2 ^ 126) (shp (ftsShape 6)) ≤ 1 / 2 ^ 37 :=
  biased_list err_fts6_list (by decide +kernel)

/-! ### Shapes -/

/-- All nonces fit the step field. -/
def nCapLo (_lo : Nat) : Nat := 128

/-- Everything that a shape must satisfy; nonce nodes have heights from `lo` to `hi`. -/
def okb (lo hi : Nat) : Tr → Nat → Bool
  | .tip r, k => decide (0 < r ∧ r ≤ nCapLo lo) && decide (lo ≤ k) && decide (k ≤ hi)
  | .join b n l r, k => decide (0 < k) && decide (lo ≤ k) && decide (0 < b ∧ b ∣ MERKLE_RADIX ∧ l.cap ≤ Match2769.LMAX ∧ n ≤ l.cap*r.cap) && decide (0 < n) && decide (0 < l.cap) && decide (l.cap = r.cap) &&
      okb lo hi l (k - 1) && okb lo hi r (k - 1)

theorem okb_sound {lo hi : Nat} : ∀ {t : Tr} {k : Nat}, okb lo hi t k = true → Fits t k ∧ WFt t ∧ valid t = true ∧
    ∀ i j i' n, At t k i j i' n → lo ≤ j ∧ n < nCapLo lo ∧ (hi < j → n = 0)
  | .tip r, k, e => by
    simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at e
    refine ⟨trivial, trivial, by simp [valid, e.1.1.1], fun i j i' n g => ?_⟩
    obtain ⟨rfl, rfl, g⟩ := g
    omega
  | .join b n l r, k, e => by
    simp only [okb, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := e
    obtain ⟨l1, l2, l3, l4⟩ := okb_sound e7
    obtain ⟨r1, r2, r3, r4⟩ := okb_sound e8
    refine ⟨⟨e1, l1, r1⟩, ⟨e4, e5, e6, l2, r2⟩, by
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨e3.1, e3.2.1, e4, e6, e3.2.2⟩, l3⟩, r3⟩, fun i j i' n g => ?_⟩
    rcases g with ⟨rfl, rfl, rfl⟩ | g | g
    exacts [⟨e2, by unfold nCapLo; norm_num, fun _ => rfl⟩, l4 _ _ _ _ g, r4 _ _ _ _ g]

theorem ok_ht : ∀ l < 4, okb 0 1 (htShape l) (htHeight l) = true ∧ 0 < (htShape l).hard := by
  intro l hl
  interval_cases l
  · rw [tree0_eq]; decide +kernel
  · rw [tree1_eq]; decide +kernel
  · rw [tree2_eq]; decide +kernel
  · rw [tree3_eq]; decide +kernel
theorem ok_fts : ∀ u < 7, 4 ≤ u → okb 0 0 (ftsShape u) (u + 3) = true ∧ 0 < (ftsShape u).hard := by
  intro l hl h4
  interval_cases l
  · rw [tree4_eq]; decide +kernel
  · rw [tree5_eq]; decide +kernel
  · rw [tree6_eq]; decide +kernel

theorem idx_lt {t : Tr} {k j i n : Nat} (hf : Fits t k) (hk : k ≤ 10) (g : At t k 0 j i n) : j ≤ 10 ∧ i < 4096 := by
  obtain ⟨g1, g2⟩ := g.anc hf
  refine ⟨by omega, ((Nat.div_eq_zero_iff_lt (by positivity)).1 g2).trans_le ?_⟩
  exact (Nat.pow_le_pow_right (by norm_num) (by omega : k - j ≤ 10)).trans (by norm_num)

def htSites (l : Nat) : Tr → Nat → Nat → Bool
  | .tip _, k, i => decide (k = 0 ∧ i < htDeep l ∨ k = 1 ∧ htDeep l ≤ 2*i)
  | .join _ _ tl tr, k, i =>
    decide (0 < k ∧ (k = 1 → 2*i < htDeep l)) &&
      htSites l tl (k-1) (2*i) && htSites l tr (k-1) (2*i+1)

theorem htSites_ok : ∀ l < 4, htSites l (htShape l) (htHeight l) 0 = true := by
  intro l hl
  interval_cases l
  · rw [tree0_eq]; decide +kernel
  · rw [tree1_eq]; decide +kernel
  · rw [tree2_eq]; decide +kernel
  · rw [tree3_eq]; decide +kernel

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

private def fOwner (k i : Nat) := if k = 0 then i / 8 else if k = 1 then i / 4 else if k = 2 then i / 2 else if k = 3 then i else 0
private def fIdx (k i : Nat) := if k = 0 then i % 8 else if k = 1 then i % 4 else if k = 2 then i % 2 else if k = 3 then 0 else i
private def fDepth (k : Nat) := if k < 4 then 3 - k else k - 4

private theorem fAddr (pos : Nat) (tops : List (Node × Node)) (ds : List Nat)
    (k i n : Nat) (a b : Node) (hn : 0 < k → n = 0) :
    (ftsCtx pos tops ds).ask k i n a b =
    wireCircuit 1 (by decide) (if k < 4 then 5 else 6) 0 (bgsWord1 pos 0 (fOwner k i))
      (fIdx k i) (fDepth k) n [a, b] := by
  match k with
  | 0 => rfl
  | 1 | 2 | 3 | _ + 4 => rw [hn (by omega)]; rfl

theorem ask_fts (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7) (tops : List (Node × Node)) (ds : List Nat) :
    AskInjAt (ftsCtx pos tops ds) (ftsShape u) (u+3) 0 ∧ Fits (ftsShape u) (u+3) := by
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
  | 0 => 1 / 2 ^ 37 | 1 => 1 / 2 ^ 36 | 2 => 1 / 2 ^ 37 | _ => 1 / 2 ^ 136

/-- Two-phase HT failure. Only tree 3 invokes this search in the signer. -/
theorem fail_ht (l tree : Nat) (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List (List Node))
    {c0 : RCache} (h0 : Fresh (htCtx l tree nds) (htShape l) (htHeight l) c0) :
    Pr[fun x => x.1 = none | roRun (searchM (htCtx l tree nds) (htShape l) (htHeight l)) c0] ≤
      ENNReal.ofReal (wHt l) := by
  obtain ⟨a1, a2⟩ := ask_ht l tree hl ht nds
  obtain ⟨_, _, f3, _⟩ := okb_sound (ok_ht l hl).1
  refine (search2_fail_modular _ (fun _ _ _ => rfl) (ok_ht l hl).2 a1 a2 f3 h0).trans (ENNReal.ofReal_le_ofReal ?_)
  interval_cases l
  exacts [err_ht0, err_ht1, err_ht2, err_ht3]

theorem fail_sum : wHt 3 + 1 / 2 ^ 146 ≤ (1 / 2 ^ 128 : ℝ) := by
  norm_num [wHt]

end ShrincsGolfCandidate.S2769.Signer
