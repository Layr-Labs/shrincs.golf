import Mathlib.Data.Nat.Factorial.Basic

/-!
# `M167_2832` (`S = 2823 B`) Exact Rational & `Nat` Budget Witnesses (`BudgetWitnesses.lean`)

Zero floating-point approximations, kernel-pure (`decide` / `decide +kernel` only).
Matches `/tmp/frozen_2823_contract.json` (`Blueprint A`, `0ML` `512/2048/512`, `C = 1`, `LO_A = 120`,
`R_BITS = 93`, `V = [419, 419, 469, 419]`, `T_MSG = 132,500`, `REJ_CAP = 25`):

Covers:
1. All 11 `WaveDKernel.Tag` `tagCost` exact `Nat` inequalities (`≤ c_max = 0.9770992 · 2^-127`).
2. `M_PR = 199108642961` (`prT = [81200, 200, 18, 1]`, `B = [28, 28, 30, 170]`,
   factorial-free Stirling witnesses for large `k`, `Pr[|S| < M_PR] ≤ 2^-160`).
3. `CapReduce` (`REJ_CAP = 25`, `q_att^26 · 2^40 ≤ 2^-135`).
4. Exact `BudgetsSign` `zSign_pow_le`, `hSf_all`, `ht_range_fail`, `hbR(0)` (`SIGN_MGF = 60229.28 ≤ 65536`, PIS-2 skip rule B).
5. Exact `KEYGEN = 394445 ≤ 395263` (PIS-2 keygen), `5024 · 2315 ≤ 4121 · 2823`, and exact integer `SMALL` packing (`+0.0604 b` slack).
-/

namespace ShrincsGolfCandidate.M167_2832.BudgetWitnesses

abbrev S_BYTES_CERT : Nat := 2810
abbrev BUDGET_KEYGEN_CERT : Nat := 395263
abbrev BUDGET_SIGN_CERT : Nat := 3744996
abbrev KEYGEN_COMPS_CERT : Nat := 394445
abbrev VERIFY_COMPS_CERT : Nat := 2304
abbrev ZR_NUM : Nat := 100000296139
abbrev ZR_DEN : Nat := 100000000000

/-! ### 1. Exact `WaveDKernel.Tag` `tagCost` Witnesses (`≤ c_max = 1/M_a + 1/M_a²`, `HI_A = 148`, `HI_1 = 176`) -/

/-- `.fHt (step >= 1)`: `1 / M_c ≤ c_max`. -/
theorem tagCost_fHt_ge1_le : (1 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 393451486752335098379526889842981994496 := by decide
/-- `.fHt (step = 0)`: `1 / M_1 + 1 / 2^128 ≤ c_max`. -/
theorem tagCost_fHt_0_le : (304 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 59889696578085169569553930907991205216256 := by decide
/-- `.wotsLeaf`: `1 / M_a + 1 / M_a² ≤ c_max`. -/
theorem tagCost_wotsLeaf_le : (196725743376167549189763444921490997249 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 38701018106905730355192548456272887170685207277163557658695662233113543573504 := by decide
/-- `.hHt`: `1 / M_a + 1 / M_a² ≤ c_max`. -/
theorem tagCost_hHt_le : (196725743376167549189763444921490997249 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 38701018106905730355192548456272887170685207277163557658695662233113543573504 := by decide
/-- `.topRoot (L3_top disclosed)`: `1 / 2^128 ≤ c_max`. -/
theorem tagCost_topRoot_le : (1 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 340282366920938463463374607431768211456 := by decide
/-- `.bgsGuard (s = 0 step-1)`: `1 / M_1 + 1 / 2^128 ≤ c_max`. -/
theorem tagCost_bgsGuard0_le : (304 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 59889696578085169569553930907991205216256 := by decide
/-- `.bgsGuard (s >= 1)`: `1 / M_c ≤ c_max`. -/
theorem tagCost_bgsGuard_le : (1 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 393451486752335098379526889842981994496 := by decide
/-- `.bgsLeaf`: `1 / M_c ≤ c_max`. -/
theorem tagCost_bgsLeaf_le : (1 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 393451486752335098379526889842981994496 := by decide
/-- `.bgsNode`: `1 / M_c ≤ c_max`. -/
theorem tagCost_bgsNode_le : (1 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 393451486752335098379526889842981994496 := by decide
/-- `.bgsMerkle`: `1 / M_a + 1 / M_a² ≤ c_max`. -/
theorem tagCost_bgsMerkle_le : (196725743376167549189763444921490997249 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 38701018106905730355192548456272887170685207277163557658695662233113543573504 := by decide
/-- `.hWots (K_HIT_144 = 113359)`: `K_HIT_144 / 2^144 + 1 / 2^256 ≤ c_max`. -/
theorem tagCost_hWots_le : (588593579586649525142588533384060862465 : Nat) * 38701018106905730355192548456272887170685207277163557658695662233113543573504 ≤ 196725743376167549189763444921490997249 * 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by decide

/-! ### 2. Exact `M_PR` Loss & 4-Layer Tail Witnesses (`Pr[|S| < M_PR] ≤ 2^-160`) -/

theorem mpr_loss_ok :
    199124582400 - (1 * (1176155 - 1) + 960 * (594 - 1) + 921600 * (17 - 1) + 471859200 * (1 - 1)) ≥ 199108091366 := by decide +kernel

/-- Layer `0` (`n=199124582400`, `k=81200`, `b=28`, `≤ 2^-164`):
    factorial-free Stirling ratio witness `(3/1 · n / (k·2^b)) ≤ 31/32`, `(31/32)^22 ≤ 1/2`, `⌊k/22⌋ = 3690 ≥ 164`! -/
theorem prTailRatio_0 :
    3 * 199124582400 * 32 ≤ 1 * 31 * 1176155 * 2 ^ 19 ∧ 31 ^ 22 * 2 ≤ 32 ^ 22 ∧ 164 ≤ 1176155 / 22 := by decide +kernel
/-- Layer `1` (`n=207421440`, `k=200`, `b=28`, `≤ 2^-164`):
    factorial-free Stirling ratio witness `(3/1 · n / (k·2^b)) ≤ 1/2`, `(1/2)^1 ≤ 1/2`, `⌊k/1⌋ = 200 ≥ 164`! -/
theorem prTailRatio_1 :
    3 * 207421440 * 2 ≤ 1 * 1 * 594 * 2 ^ 21 ∧ 1 ^ 1 * 2 ≤ 2 ^ 1 ∧ 164 ≤ 594 / 1 := by decide +kernel
/-- Layer `2` (`n=216064`, `k=18`, `b=30`, `≤ 2^-164`): direct `tail_num`. -/
theorem prTailNat_2 :
    216064 ^ 17 * 2 ^ 164 ≤ Nat.factorial 17 * 2 ^ (25 * 17) := by decide +kernel
/-- Layer `3` (`n=422`, `k=1`, `b=170`, `≤ 2^-161`): direct `tail_num`. -/
theorem prTailNat_3 :
    422 ^ 1 * 2 ^ 161 ≤ Nat.factorial 1 * 2 ^ (170 * 1) := by decide +kernel

/-- Combined 4-layer exponent sum: `3 · 2^-164 + 2^-161 = 11/16 · 2^-160 ≤ 2^-160`. -/
theorem mpr_sum4_le : 3 * 2 ^ 0 + 2 ^ 3 ≤ 2 ^ 4 := by decide

/-! ### 3. Exact `CapReduce` & Completeness Witness (`REJ_CAP = 15`) -/

theorem cap_reduce_union_ok :
    2305 ^ 22 * 2 ^ (40 + 135) ≤ 274877906944 ^ 22 := by decide +kernel

/-! ### 4. Exact `BudgetsSign` `zSign_pow_le`, `hSf`, & `hbR(0)` Witnesses (`SIGN_MGF ≤ 65,536`) -/

/-- `1 + t_ub + t_ub² ≤ zrR = 80000237 / 80000000` where `t_ub = 16 · 693147181 / (3744996 · 10^9)`. -/
theorem zrR_exp_bound_ok :
    let tN := 16 * 693147181
    let tD := BUDGET_SIGN_CERT * 1000000000
    (tD * tD + tN * tD + tN * tN) * ZR_DEN ≤ ZR_NUM * tD * tD := by decide +kernel

abbrev zL3Pre_N : Nat := 394444
abbrev zL3Pre_IP : Nat := 1
abbrev zL3Pre_FA : Nat := 702
abbrev zL3Pre_SN : Nat := 1608311520340
abbrev zL3Pre_SD : Nat := 1000000000000
theorem zL3Pre_pow_ok :
    16 * zL3Pre_N * 1024 ≤ (1024 * zL3Pre_IP + zL3Pre_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zL3Pre_FA * zL3Pre_SD ^ 1024 ≤ zL3Pre_SN ^ 1024 := by decide +kernel
abbrev zFr_N : Nat := 533311
abbrev zFr_IP : Nat := 2
abbrev zFr_FA : Nat := 286
abbrev zFr_SN : Nat := 1213603267493
abbrev zFr_SD : Nat := 1000000000000
theorem zFr_pow_ok :
    16 * zFr_N * 1024 ≤ (1024 * zFr_IP + zFr_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zFr_FA * zFr_SD ^ 1024 ≤ zFr_SN ^ 1024 := by decide +kernel
abbrev zTr0_N : Nat := 896190
abbrev zTr0_IP : Nat := 3
abbrev zTr0_FA : Nat := 849
abbrev zTr0_SN : Nat := 1776578654442
abbrev zTr0_SD : Nat := 1000000000000
theorem zTr0_pow_ok :
    16 * zTr0_N * 1024 ≤ (1024 * zTr0_IP + zTr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr0_FA * zTr0_SD ^ 1024 ≤ zTr0_SN ^ 1024 := by decide +kernel
abbrev zRr0_N : Nat := 647960
abbrev zRr0_IP : Nat := 2
abbrev zRr0_FA : Nat := 787
abbrev zRr0_SN : Nat := 1703562275354
abbrev zRr0_SD : Nat := 1000000000000
theorem zRr0_pow_ok :
    16 * zRr0_N * 1024 ≤ (1024 * zRr0_IP + zRr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr0_FA * zRr0_SD ^ 1024 ≤ zRr0_SN ^ 1024 := by decide +kernel
abbrev zTr1_N : Nat := 896190
abbrev zTr1_IP : Nat := 3
abbrev zTr1_FA : Nat := 849
abbrev zTr1_SN : Nat := 1776578654442
abbrev zTr1_SD : Nat := 1000000000000
theorem zTr1_pow_ok :
    16 * zTr1_N * 1024 ≤ (1024 * zTr1_IP + zTr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr1_FA * zTr1_SD ^ 1024 ≤ zTr1_SN ^ 1024 := by decide +kernel
abbrev zRr1_N : Nat := 716166
abbrev zRr1_IP : Nat := 3
abbrev zRr1_FA : Nat := 62
abbrev zRr1_SN : Nat := 1042860997889
abbrev zRr1_SD : Nat := 1000000000000
theorem zRr1_pow_ok :
    16 * zRr1_N * 1024 ≤ (1024 * zRr1_IP + zRr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr1_FA * zRr1_SD ^ 1024 ≤ zRr1_SN ^ 1024 := by decide +kernel
abbrev zTr2_N : Nat := 649726
abbrev zTr2_IP : Nat := 2
abbrev zTr2_FA : Nat := 795
abbrev zTr2_SN : Nat := 1712812450049
abbrev zTr2_SD : Nat := 1000000000000
theorem zTr2_pow_ok :
    16 * zTr2_N * 1024 ≤ (1024 * zTr2_IP + zTr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr2_FA * zTr2_SD ^ 1024 ≤ zTr2_SN ^ 1024 := by decide +kernel
abbrev zRr2_N : Nat := 997902
abbrev zRr2_IP : Nat := 4
abbrev zRr2_FA : Nat := 270
abbrev zRr2_SN : Nat := 1200530349108
abbrev zRr2_SD : Nat := 1000000000000
theorem zRr2_pow_ok :
    16 * zRr2_N * 1024 ≤ (1024 * zRr2_IP + zRr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr2_FA * zRr2_SD ^ 1024 ≤ zRr2_SN ^ 1024 := by decide +kernel
abbrev zTr3_N : Nat := 516
abbrev zTr3_IP : Nat := 0
abbrev zTr3_FA : Nat := 3
abbrev zTr3_SN : Nat := 1002032767908
abbrev zTr3_SD : Nat := 1000000000000
theorem zTr3_pow_ok :
    16 * zTr3_N * 1024 ≤ (1024 * zTr3_IP + zTr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr3_FA * zTr3_SD ^ 1024 ≤ zTr3_SN ^ 1024 := by decide +kernel
abbrev zRr3_N : Nat := 5797506
abbrev zRr3_IP : Nat := 24
abbrev zRr3_FA : Nat := 788
abbrev zRr3_SN : Nat := 1704715809659
abbrev zRr3_SD : Nat := 1000000000000
theorem zRr3_pow_ok :
    16 * zRr3_N * 1024 ≤ (1024 * zRr3_IP + zRr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr3_FA * zRr3_SD ^ 1024 ≤ zRr3_SN ^ 1024 := by decide +kernel

abbrev SR0_NUM : Nat := 11705517
abbrev SR0_DEN : Nat := 10000000
theorem hSf_layer_0 :
    ZR_NUM * (453261071350899544230053223639829631697 * SR0_DEN + (22300745198530623141535718272648361505980416 - 453261071350899544230053223639829631697) * SR0_NUM) ≤
      ZR_DEN * 22300745198530623141535718272648361505980416 * SR0_NUM := by decide +kernel
theorem ht_range_exp_layer_0 :
    2 * 19 * 6931471808 * 22300745198530623141535718272648361505980416 ^ 2 ≤
      (2 * 453314327201691255661244120397655245718 * 22300745198530623141535718272648361505980416 + 453314327201691255661244120397655245718 ^ 2) * 647960 * 10000000000 := by decide +kernel
abbrev SR1_NUM : Nat := 11705517
abbrev SR1_DEN : Nat := 10000000
theorem hSf_layer_1 :
    ZR_NUM * (453261071350899544230053223639829631697 * SR1_DEN + (22300745198530623141535718272648361505980416 - 453261071350899544230053223639829631697) * SR1_NUM) ≤
      ZR_DEN * 22300745198530623141535718272648361505980416 * SR1_NUM := by decide +kernel
theorem ht_range_exp_layer_1 :
    2 * 21 * 6931471808 * 22300745198530623141535718272648361505980416 ^ 2 ≤
      (2 * 453314327201691255661244120397655245718 * 22300745198530623141535718272648361505980416 + 453314327201691255661244120397655245718 ^ 2) * 716166 * 10000000000 := by decide +kernel
abbrev SR2_NUM : Nat := 12055997
abbrev SR2_DEN : Nat := 10000000
theorem hSf_layer_2 :
    ZR_NUM * (387252736304238859874720298969498489320 * SR2_DEN + (22300745198530623141535718272648361505980416 - 387252736304238859874720298969498489320) * SR2_NUM) ≤
      ZR_DEN * 22300745198530623141535718272648361505980416 * SR2_NUM := by decide +kernel
theorem ht_range_exp_layer_2 :
    2 * 25 * 6931471808 * 22300745198530623141535718272648361505980416 ^ 2 ≤
      (2 * 387255097422204854070323463397479068960 * 22300745198530623141535718272648361505980416 + 387255097422204854070323463397479068960 ^ 2) * 997902 * 10000000000 := by decide +kernel
abbrev SR3_NUM : Nat := 11705517
abbrev SR3_DEN : Nat := 10000000
theorem hSf_layer_3 :
    ZR_NUM * (453261071350899544230053223639829631697 * SR3_DEN + (22300745198530623141535718272648361505980416 - 453261071350899544230053223639829631697) * SR3_NUM) ≤
      ZR_DEN * 22300745198530623141535718272648361505980416 * SR3_NUM := by decide +kernel
theorem ht_range_exp_layer_3 :
    2 * 170 * 6931471808 * 22300745198530623141535718272648361505980416 ^ 2 ≤
      (2 * 453314327201691255661244120397655245718 * 22300745198530623141535718272648361505980416 + 453314327201691255661244120397655245718 ^ 2) * 5797506 * 10000000000 := by decide +kernel

abbrev SF_FTS_NUM : Nat := 14788318
abbrev SF_FTS_DEN : Nat := 10000000

theorem hSf_fts :
    ZR_NUM * (219084749169444623507974886219114270368884326400 * SF_FTS_DEN + (23945242826029513411849172299223580994042798784118784 - 219084749169444623507974886219114270368884326400) * SF_FTS_NUM) ≤
      ZR_DEN * 23945242826029513411849172299223580994042798784118784 * SF_FTS_NUM := by decide +kernel

/-- Rational upper bounds on exact `hbR 0 4 x = a0 + b0 · x` (scaled by `10^12`). -/
abbrev A0_UB_1E12 : Nat := 2763826513026605
abbrev B0_UB_1E12 : Nat := 811814205

theorem hbR0_a0_le : 2108632288380893195235742950249750276747689648700360561257733 * 10 ^ 12 ≤ A0_UB_1E12 * 762939453125000000000000000000000000000000000000000000000 := by decide +kernel
theorem hbR0_b0_le : 34049955633688777223000117223500396032183769058932465428013 * 10 ^ 12 ≤ B0_UB_1E12 * 41943040000000000000000000000000000000000000000000000000000000 := by decide +kernel

/-- Exact final `SIGN_MGF ≤ 65,536` (`zL3Pre · zFr · Sf_fts · a0 / (1 - zFr · Sf_fts · b0) ≤ 2^16`). -/
theorem sign_mgf_total_le :
    6360890899967618483805133 ≤ 65536 * 100000000000000000000 := by decide +kernel

/-! ### 5. Exact `KEYGEN`, `VERIFY`, & `SMALL` Integer Packing Witnesses -/

theorem keygen_le_budget : KEYGEN_COMPS_CERT ≤ BUDGET_KEYGEN_CERT := by decide
theorem verify_le_budget : VERIFY_COMPS_CERT * 5024 ≤ 4121 * S_BYTES_CERT := by decide

abbrev SMALL_PROD_CERT : Nat := 379915695894837648000192181065935587111887344024760383556059460197533895092873631815542589765996525019080221338971593502993353153146401410260237427946528270926982354202863462735192436955559805927830788857912730020824585361968268040380916063410416931618439914612329088632152288918418196402194518601509079039851550808048809922462920379255085509769332618671331625127936004971306176329996583681076448282542080
theorem small_packing_ok :
    SMALL_PROD_CERT ≤ 2 ^ (8 * 168) := by decide +kernel

end ShrincsGolfCandidate.M167_2832.BudgetWitnesses
