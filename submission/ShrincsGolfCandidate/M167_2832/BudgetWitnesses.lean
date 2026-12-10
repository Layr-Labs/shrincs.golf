import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exact `Nat` budget witnesses (`S = 2,803 B`)

Kernel-checked (`decide`, `decide +kernel`): `V = [402, 402, 523, 402]`, `T_MSG = 106,896`, `REJ_CAP = 25`.
Rational bounds on the powers of `zSign` and the search factors for `BudgetsSign`; keygen `394,955 ≤ 395,263` and
verify `5024 · 2299 ≤ 4121 · 2803`. The key-failure tails are in `KeyTail`.
-/

namespace ShrincsGolfCandidate.M167_2832.BudgetWitnesses

abbrev S_BYTES_CERT : Nat := 2803
abbrev BUDGET_KEYGEN_CERT : Nat := 395263
abbrev BUDGET_SIGN_CERT : Nat := 3744996
abbrev KEYGEN_COMPS_CERT : Nat := 394955
abbrev VERIFY_COMPS_CERT : Nat := 2299
abbrev ZR_NUM : Nat := 80000237
abbrev ZR_DEN : Nat := 80000000

/-! ### 4. Exact `BudgetsSign` `zSign_pow_le`, `hSf`, & `hbR(0)` Witnesses (`SIGN_MGF ≤ 65,536`) -/

/-- `1 + t_ub + t_ub² ≤ zrR = 80000237 / 80000000` where `t_ub = 16 · 693147181 / (3744996 · 10^9)`. -/
theorem zrR_exp_bound_ok :
    let tN := 16 * 693147181
    let tD := BUDGET_SIGN_CERT * 1000000000
    (tD * tD + tN * tD + tN * tN) * ZR_DEN ≤ ZR_NUM * tD * tD := by decide +kernel

abbrev zL3Pre_N : Nat := 394954
abbrev zL3Pre_IP : Nat := 1
abbrev zL3Pre_FA : Nat := 704
abbrev zL3Pre_SN : Nat := 1610490332
abbrev zL3Pre_SD : Nat := 1000000000
theorem zL3Pre_pow_ok :
    16 * zL3Pre_N * 1024 ≤ (1024 * zL3Pre_IP + zL3Pre_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zL3Pre_FA * zL3Pre_SD ^ 1024 ≤ zL3Pre_SN ^ 1024 := by decide +kernel
abbrev zFr_N : Nat := 530525
abbrev zFr_IP : Nat := 2
abbrev zFr_FA : Nat := 273
abbrev zFr_SN : Nat := 1202970749
abbrev zFr_SD : Nat := 1000000000
theorem zFr_pow_ok :
    16 * zFr_N * 1024 ≤ (1024 * zFr_IP + zFr_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zFr_FA * zFr_SD ^ 1024 ≤ zFr_SN ^ 1024 := by decide +kernel
abbrev zTr0_N : Nat := 898236
abbrev zTr0_IP : Nat := 3
abbrev zTr0_FA : Nat := 858
abbrev zTr0_SN : Nat := 1787434809
abbrev zTr0_SD : Nat := 1000000000
theorem zTr0_pow_ok :
    16 * zTr0_N * 1024 ≤ (1024 * zTr0_IP + zTr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr0_FA * zTr0_SD ^ 1024 ≤ zTr0_SN ^ 1024 := by decide +kernel
abbrev zRr0_N : Nat := 661082
abbrev zRr0_IP : Nat := 2
abbrev zRr0_FA : Nat := 845
abbrev zRr0_SN : Nat := 1771774886
abbrev zRr0_SD : Nat := 1000000000
theorem zRr0_pow_ok :
    16 * zRr0_N * 1024 ≤ (1024 * zRr0_IP + zRr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr0_FA * zRr0_SD ^ 1024 ≤ zRr0_SN ^ 1024 := by decide +kernel
abbrev zTr1_N : Nat := 898236
abbrev zTr1_IP : Nat := 3
abbrev zTr1_FA : Nat := 858
abbrev zTr1_SN : Nat := 1787434809
abbrev zTr1_SD : Nat := 1000000000
theorem zTr1_pow_ok :
    16 * zTr1_N * 1024 ≤ (1024 * zTr1_IP + zTr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr1_FA * zTr1_SD ^ 1024 ≤ zTr1_SN ^ 1024 := by decide +kernel
abbrev zRr1_N : Nat := 881442
abbrev zRr1_IP : Nat := 3
abbrev zRr1_FA : Nat := 785
abbrev zRr1_SN : Nat := 1701257548
abbrev zRr1_SD : Nat := 1000000000
theorem zRr1_pow_ok :
    16 * zRr1_N * 1024 ≤ (1024 * zRr1_IP + zRr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr1_FA * zRr1_SD ^ 1024 ≤ zRr1_SN ^ 1024 := by decide +kernel
abbrev zTr2_N : Nat := 660988
abbrev zTr2_IP : Nat := 2
abbrev zTr2_FA : Nat := 844
abbrev zTr2_SN : Nat := 1770575975
abbrev zTr2_SD : Nat := 1000000000
theorem zTr2_pow_ok :
    16 * zTr2_N * 1024 ≤ (1024 * zTr2_IP + zTr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr2_FA * zTr2_SD ^ 1024 ≤ zTr2_SN ^ 1024 := by decide +kernel
abbrev zRr2_N : Nat := 1132966
abbrev zRr2_IP : Nat := 4
abbrev zRr2_FA : Nat := 861
abbrev zRr2_SN : Nat := 1791068249
abbrev zRr2_SD : Nat := 1000000000
theorem zRr2_pow_ok :
    16 * zRr2_N * 1024 ≤ (1024 * zRr2_IP + zRr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr2_FA * zRr2_SD ^ 1024 ≤ zRr2_SN ^ 1024 := by decide +kernel
abbrev zTr3_N : Nat := 524
abbrev zTr3_IP : Nat := 0
abbrev zTr3_FA : Nat := 3
abbrev zTr3_SN : Nat := 1002032768
abbrev zTr3_SD : Nat := 1000000000
theorem zTr3_pow_ok :
    16 * zTr3_N * 1024 ≤ (1024 * zTr3_IP + zTr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr3_FA * zTr3_SD ^ 1024 ≤ zTr3_SN ^ 1024 := by decide +kernel
abbrev zRr3_N : Nat := 1248709
abbrev zRr3_IP : Nat := 5
abbrev zRr3_FA : Nat := 343
abbrev zRr3_SN : Nat := 1261343257
abbrev zRr3_SD : Nat := 1000000000
theorem zRr3_pow_ok :
    16 * zRr3_N * 1024 ≤ (1024 * zRr3_IP + zRr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr3_FA * zRr3_SD ^ 1024 ≤ zRr3_SN ^ 1024 := by decide +kernel

abbrev SR0_NUM : Nat := 11861981
abbrev SR0_DEN : Nat := 10000000
abbrev SR2_NUM : Nat := 11924783
abbrev SR2_DEN : Nat := 10000000

/-! ### 5. Exact `KEYGEN`, `VERIFY`, & `SMALL` Integer Packing Witnesses -/

theorem keygen_le_budget : KEYGEN_COMPS_CERT ≤ BUDGET_KEYGEN_CERT := by decide
theorem verify_le_budget : VERIFY_COMPS_CERT * 5024 ≤ 4121 * S_BYTES_CERT := by decide

end ShrincsGolfCandidate.M167_2832.BudgetWitnesses
