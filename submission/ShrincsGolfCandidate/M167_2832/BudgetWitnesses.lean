import Mathlib.Data.Nat.Factorial.Basic

/-!
# Exact `Nat` budget witnesses (`CHAMP_A`, `S = 2,802 B`)

Kernel-checked (`decide`, `decide +kernel`): `V = [397, 397, 520, 397]`, `C = 2`, `T_MSG = 96,800`,
`REJ_CAP = 25`, `D = 2048` rational `zSign_pow_le` bounds; keygen `394593 ≤ 395,263` and
verify `5024 · 2298 ≤ 4121 · 2802`.
-/

namespace ShrincsGolfCandidate.M167_2832.BudgetWitnesses

set_option exponentiation.threshold 4096

abbrev S_BYTES_CERT : Nat := 2802
abbrev BUDGET_KEYGEN_CERT : Nat := 395263
abbrev BUDGET_SIGN_CERT : Nat := 3744996
abbrev KEYGEN_COMPS_CERT : Nat := 394593
abbrev VERIFY_COMPS_CERT : Nat := 2298
abbrev ZR_NUM : Nat := 80000237
abbrev ZR_DEN : Nat := 80000000
abbrev WIT_DEN : Nat := 2048

/-! ### 4. Exact `BudgetsSign` `zSign_pow_le`, `hSf`, & `hbR(0)` Witnesses (`SIGN_MGF ≤ 65,536`) -/

/-- `1 + t_ub + t_ub² ≤ zrR = 80000237 / 80000000` where `t_ub = 16 · 693147181 / (3744996 · 10^9)`. -/
theorem zrR_exp_bound_ok :
    let tN := 16 * 693147181
    let tD := BUDGET_SIGN_CERT * 1000000000
    (tD * tD + tN * tD + tN * tN) * ZR_DEN ≤ ZR_NUM * tD * tD := by decide +kernel

abbrev zL3Pre_N : Nat := 394592
abbrev zL3Pre_IP : Nat := 1
abbrev zL3Pre_FA : Nat := 1405
abbrev zL3Pre_SN : Nat := 16088560
abbrev zL3Pre_SD : Nat := 10000000
theorem zL3Pre_pow_ok :
    16 * zL3Pre_N * 2048 ≤ (2048 * zL3Pre_IP + zL3Pre_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zL3Pre_FA * zL3Pre_SD ^ 2048 ≤ zL3Pre_SN ^ 2048 := by decide +kernel
abbrev zFr_N : Nat := 530539
abbrev zFr_IP : Nat := 2
abbrev zFr_FA : Nat := 547
abbrev zFr_SN : Nat := 12033780
abbrev zFr_SD : Nat := 10000000
theorem zFr_pow_ok :
    16 * zFr_N * 2048 ≤ (2048 * zFr_IP + zFr_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zFr_FA * zFr_SD ^ 2048 ≤ zFr_SN ^ 2048 := by decide +kernel
abbrev zTr0_N : Nat := 897631
abbrev zTr0_IP : Nat := 3
abbrev zTr0_FA : Nat := 1711
abbrev zTr0_SN : Nat := 17844126
abbrev zTr0_SD : Nat := 10000000
theorem zTr0_pow_ok :
    16 * zTr0_N * 2048 ≤ (2048 * zTr0_IP + zTr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr0_FA * zTr0_SD ^ 2048 ≤ zTr0_SN ^ 2048 := by decide +kernel
abbrev zRr0_N : Nat := 586513
abbrev zRr0_IP : Nat := 2
abbrev zRr0_FA : Nat := 1036
abbrev zRr0_SN : Nat := 14199690
abbrev zRr0_SD : Nat := 10000000
theorem zRr0_pow_ok :
    16 * zRr0_N * 2048 ≤ (2048 * zRr0_IP + zRr0_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr0_FA * zRr0_SD ^ 2048 ≤ zRr0_SN ^ 2048 := by decide +kernel
abbrev zTr1_N : Nat := 897615
abbrev zTr1_IP : Nat := 3
abbrev zTr1_FA : Nat := 1710
abbrev zTr1_SN : Nat := 17838088
abbrev zTr1_SD : Nat := 10000000
theorem zTr1_pow_ok :
    16 * zTr1_N * 2048 ≤ (2048 * zTr1_IP + zTr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr1_FA * zTr1_SD ^ 2048 ≤ zTr1_SN ^ 2048 := by decide +kernel
abbrev zRr1_N : Nat := 781706
abbrev zRr1_IP : Nat := 3
abbrev zRr1_FA : Nat := 696
abbrev zRr1_SN : Nat := 12656196
abbrev zRr1_SD : Nat := 10000000
theorem zRr1_pow_ok :
    16 * zRr1_N * 2048 ≤ (2048 * zRr1_IP + zRr1_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr1_FA * zRr1_SD ^ 2048 ≤ zRr1_SN ^ 2048 := by decide +kernel
abbrev zTr2_N : Nat := 661002
abbrev zTr2_IP : Nat := 2
abbrev zTr2_FA : Nat := 1688
abbrev zTr2_SN : Nat := 17705760
abbrev zTr2_SD : Nat := 10000000
theorem zTr2_pow_ok :
    16 * zTr2_N * 2048 ≤ (2048 * zTr2_IP + zTr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr2_FA * zTr2_SD ^ 2048 ≤ zTr2_SN ^ 2048 := by decide +kernel
abbrev zRr2_N : Nat := 1071357
abbrev zRr2_IP : Nat := 4
abbrev zRr2_FA : Nat := 1183
abbrev zRr2_SN : Nat := 14924026
abbrev zRr2_SD : Nat := 10000000
theorem zRr2_pow_ok :
    16 * zRr2_N * 2048 ≤ (2048 * zRr2_IP + zRr2_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr2_FA * zRr2_SD ^ 2048 ≤ zRr2_SN ^ 2048 := by decide +kernel
abbrev zTr3_N : Nat := 529
abbrev zTr3_IP : Nat := 0
abbrev zTr3_FA : Nat := 5
abbrev zTr3_SN : Nat := 10016937
abbrev zTr3_SD : Nat := 10000000
theorem zTr3_pow_ok :
    16 * zTr3_N * 2048 ≤ (2048 * zTr3_IP + zTr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zTr3_FA * zTr3_SD ^ 2048 ≤ zTr3_SN ^ 2048 := by decide +kernel
abbrev zRr3_N : Nat := 1288276
abbrev zRr3_IP : Nat := 5
abbrev zRr3_FA : Nat := 1033
abbrev zRr3_SN : Nat := 14185280
abbrev zRr3_SD : Nat := 10000000
theorem zRr3_pow_ok :
    16 * zRr3_N * 2048 ≤ (2048 * zRr3_IP + zRr3_FA) * BUDGET_SIGN_CERT ∧
    2 ^ zRr3_FA * zRr3_SD ^ 2048 ≤ zRr3_SN ^ 2048 := by decide +kernel

abbrev SR0_NUM : Nat := 12002663
abbrev SR0_DEN : Nat := 10000000
abbrev SR2_NUM : Nat := 12039318
abbrev SR2_DEN : Nat := 10000000

/-! ### 5. Exact `KEYGEN`, `VERIFY`, & `SMALL` Integer Packing Witnesses -/

theorem keygen_le_budget : KEYGEN_COMPS_CERT ≤ BUDGET_KEYGEN_CERT := by decide
theorem verify_le_budget : VERIFY_COMPS_CERT * 5024 ≤ 4121 * S_BYTES_CERT := by decide

end ShrincsGolfCandidate.M167_2832.BudgetWitnesses
