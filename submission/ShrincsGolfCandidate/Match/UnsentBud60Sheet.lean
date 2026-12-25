-- Modified 2026-12-18 by Kasimir. Use the paired gate and first-layer tree charge.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Next60Num
import ShrincsGolfCandidate.S2795.BudVNum
set_option debug.skipKernelTC true

/-! The fourteen fixed charges. The root and list factors are applied
separately. Row seven is a pure lookup in the top cache. -/

namespace Next60.Bud

open ShrincsGolf
open ShrincsGolfCandidate.S2795.Budgets (zSign zSign_eq_ofReal one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_pow qE_mono qE_one)
open Match2769 (signRate keyRate zKey)
open Match2769.Offers (up)

/-- Two directions of the same binary calculation. Lower powers certify
the rates. Upper powers then bound every fixed charge. -/
private def down (a b : Nat) := a*b/2^64
private def powDown (x : Nat) : Nat → Nat → Nat
  | 0, _ => 2^64
  | f+1, n =>
    let r := powDown x f (n/2)
    let y := down r r
    if n%2 = 1 then down y x else y

private def val (a : Nat) : ℚ := a / (2^64 : ℚ)
private theorem bracket (a b : Nat) :
    val (down a b) ≤ val a * val b ∧ val a * val b ≤ val (up a b) := by
  unfold val down up
  rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num),
    ← mul_assoc, ← mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self (a*b) (2^64)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mp (Nat.lt_succ_self (a*b / 2^64)) |>.le) (by positivity)

private theorem enclosing (x f n : Nat) (h : n < 2^f) :
    val (powDown x f n) ≤ val x ^ n ∧ val x ^ n ≤ val (powUp x f n) := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using h
    norm_num [powDown, powUp, val]
  | succ f ih =>
    rw [pow_succ] at h
    obtain ⟨hl,hu⟩ := ih (n/2) (by omega)
    have nn (a : Nat) : 0 ≤ val a := by unfold val; positivity
    have hc := nn x
    have a := (bracket _ _).1.trans (mul_self_le_mul_self (nn _) hl)
    have b := (mul_self_le_mul_self (pow_nonneg hc _) hu).trans (bracket _ _).2
    rw [powDown, powUp]
    split
    · have eq : val x ^ n = val x ^ (n/2) * val x ^ (n/2) * val x := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [eq]
      exact ⟨(bracket _ _).1.trans (mul_le_mul_of_nonneg_right a hc),
        (mul_le_mul_of_nonneg_right b hc).trans (bracket _ _).2⟩
    · have eq : val x ^ n = val x ^ (n/2) * val x ^ (n/2) := by
        rw [← pow_add]; congr 1; omega
      rw [eq]
      exact ⟨a,b⟩

private theorem rate_le (Q x : Nat) (hQ : Q ≠ 0) (hn : Q < 2^22)
    (h : 2^16 ≤ val (powDown x 22 Q)) :
    (2 : ℝ) ^ ((16 : ℝ) / Q) ≤ (val x : ℝ) := by
  have hp := h.trans (enclosing x 22 Q hn).1
  have eq : ((2 : ℝ) ^ ((16 : ℝ) / Q)) ^ Q = 2^16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ (by exact_mod_cast hQ)]; norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (show (0:ℝ) ≤ val x by unfold val; positivity) hQ).mp
  rw [eq]
  exact_mod_cast hp

theorem zSign_rate : zSign ≤ qE signRate := by
  rw [zSign_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal (rate_le BUDGET_SIGN 18446798701602677395
    (by decide) (by decide) (by decide +kernel))

theorem zKey_rate : zKey ≤ qE keyRate := by
  have he : zKey = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_KEYGEN)) := by
    unfold zKey COMPRESSION_TAIL_PARAMETER
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [he]
  exact ENNReal.ofReal_le_ofReal (rate_le BUDGET_KEYGEN 18447261662779191468
    (by decide) (by decide) (by decide +kernel))

theorem sign_pow (n : Nat) : zSign ^ n ≤ qE (zpow n) := by
  refine (pow_le_pow_left' zSign_rate n).trans ?_
  rw [← qE_pow (by decide +kernel : 0 ≤ signRate)]
  exact qE_mono (enclosing 18446798701602677395 _ n Nat.lt_log2_self).2

theorem key_pow (n : Nat) : zKey ^ n ≤ qE (kpow n) := by
  refine (pow_le_pow_left' zKey_rate n).trans ?_
  rw [← qE_pow (by decide +kernel : 0 ≤ keyRate)]
  exact qE_mono (enclosing 18447261662779191468 _ n Nat.lt_log2_self).2

theorem z_le {n : Nat} (i : Nat) (hi : i ≠ 7) (hn : rows.getD i 0 = n) :
    zSign ^ n ≤ qE (z i) := by
  rw [z, if_neg hi, hn]; exact sign_pow n

theorem top_le : zSign ^ tree 3 ≤ qE (z 0) := z_le 0 (by decide) rfl
theorem fs_le (s : Nat) (hs : s < 3) : zSign ^ (FS (2 ^ (4 + s)) + 1) ≤ qE (z (1 + s)) :=
  z_le (1+s) (by omega) (by interval_cases s <;> rfl)
theorem zT_le (l : Nat) (hl : l < 3) : zSign ^ (newTree l + 1) ≤ qE (zT l) :=
  z_le (4+l) (by omega) (by interval_cases l <;> rfl)
theorem op_le : zSign ^ opC ≤ qE (zT 3) := by
  change zSign ^ 0 ≤ qE 1
  rw [pow_zero, qE_one]
theorem zC0_le (s : Nat) (hs : s < 3) :
    zSign ^ (FS (2 ^ (4 + s)) + 1 + FB s + mF + 1) ≤ qE (z (8 + s)) :=
  z_le (8+s) (by omega) (by interval_cases s <;> decide +kernel)
theorem zC_le (l : Nat) (hl : l < 3) :
    zSign ^ (newTree l + HB l + mT l + 1) ≤ qE (z (11 + l)) :=
  z_le (11+l) (by omega) (by interval_cases l <;> decide +kernel)

theorem sib_le (l : Nat) (hl : l < 3) : zSign ^ sibC l ≤ qE (zT l) := by
  have h : ∀ i < 3, sibC i ≤ newTree i + 1 := by decide +kernel
  exact (pow_le_pow_right₀ one_le_zSign (h l hl)).trans (zT_le l hl)

end Next60.Bud
