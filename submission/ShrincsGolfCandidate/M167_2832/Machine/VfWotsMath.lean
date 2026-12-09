import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` WOTS+C Combinatorial DP Identities & Arithmetic Helpers (`VfWotsMath.lean`)

Provides:
- `dpCnt_zero_above`: `k * (w - 1) < s → dpCnt w b k 0 s = 0`.
- `dpCnt_one_eq_mul_zero`: `dpCnt w b k 1 s = if b ≤ s then k * dpCnt w b (k - 1) 0 (s - b) else 0`.
- `dpCnt_zero_succ_le_pow`, `dpWin`, `dpWin_le_pow`, `dpAtMost_lt_2p63`: clean overflow bounds.
- `Dp0InMem.getMem_sub`: zero-prefix-padded signed lookup from `Dp0InMem`.
- `u128_mac_eq`: 128-bit multiply-accumulate identity for `build_cum_a` and `uwm_shape_b`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def wotsDpClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem dpCnt_zero_above (w b : Nat) : ∀ k s, k * (w - 1) < s → dpCnt w b k 0 s = 0 := by
  intro k
  induction k with
  | zero => intro s hs; unfold dpCnt; rw [if_neg (by omega)]
  | succ k ih =>
    intro s hs; unfold dpCnt; simp only [↓reduceIte]
    apply Finset.sum_eq_zero; intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    split_ifs with h1 h2
    · rfl
    · exact ih (s - d) (by rw [Nat.add_mul, Nat.one_mul] at hs; omega)
    · rfl

theorem dpCnt_one_eq_mul_zero (w b : Nat) (hb : b < w) :
    ∀ k s, 1 ≤ k → dpCnt w b k 1 s = if b ≤ s then k * dpCnt w b (k - 1) 0 (s - b) else 0 := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro s _
    cases k with
    | zero =>
      unfold dpCnt; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb)]
      have hrest : ∑ d ∈ (Finset.range w).erase b,
          (if d ≤ s then if d = b then dpCnt w b 0 0 (s - d)
           else dpCnt w b 0 1 (s - d) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        rw [Finset.mem_erase] at hd
        split_ifs with h1 h2
        · exact absurd h2 hd.1
        · unfold dpCnt; simp
        · rfl
      rw [hrest, Nat.add_zero]
      by_cases hbs : b ≤ s <;> simp [hbs, dpCnt]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      conv_lhs => unfold dpCnt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb)]
      have hrest : ∑ d ∈ (Finset.range w).erase b,
          (if d ≤ s then if d = b then if (1 : Nat) = 0 then 0 else dpCnt w b (k' + 1) (1 - 1) (s - d)
           else dpCnt w b (k' + 1) 1 (s - d) else 0) =
          if b ≤ s then (k' + 1) * dpCnt w b (k' + 1) 0 (s - b) else 0 := by
        have hstep : ∀ d ∈ (Finset.range w).erase b,
            (if d ≤ s then if d = b then if (1 : Nat) = 0 then 0 else dpCnt w b (k' + 1) (1 - 1) (s - d)
             else dpCnt w b (k' + 1) 1 (s - d) else 0) =
            if b ≤ s then
              (k' + 1) * (if d ≤ s - b then if d = b then 0 else dpCnt w b k' 0 (s - b - d) else 0)
            else 0 := by
          intro d hd
          have hne : d ≠ b := (Finset.mem_erase.mp hd).1
          by_cases hds : d ≤ s
          · rw [if_pos hds, if_neg hne, ih (s - d) hk1]
            by_cases hbs : b ≤ s
            · rw [if_pos hbs]
              by_cases hbd : b ≤ s - d
              · rw [if_pos hbd, if_pos (by omega : d ≤ s - b), if_neg hne,
                  show k' + 1 - 1 = k' by omega, show s - d - b = s - b - d by omega]
              · rw [if_neg hbd, if_neg (by omega : ¬ d ≤ s - b), mul_zero]
            · rw [if_neg hbs, if_neg (by omega : ¬ b ≤ s - d)]
          · rw [if_neg hds]
            by_cases hbs : b ≤ s
            · rw [if_pos hbs, if_neg (by omega : ¬ d ≤ s - b), mul_zero]
            · rw [if_neg hbs]
        rw [Finset.sum_congr rfl hstep]
        by_cases hbs : b ≤ s
        · simp only [hbs, ↓reduceIte, ← Finset.mul_sum]
          congr 1
          conv_rhs => unfold dpCnt
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb)]
          simp only [↓reduceIte, ite_self, Nat.zero_add]
        · simp [hbs]
      rw [hrest]
      by_cases hbs : b ≤ s
      · simp only [hbs, ↓reduceIte, one_ne_zero, Nat.sub_self, show k' + 1 + 1 - 1 = k' + 1 by omega]
        ring
      · simp [hbs]

theorem dpCnt_two_eq_mul_zero (w b : Nat) (hb : b < w) :
    ∀ k s, dpCnt w b k 2 s = if 2 * b ≤ s then (k * (k - 1) / 2) * dpCnt w b (k - 2) 0 (s - 2 * b) else 0 := by
  intro k; induction k with
  | zero => intro s; simp [dpCnt]
  | succ k ih =>
    intro s; rw [dpCnt]
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) - 1 = 1 by decide]
    have htermB : (if b ≤ s then dpCnt w b k 1 (s - b) else 0) =
        if 2 * b ≤ s then k * dpCnt w b (k - 1) 0 (s - 2 * b) else 0 := by
      cases k with
      | zero => simp [dpCnt]
      | succ k' =>
        rw [dpCnt_one_eq_mul_zero w b hb (k' + 1) (s - b) (by omega)]
        by_cases h2 : 2 * b ≤ s
        · rw [if_pos (by omega), if_pos (by omega), if_pos h2, show s - b - b = s - 2 * b by omega]
        · rw [if_neg h2]; split_ifs <;> first | rfl | omega
    rw [htermB]
    cases k with
    | zero =>
      have h0 : ∑ d ∈ (Finset.range w).erase b,
          (if d ≤ s then if d = b then dpCnt w b 0 1 (s - d) else dpCnt w b 0 2 (s - d) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have hne : d ≠ b := (Finset.mem_erase.mp hd).1
        simp [hne, dpCnt]
      rw [h0]; split_ifs <;> simp
    | succ k' =>
      cases k' with
      | zero =>
        have h0 : ∑ d ∈ (Finset.range w).erase b,
            (if d ≤ s then if d = b then dpCnt w b 1 1 (s - d) else dpCnt w b 1 2 (s - d) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro d hd
          have hne : d ≠ b := (Finset.mem_erase.mp hd).1
          by_cases hds : d ≤ s
          · rw [if_pos hds, if_neg hne, ih (s - d)]; simp
          · rw [if_neg hds]
        rw [h0]; simp
      | succ k'' =>
        have hsum : ∑ d ∈ (Finset.range w).erase b,
            (if d ≤ s then if d = b then dpCnt w b (k'' + 2) 1 (s - d) else dpCnt w b (k'' + 2) 2 (s - d) else 0) =
            if 2 * b ≤ s then ((k'' + 2) * (k'' + 1) / 2) * dpCnt w b (k'' + 1) 0 (s - 2 * b) else 0 := by
          by_cases h2 : 2 * b ≤ s
          · rw [if_pos h2, dpCnt, Finset.mul_sum, ← Finset.add_sum_erase _ _ hmem]
            simp only [↓reduceIte, ite_self, mul_zero, zero_add]
            apply Finset.sum_congr rfl; intro d hd
            have hne : d ≠ b := (Finset.mem_erase.mp hd).1
            rw [if_neg hne, if_neg hne, ih (s - d)]
            simp only [show k'' + 2 - 1 = k'' + 1 by omega, show k'' + 2 - 2 = k'' by omega]
            by_cases hdsb : d ≤ s - 2 * b
            · rw [if_pos (by omega), if_pos (by omega), if_pos hdsb,
                show s - d - 2 * b = s - 2 * b - d by omega]
            · rw [if_neg hdsb, mul_zero]
              by_cases hds : d ≤ s
              · rw [if_pos hds, if_neg (by omega)]
              · rw [if_neg hds]
          · rw [if_neg h2]
            apply Finset.sum_eq_zero; intro d hd
            have hne : d ≠ b := (Finset.mem_erase.mp hd).1
            by_cases hds : d ≤ s
            · rw [if_pos hds, if_neg hne, ih (s - d), if_neg (by omega)]
            · rw [if_neg hds]
        rw [hsum]
        by_cases h2 : 2 * b ≤ s
        · rw [if_pos h2, if_pos h2, if_pos h2]
          simp only [show k'' + 2 - 1 = k'' + 1 by omega,
            show k'' + 2 + 1 - 1 = k'' + 2 by omega, show k'' + 2 + 1 - 2 = k'' + 1 by omega]
          rw [← Nat.add_mul]
          congr 1
          have heven : 2 ∣ (k'' + 2) * (k'' + 1) := by
            rcases Nat.even_or_odd k'' with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
            · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
          obtain ⟨q, hq⟩ := heven
          have hq' : (k'' + 2) * (k'' + 1) / 2 = q := by rw [hq, Nat.mul_div_cancel_left _ (by decide)]
          have hq2 : (k'' + 3) * (k'' + 2) = 2 * (k'' + 2 + q) := by linarith
          rw [hq', hq2, Nat.mul_div_cancel_left _ (by decide)]
        · rw [if_neg h2, if_neg h2, if_neg h2, Nat.add_zero]

theorem dpCnt_one_zero_le_one (w b s : Nat) : dpCnt w b 1 0 s ≤ 1 := by
  unfold dpCnt; simp only [↓reduceIte]
  by_cases hsw : s < w
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hsw)]
    have hrest : ∑ d ∈ (Finset.range w).erase s,
        (if d ≤ s then if d = b then 0 else dpCnt w b 0 0 (s - d) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      have hne : d ≠ s := (Finset.mem_erase.mp hd).1
      split_ifs with h1 h2
      · rfl
      · unfold dpCnt; rw [if_neg (by omega)]
      · rfl
    rw [hrest, Nat.add_zero]
    split_ifs <;> simp [dpCnt]
  · have h0 : ∑ d ∈ Finset.range w,
        (if d ≤ s then if d = b then 0 else dpCnt w b 0 0 (s - d) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      have hdw : d < w := Finset.mem_range.mp hd
      split_ifs with h1 h2
      · rfl
      · unfold dpCnt; rw [if_neg (by omega)]
      · rfl
    rw [h0]; omega

theorem dpCnt_zero_succ_le_pow (w b : Nat) : ∀ k s, dpCnt w b (k + 1) 0 s ≤ w ^ k := by
  intro k
  induction k with
  | zero => intro s; simpa using dpCnt_one_zero_le_one w b s
  | succ k ih =>
    intro s; unfold dpCnt
    calc ∑ d ∈ Finset.range w, (if d ≤ s then if d = b then 0 else dpCnt w b (k + 1) 0 (s - d) else 0)
        ≤ ∑ _d ∈ Finset.range w, w ^ k := Finset.sum_le_sum fun d _ => by
            split_ifs
            · exact Nat.zero_le _
            · exact ih (s - d)
            · exact Nat.zero_le _
      _ = w * w ^ k := by simp
      _ = w ^ (k + 1) := by rw [pow_succ']

def dpWin (w b k s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then dpCnt w b k 0 (s - d) else 0

theorem dpWin_zero (w b k : Nat) (hw : 0 < w) : dpWin w b k 0 = dpCnt w b k 0 0 := by
  unfold dpWin
  cases w with
  | zero => omega
  | succ w' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ x ∈ Finset.range w', (if x + 1 ≤ 0 then dpCnt (w' + 1) b k 0 (0 - (x + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [h0, Nat.zero_add]

theorem dpWin_succ (w b k s : Nat) (hw : 0 < w) :
    dpWin w b k (s + 1) + (if w ≤ s + 1 then dpCnt w b k 0 (s + 1 - w) else 0) =
      dpWin w b k s + dpCnt w b k 0 (s + 1) := by
  unfold dpWin
  cases w with
  | zero => omega
  | succ w' =>
    rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then dpCnt (w' + 1) b k 0 (s + 1 - d) else 0) (w' + 1)]
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl; intro d _
    by_cases hd : d ≤ s
    · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
    · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]

theorem dpCnt_zero_succ_eq_win_sub (w b k s : Nat) (hb : b < w) :
    dpCnt w b (k + 1) 0 s + (if b ≤ s then dpCnt w b k 0 (s - b) else 0) = dpWin w b k s := by
  conv_lhs => arg 1; unfold dpCnt; simp only [↓reduceIte]
  unfold dpWin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hb)]
  have hrest : ∑ d ∈ (Finset.range w).erase b,
      (if d ≤ s then if d = b then 0 else dpCnt w b k 0 (s - d) else 0) =
      ∑ d ∈ (Finset.range w).erase b, (if d ≤ s then dpCnt w b k 0 (s - d) else 0) := by
    apply Finset.sum_congr rfl; intro d hd
    rw [if_neg (Finset.ne_of_mem_erase hd)]
  rw [hrest]
  by_cases hbs : b ≤ s <;> simp [hbs]; omega

theorem dpWin_le_pow (w b k s : Nat) (hk : k ≤ 10) (hw : w ≤ 66) : dpWin w b k s < 2 ^ 61 := by
  unfold dpWin
  cases k with
  | zero =>
    calc ∑ d ∈ Finset.range w, (if d ≤ s then dpCnt w b 0 0 (s - d) else 0)
        ≤ ∑ _d ∈ Finset.range w, 1 := Finset.sum_le_sum fun d _ => by
            split_ifs
            · unfold dpCnt; split_ifs <;> omega
            · omega
      _ = w := by simp
      _ < 2 ^ 61 := by omega
  | succ k' =>
    have hpow : w ^ (k' + 1) ≤ 66 ^ 10 := by
      calc w ^ (k' + 1) ≤ 66 ^ (k' + 1) := Nat.pow_le_pow_left hw _
        _ ≤ 66 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have h54 : 66 ^ 10 < 2 ^ 61 := by decide
    calc ∑ d ∈ Finset.range w, (if d ≤ s then dpCnt w b (k' + 1) 0 (s - d) else 0)
        ≤ ∑ _d ∈ Finset.range w, w ^ k' := Finset.sum_le_sum fun d _ => by
            split_ifs
            · exact dpCnt_zero_succ_le_pow w b k' (s - d)
            · exact Nat.zero_le _
      _ = w * w ^ k' := by simp
      _ = w ^ (k' + 1) := by rw [pow_succ']
      _ < 2 ^ 61 := lt_of_le_of_lt hpow h54

theorem dpAtMost_lt_2p63 (w k maxC s : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hk : k ≤ 11) :
    dpAtMost w (w - 2) k maxC s < 2 ^ 63 := by
  have h0 : dpCnt w (w - 2) k 0 s ≤ 66 ^ 10 := by
    cases k with
    | zero => unfold dpCnt; split_ifs <;> decide
    | succ k' =>
      calc dpCnt w (w - 2) (k' + 1) 0 s ≤ w ^ k' := dpCnt_zero_succ_le_pow w (w - 2) k' s
        _ ≤ 66 ^ k' := Nat.pow_le_pow_left hw _
        _ ≤ 66 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : dpCnt w (w - 2) k 1 s ≤ 11 * 66 ^ 9 := by
    cases k with
    | zero => unfold dpCnt; simp
    | succ k' =>
      rw [dpCnt_one_eq_mul_zero w (w - 2) (by omega) (k' + 1) s (by omega)]
      split_ifs with hbs
      · cases k' with
        | zero => simp only [Nat.add_sub_cancel, dpCnt]; split_ifs <;> decide
        | succ k'' =>
          have hsub : k'' + 1 + 1 - 1 = k'' + 1 := by omega
          rw [hsub]
          have hle : dpCnt w (w - 2) (k'' + 1) 0 (s - (w - 2)) ≤ 66 ^ 9 :=
            calc dpCnt w (w - 2) (k'' + 1) 0 (s - (w - 2)) ≤ w ^ k'' := dpCnt_zero_succ_le_pow w (w - 2) k'' _
              _ ≤ 66 ^ k'' := Nat.pow_le_pow_left hw _
              _ ≤ 66 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.mul_le_mul (by omega) hle
      · exact Nat.zero_le _
  have h2 : dpCnt w (w - 2) k 2 s ≤ 55 * 66 ^ 8 := by
    rw [dpCnt_two_eq_mul_zero w (w - 2) (by omega)]
    split_ifs with hbs
    · have hcoeff : k * (k - 1) / 2 ≤ 55 := by
        have hkm : k * (k - 1) ≤ 11 * 10 := Nat.mul_le_mul hk (by omega)
        omega
      have hle : dpCnt w (w - 2) (k - 2) 0 (s - 2 * (w - 2)) ≤ 66 ^ 8 := by
        cases hkm2 : k - 2 with
        | zero => unfold dpCnt; split_ifs <;> decide
        | succ k'' =>
          calc dpCnt w (w - 2) (k'' + 1) 0 (s - 2 * (w - 2)) ≤ w ^ k'' := dpCnt_zero_succ_le_pow w (w - 2) k'' _
            _ ≤ 66 ^ k'' := Nat.pow_le_pow_left hw _
            _ ≤ 66 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.mul_le_mul hcoeff hle
    · exact Nat.zero_le _
  have hsum : 66 ^ 10 + 11 * 66 ^ 9 + 55 * 66 ^ 8 < 2 ^ 63 := by decide
  cases maxC with
  | zero => simp only [dpAtMost]; omega
  | succ m =>
    cases m with
    | zero => simp only [dpAtMost]; omega
    | succ _ => simp only [dpAtMost]; omega

theorem dpCnt_zero_lt_2p63 (w k s : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hk : k ≤ 11) :
    dpCnt w (w - 2) k 0 s < 2 ^ 63 := by
  have h := dpAtMost_lt_2p63 w k 0 s hw2 hw hk
  simpa [dpAtMost] using h

theorem dpCnt_one_lt_2p63 (w k s : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hk : k ≤ 11) :
    dpCnt w (w - 2) k 1 s < 2 ^ 63 := by
  have h := dpAtMost_lt_2p63 w k 1 s hw2 hw hk
  unfold dpAtMost at h; simp at h; omega

theorem dpCnt_two_lt_2p63 (w k s : Nat) (hw2 : 2 ≤ w) (hw : w ≤ 66) (hk : k ≤ 11) :
    dpCnt w (w - 2) k 2 s < 2 ^ 63 := by
  have h := dpAtMost_lt_2p63 w k 2 s hw2 hw hk
  unfold dpAtMost at h; simp at h; omega

theorem Dp0InMem.getMem_sub {s : MachineState} {base : Word} {nh w V : Nat}
    (hdp : Dp0InMem s base nh w V) {k sv d : Nat}
    (hk : k ≤ nh) (hd : d ≤ 64) (hsv : sv < ((V + 4) / 4) * 4 + d) :
    s.getMem (base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ sv then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (sv - d)) else 0#64 := by
  have hbase_eq : base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d) =
      base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv - 8 * d) := by
    rw [add_sub_assoc]
    congr 1
    exact (eq_sub_of_add_eq (by
      rw [bv_ofNat_add, show 8192 * k + 512 + 8 * sv - 8 * d + 8 * d = 8192 * k + 512 + 8 * sv by omega])).symm
  rw [hbase_eq]
  by_cases hds : d ≤ sv
  · rw [if_pos hds, show 8192 * k + 512 + 8 * sv - 8 * d = 8192 * k + 512 + 8 * (sv - d) by omega]
    exact (hdp k hk).2.1 (sv - d) (by omega)
  · rw [if_neg hds, show 8192 * k + 512 + 8 * sv - 8 * d = 8192 * k + 8 * (64 + sv - d) by omega]
    exact (hdp k hk).1 (64 + sv - d) (by omega)

/-- Extended signed lookup (`d ≤ 128`, e.g. `2 * 41 = 82` or `82 + 42 = 124`) using the untouched zero tail of row `k - 1`. -/
theorem Dp0InMem.getMem_sub2 {s : MachineState} {base : Word} {nh w V : Nat}
    (hdp : Dp0InMem s base nh w V) (hV : V ≤ 560) {k sv d : Nat}
    (hk1 : 1 ≤ k) (hk : k ≤ nh) (hd : d ≤ 128) (hsv : sv < ((V + 4) / 4) * 4 + d) :
    s.getMem (base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ sv then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (sv - d)) else 0#64 := by
  have hbase_eq : base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv) - BitVec.ofNat 64 (8 * d) =
      base + BitVec.ofNat 64 (8192 * k + 512 + 8 * sv - 8 * d) := by
    rw [add_sub_assoc]
    congr 1
    exact (eq_sub_of_add_eq (by
      rw [bv_ofNat_add, show 8192 * k + 512 + 8 * sv - 8 * d + 8 * d = 8192 * k + 512 + 8 * sv by omega])).symm
  rw [hbase_eq]
  by_cases hds : d ≤ sv
  · rw [if_pos hds, show 8192 * k + 512 + 8 * sv - 8 * d = 8192 * k + 512 + 8 * (sv - d) by omega]
    exact (hdp k hk).2.1 (sv - d) (by omega)
  · rw [if_neg hds]
    by_cases h64 : d ≤ sv + 64
    · rw [show 8192 * k + 512 + 8 * sv - 8 * d = 8192 * k + 8 * (64 + sv - d) by omega]
      exact (hdp k hk).1 (64 + sv - d) (by omega)
    · rw [show 8192 * k + 512 + 8 * sv - 8 * d = 8192 * (k - 1) + 512 + 8 * (960 + 64 + sv - d) by omega]
      exact (hdp (k - 1) (by omega)).2.2 (960 + 64 + sv - d) (by omega) (by omega)

theorem u128_mac_eq {acc x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hsum : acc + x * y < 2 ^ 128) :
    let lo := BitVec.ofNat 64 (acc % 2 ^ 64) + BitVec.ofNat 64 x * BitVec.ofNat 64 y
    let carry : Word := if lo.ult (BitVec.ofNat 64 x * BitVec.ofNat 64 y) then 1#64 else 0#64
    let hi := BitVec.ofNat 64 (acc / 2 ^ 64) + rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) + carry
    lo = BitVec.ofNat 64 ((acc + x * y) % 2 ^ 64) ∧
    hi = BitVec.ofNat 64 ((acc + x * y) / 2 ^ 64) := by
  intro lo carry hi
  have hmul_lo : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 ((x * y) % 2 ^ 64) := by
    rw [bv_ofNat_mul]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hmul_hi : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 ((x * y) / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt]
    have h1 : x * y < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
    have h2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← pow_add]
    omega
  have hadd := u128_add_eq hsum
  have hlo_eq : lo = BitVec.ofNat 64 (acc % 2 ^ 64) + BitVec.ofNat 64 ((x * y) % 2 ^ 64) := by
    dsimp only [lo]; rw [hmul_lo]
  have hcarry_eq : carry = if (BitVec.ofNat 64 (acc % 2 ^ 64) + BitVec.ofNat 64 ((x * y) % 2 ^ 64)).ult
      (BitVec.ofNat 64 ((x * y) % 2 ^ 64)) then 1#64 else 0#64 := by
    dsimp only [carry]; rw [hlo_eq, hmul_lo]
  have hhi_eq : hi = BitVec.ofNat 64 (acc / 2 ^ 64) + BitVec.ofNat 64 ((x * y) / 2 ^ 64) +
      (if (BitVec.ofNat 64 (acc % 2 ^ 64) + BitVec.ofNat 64 ((x * y) % 2 ^ 64)).ult
        (BitVec.ofNat 64 ((x * y) % 2 ^ 64)) then 1#64 else 0#64) := by
    dsimp only [hi]; rw [hmul_hi, hcarry_eq]
  rw [hlo_eq, hhi_eq]
  exact hadd

end ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
