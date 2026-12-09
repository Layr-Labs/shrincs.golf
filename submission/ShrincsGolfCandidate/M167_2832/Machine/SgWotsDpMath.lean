import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.WotsCode

/-!
# `M167_2832` WOTS+C MitM DP Math, Bounds & Memory Predicates (`SgWotsDpMath.lean`)

Proves:
1. Exact identities & 63-bit overflow bounds on `WotsCode.dpCnt`, `dpAtMost`, `mitmPref`.
2. 64-bit / 128-bit RV64IM arithmetic helpers (`sg_mulhu_toNat`, `bv_ofNat_add_sub_eq`,
   `bv_andi_neg4`, `u128_add_mul`, `accessValid_of_align8`).
3. Memory predicates `Dp0Zeroed`, `Dp0RowAt`, `Dp0TableAt`, `CumATableAt` and frame lemmas.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open scoped BigOperators

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Mathematical Identities & Overflow Bounds for `WotsCode.dpCnt` -/

theorem dpCnt_zero_above (w b : Nat) : ∀ k s, k * (w - 1) < s → dpCnt w b k 0 s = 0 := by
  intro k; induction k with
  | zero => intro s hs; simp [dpCnt, show s ≠ 0 by omega]
  | succ k ih =>
    intro s hs; rw [dpCnt]; apply Finset.sum_eq_zero; intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    by_cases hds : d ≤ s
    · rw [if_pos hds]
      by_cases hdb : d = b
      · simp [hdb]
      · rw [if_neg hdb]; exact ih (s - d) (by rw [Nat.add_mul, Nat.one_mul] at hs; omega)
    · rw [if_neg hds]

/-- Exact 1-step-1 identity: `dpCnt w b k 1 s = if b ≤ s then k * dpCnt w b (k - 1) 0 (s - b) else 0`. -/
theorem dpCnt_one_eq (w b : Nat) (hb : b < w) :
    ∀ k s, dpCnt w b k 1 s = if b ≤ s then k * dpCnt w b (k - 1) 0 (s - b) else 0 := by
  intro k; induction k with
  | zero => intro s; simp [dpCnt]
  | succ k ih =>
    intro s; rw [dpCnt]
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [↓reduceIte, Nat.one_ne_zero, Nat.sub_self]
    by_cases hbs : b ≤ s
    · rw [if_pos hbs, if_pos hbs, Nat.add_sub_cancel]
      cases k with
      | zero =>
        have h0 : ∑ d ∈ (Finset.range w).erase b,
            (if d ≤ s then if d = b then dpCnt w b 0 0 (s - d) else dpCnt w b 0 1 (s - d) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro d hd
          have hne : d ≠ b := (Finset.mem_erase.mp hd).1
          simp [hne, dpCnt]
        rw [h0, Nat.add_zero, Nat.one_mul]
      | succ k' =>
        have hsum : ∑ d ∈ (Finset.range w).erase b,
            (if d ≤ s then if d = b then dpCnt w b (k' + 1) 0 (s - d) else dpCnt w b (k' + 1) 1 (s - d) else 0) =
            (k' + 1) * dpCnt w b (k' + 1) 0 (s - b) := by
          rw [dpCnt, Finset.mul_sum, ← Finset.add_sum_erase _ _ hmem]
          simp only [↓reduceIte, ite_self, mul_zero, zero_add]
          apply Finset.sum_congr rfl; intro d hd
          have hne : d ≠ b := (Finset.mem_erase.mp hd).1
          rw [if_neg hne, if_neg hne, ih (s - d)]
          by_cases hdsb : d ≤ s - b
          · rw [if_pos (by omega), if_pos (by omega), if_pos hdsb]
            simp only [Nat.add_sub_cancel, show s - d - b = s - b - d by omega]
          · rw [if_neg hdsb, mul_zero]
            by_cases hds : d ≤ s
            · rw [if_pos hds, if_neg (by omega)]
            · rw [if_neg hds]
        rw [hsum]; ring
    · rw [if_neg hbs, if_neg hbs, Nat.zero_add]
      apply Finset.sum_eq_zero; intro d hd
      have hne : d ≠ b := (Finset.mem_erase.mp hd).1
      by_cases hds : d ≤ s
      · rw [if_pos hds, if_neg hne, ih (s - d), if_neg (by omega)]
      · rw [if_neg hds]

/-- Exact 2-step-1 identity: `dpCnt w b k 2 s = if 2 * b ≤ s then (k * (k - 1) / 2) * dpCnt w b (k - 2) 0 (s - 2 * b) else 0`. -/
theorem dpCnt_two_eq (w b : Nat) (hb : b < w) :
    ∀ k s, dpCnt w b k 2 s = if 2 * b ≤ s then (k * (k - 1) / 2) * dpCnt w b (k - 2) 0 (s - 2 * b) else 0 := by
  intro k; induction k with
  | zero => intro s; simp [dpCnt]
  | succ k ih =>
    intro s; rw [dpCnt]
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) - 1 = 1 by decide]
    rw [dpCnt_one_eq w b hb]
    have htermB : (if b ≤ s then if b ≤ s - b then k * dpCnt w b (k - 1) 0 (s - b - b) else 0 else 0) =
        if 2 * b ≤ s then k * dpCnt w b (k - 1) 0 (s - 2 * b) else 0 := by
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

/-- Total count over any prefix of sums is bounded by `(w - 1)^k`. -/
theorem dpCnt_sum_le_pow (w b : Nat) (hb : b < w) :
    ∀ k N, (∑ s ∈ Finset.range N, dpCnt w b k 0 s) ≤ (w - 1) ^ k := by
  intro k; induction k with
  | zero =>
    intro N; rw [pow_zero]
    cases N with
    | zero => simp
    | succ N' =>
      rw [Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range N', dpCnt w b 0 0 (x + 1) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [dpCnt]
      rw [h0, Nat.zero_add]; simp [dpCnt]
  | succ k ih =>
    intro N
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    have hstep : ∀ s, dpCnt w b (k + 1) 0 s =
        ∑ d ∈ (Finset.range w).erase b, if d ≤ s then dpCnt w b k 0 (s - d) else 0 := by
      intro s; rw [dpCnt, ← Finset.add_sum_erase _ _ hmem]
      simp only [↓reduceIte, ite_self, Nat.zero_add]
      apply Finset.sum_congr rfl; intro d hd
      have hne : d ≠ b := (Finset.mem_erase.mp hd).1
      split_ifs <;> simp [hne]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ d ∈ (Finset.range w).erase b,
        (∑ s ∈ Finset.range N, if d ≤ s then dpCnt w b k 0 (s - d) else 0) ≤ (w - 1) ^ k := by
      intro d _
      by_cases hdN : d ≤ N
      · have hsplit : (∑ s ∈ Finset.range N, if d ≤ s then dpCnt w b k 0 (s - d) else 0) =
            ∑ t ∈ Finset.range (N - d), dpCnt w b k 0 t := by
          conv_lhs => rw [show N = d + (N - d) by omega, Finset.sum_range_add]
          have hlo : ∑ x ∈ Finset.range d, (if d ≤ x then dpCnt w b k 0 (x - d) else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by rw [if_neg (by have := Finset.mem_range.mp hx; omega)]
          rw [hlo, Nat.zero_add]
          apply Finset.sum_congr rfl; intro t _
          rw [if_pos (by omega), show d + t - d = t by omega]
        rw [hsplit]; exact ih (N - d)
      · have h0 : ∑ s ∈ Finset.range N, (if d ≤ s then dpCnt w b k 0 (s - d) else 0) = 0 :=
          Finset.sum_eq_zero fun s hs => by rw [if_neg (by have := Finset.mem_range.mp hs; omega)]
        rw [h0]; exact Nat.zero_le _
    calc (∑ d ∈ (Finset.range w).erase b, ∑ s ∈ Finset.range N, if d ≤ s then dpCnt w b k 0 (s - d) else 0)
        ≤ ∑ _d ∈ (Finset.range w).erase b, (w - 1) ^ k := Finset.sum_le_sum hinner
      _ = ((Finset.range w).erase b).card * (w - 1) ^ k := by simp
      _ = (w - 1) * (w - 1) ^ k := by rw [Finset.card_erase_of_mem hmem, Finset.card_range]
      _ = (w - 1) ^ (k + 1) := by rw [pow_succ']

/-- Tight 1-power-lower bound: `dpCnt w b k 0 s ≤ (w - 1)^(k - 1)` (gives `< 2^58` for `w ≤ 54, k ≤ 11`). -/
theorem dpCnt_le_pow_pred (w b : Nat) (hb : b < w) :
    ∀ k s, dpCnt w b k 0 s ≤ (w - 1) ^ (k - 1) := by
  intro k; cases k with
  | zero => intro s; simp only [Nat.zero_sub, pow_zero, dpCnt]; split_ifs <;> omega
  | succ k =>
    intro s; simp only [Nat.add_sub_cancel]
    have hle : dpCnt w b (k + 1) 0 s ≤ ∑ t ∈ Finset.range (s + 1), dpCnt w b k 0 t := by
      rw [dpCnt]
      have hsub : (∑ d ∈ Finset.range w,
          if d ≤ s then if d = b then if (0 : Nat) = 0 then 0 else dpCnt w b k (0 - 1) (s - d)
            else dpCnt w b k 0 (s - d) else 0) ≤
          ∑ d ∈ Finset.range (s + 1), dpCnt w b k 0 (s - d) := by
        have h1 : ∀ d ∈ Finset.range w,
            (if d ≤ s then if d = b then if (0 : Nat) = 0 then 0 else dpCnt w b k (0 - 1) (s - d)
              else dpCnt w b k 0 (s - d) else 0) ≤
            if d ≤ s then dpCnt w b k 0 (s - d) else 0 := by
          intro d _; split_ifs <;> omega
        calc _ ≤ ∑ d ∈ Finset.range w, if d ≤ s then dpCnt w b k 0 (s - d) else 0 := Finset.sum_le_sum h1
          _ ≤ ∑ d ∈ Finset.range (max w (s + 1)), if d ≤ s then dpCnt w b k 0 (s - d) else 0 := by
              apply Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
          _ = ∑ d ∈ Finset.range (s + 1), dpCnt w b k 0 (s - d) := by
              conv_lhs => rw [show max w (s + 1) = (s + 1) + (max w (s + 1) - (s + 1)) by omega, Finset.sum_range_add]
              have hhi : ∑ x ∈ Finset.range (max w (s + 1) - (s + 1)),
                  (if s + 1 + x ≤ s then dpCnt w b k 0 (s - (s + 1 + x)) else 0) = 0 :=
                Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
              rw [hhi, Nat.add_zero]
              apply Finset.sum_congr rfl; intro d hd
              rw [if_pos (by have := Finset.mem_range.mp hd; omega)]
      have hrev : (∑ d ∈ Finset.range (s + 1), dpCnt w b k 0 (s - d)) =
          ∑ t ∈ Finset.range (s + 1), dpCnt w b k 0 t := by
        refine Finset.sum_bij (fun d _ => s - d)
          (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
          (fun d1 hd1 d2 hd2 h => by have := Finset.mem_range.mp hd1; have := Finset.mem_range.mp hd2; omega)
          (fun t ht => ⟨s - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
            by have := Finset.mem_range.mp ht; omega⟩)
          (fun _ _ => rfl)
      omega
    exact le_trans hle (dpCnt_sum_le_pow w b hb k (s + 1))

theorem dpCnt_zero_lt_pow63 {w k s : Nat} (hw2 : 2 ≤ w) (hw54 : w ≤ 66) (hk : k ≤ 11) :
    dpCnt w (w - 2) k 0 s < 2 ^ 63 := by
  have h1 := dpCnt_le_pow_pred w (w - 2) (by omega) k s
  have h2 : (w - 1) ^ (k - 1) ≤ 65 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (by omega))
  exact lt_of_le_of_lt (le_trans h1 h2) (by decide)

theorem dpCnt_one_lt_pow63 {w k s : Nat} (hw2 : 2 ≤ w) (hw54 : w ≤ 66) (hk : k ≤ 11) :
    dpCnt w (w - 2) k 1 s < 2 ^ 63 := by
  rw [dpCnt_one_eq w (w - 2) (by omega)]
  split_ifs
  · have h1 := dpCnt_le_pow_pred w (w - 2) (by omega) (k - 1) (s - (w - 2))
    have h2 : (w - 1) ^ (k - 1 - 1) ≤ 65 ^ 9 :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : k * dpCnt w (w - 2) (k - 1) 0 (s - (w - 2)) ≤ 11 * 65 ^ 9 :=
      Nat.mul_le_mul hk (le_trans h1 h2)
    exact lt_of_le_of_lt h3 (by decide)
  · decide

theorem dpCnt_two_lt_pow63 {w k s : Nat} (hw2 : 2 ≤ w) (hw54 : w ≤ 66) (hk : k ≤ 11) :
    dpCnt w (w - 2) k 2 s < 2 ^ 63 := by
  rw [dpCnt_two_eq w (w - 2) (by omega)]
  split_ifs
  · have h1 := dpCnt_le_pow_pred w (w - 2) (by omega) (k - 2) (s - 2 * (w - 2))
    have h2 : (w - 1) ^ (k - 2 - 1) ≤ 65 ^ 8 :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (by omega))
    have hcoeff : k * (k - 1) / 2 ≤ 55 := by
      have hkm : k * (k - 1) ≤ 11 * 10 := Nat.mul_le_mul hk (by omega)
      omega
    have h3 : (k * (k - 1) / 2) * dpCnt w (w - 2) (k - 2) 0 (s - 2 * (w - 2)) ≤ 55 * 65 ^ 8 :=
      Nat.mul_le_mul hcoeff (le_trans h1 h2)
    exact lt_of_le_of_lt h3 (by decide)
  · decide

theorem dpAtMost_lt_pow63 {w k maxC s : Nat} (hw2 : 2 ≤ w) (hw54 : w ≤ 66) (hk : k ≤ 11) :
    dpAtMost w (w - 2) k maxC s < 2 ^ 63 := by
  have h0 : dpCnt w (w - 2) k 0 s ≤ 65 ^ 10 :=
    le_trans (dpCnt_le_pow_pred w (w - 2) (by omega) k s)
      (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (by omega)))
  have h1 : dpCnt w (w - 2) k 1 s ≤ 11 * 65 ^ 9 := by
    rw [dpCnt_one_eq w (w - 2) (by omega)]; split_ifs
    · exact Nat.mul_le_mul hk (le_trans (dpCnt_le_pow_pred w (w - 2) (by omega) (k - 1) (s - (w - 2)))
        (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (by omega))))
    · exact Nat.zero_le _
  have h2 : dpCnt w (w - 2) k 2 s ≤ 55 * 65 ^ 8 := by
    rw [dpCnt_two_eq w (w - 2) (by omega)]; split_ifs
    · have hcoeff : k * (k - 1) / 2 ≤ 55 := by
        have hkm : k * (k - 1) ≤ 11 * 10 := Nat.mul_le_mul hk (by omega)
        omega
      exact Nat.mul_le_mul hcoeff (le_trans (dpCnt_le_pow_pred w (w - 2) (by omega) (k - 2) (s - 2 * (w - 2)))
        (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (by omega))))
    · exact Nat.zero_le _
  unfold dpAtMost
  cases maxC with
  | zero => exact lt_of_le_of_lt h0 (by decide)
  | succ m =>
    cases m with
    | zero => exact lt_of_le_of_lt (Nat.add_le_add h0 h1) (by decide)
    | succ _ => exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add h0 h1) h2) (by decide)

theorem mitmPref_mono (w b l0 l1 maxC V : Nat) : ∀ {m n}, m ≤ n →
    mitmPref w b l0 l1 maxC V m ≤ mitmPref w b l0 l1 maxC V n := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => rw [mitmPref]; omega

theorem mitmPref_le_total (l : Nat) {n : Nat} (hn : n ≤ htV l + 1) :
    mitmPref (htW l) (htW l - 2) (htHalfL0 l) (htHalfL1 l) (htC l) (htV l) n ≤ N_HTX l := by
  rw [← mitmPref_total l]; exact mitmPref_mono _ _ _ _ _ _ hn

theorem nhtx_lt_pow128 (l : Nat) : N_HTX l < 2 ^ 128 := by
  rcases l with _ | _ | _ | _ | k <;> simp [N_HTX, N_HTX_0, N_HTX_2]

/-! ### Section 2: 64-Bit / 128-Bit Arithmetic Helpers (`mulhu`, `u128_add_mul`, `andi -4`) -/

theorem accessValid_of_align8 {a : Word} (h8 : a.toNat % 8 = 0) (hhi : a.toNat + 8 ≤ MEMORY_BYTES) :
    accessValid a 8 = true :=
  accessValid_of_nat a 8 hhi h8

theorem sg_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have ha128 : a.toNat < 2 ^ 128 := lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hb128 : b.toNat < 2 ^ 128 := lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
  have h1 : a.toNat * b.toNat < 2 ^ 128 := by
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  rw [Nat.mod_eq_of_lt h1]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))

theorem bv_ofNat_add_sub_eq {a b c d : Nat} (h : a + b = d + c) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b - BitVec.ofNat 64 c = BitVec.ofNat 64 d := by
  rw [bv_ofNat_add, h, ← bv_ofNat_add]; abel

theorem bv_andi_neg4 (y : Nat) :
    BitVec.ofNat 64 y &&& (0xfffffffffffffffc#64 : Word) = BitVec.ofNat 64 ((y / 4) * 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hmask : Nat.testBit 0xfffffffffffffffc i = decide (2 ≤ i) := by
    revert i hi; decide
  rw [hmask]
  by_cases hi2 : 2 ≤ i
  · rw [decide_eq_true hi2, Bool.and_true]
    rw [show (y / 4) * 4 = (y >>> 2) <<< 2 by simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
      Nat.testBit_shiftLeft, decide_eq_true hi2, Bool.true_and, Nat.testBit_shiftRight,
      show 2 + (i - 2) = i by omega]
  · rw [decide_eq_false hi2, Bool.and_false]
    rw [show (y / 4) * 4 = (y >>> 2) <<< 2 by simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
      Nat.testBit_shiftLeft, decide_eq_false hi2, Bool.false_and]

/-- Exact 128-bit fused multiply-accumulate `(accLo, accHi) + x * y` for RV64IM (`mul`/`mulhu`/`add`/`sltu`). -/
theorem u128_add_mul {acc x y : Nat}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (htot : acc + x * y < 2 ^ 128) :
    let plo := BitVec.ofNat 64 x * BitVec.ofNat 64 y
    let phi := rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)
    let lo' := BitVec.ofNat 64 acc + plo
    let cy  := if BitVec.ult lo' plo then (1#64 : Word) else 0#64
    let hi' := BitVec.ofNat 64 (acc / 2 ^ 64) + phi + cy
    lo' = BitVec.ofNat 64 (acc + x * y) ∧
    hi' = BitVec.ofNat 64 ((acc + x * y) / 2 ^ 64) := by
  dsimp only
  have hplo_eq : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, BitVec.toNat_ofNat]
  have hplo_nat : (BitVec.ofNat 64 x * BitVec.ofNat 64 y).toNat = (x * y) % 2 ^ 64 := by
    rw [hplo_eq, BitVec.toNat_ofNat]
  have hphi_nat : (rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).toNat = (x * y) / 2 ^ 64 := by
    rw [sg_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy]
  have hlo' : BitVec.ofNat 64 acc + BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (acc + x * y) := by
    rw [hplo_eq, bv_ofNat_add]
  refine ⟨hlo', ?_⟩
  have hacc_hi_lt : acc / 2 ^ 64 < 2 ^ 64 := by
    have : acc < 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]; omega
    exact Nat.div_lt_of_lt_mul this
  have htot_hi_lt : (acc + x * y) / 2 ^ 64 < 2 ^ 64 := by
    have : acc + x * y < 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]; omega
    exact Nat.div_lt_of_lt_mul this
  have hcy_val : (if BitVec.ult (BitVec.ofNat 64 acc + BitVec.ofNat 64 x * BitVec.ofNat 64 y)
      (BitVec.ofNat 64 x * BitVec.ofNat 64 y) then (1#64 : Word) else 0#64).toNat =
      (acc % 2 ^ 64 + (x * y) % 2 ^ 64) / 2 ^ 64 := by
    rw [hlo']
    have hult : BitVec.ult (BitVec.ofNat 64 (acc + x * y)) (BitVec.ofNat 64 x * BitVec.ofNat 64 y) = true ↔
        2 ^ 64 ≤ acc % 2 ^ 64 + (x * y) % 2 ^ 64 := by
      rw [bv_ult_iff, BitVec.toNat_ofNat, hplo_nat]
      have hmod : (acc + x * y) % 2 ^ 64 = (acc % 2 ^ 64 + (x * y) % 2 ^ 64) % 2 ^ 64 := Nat.add_mod _ _ _
      rw [hmod]
      have ha := Nat.mod_lt acc (by decide : 0 < 2 ^ 64)
      have hb := Nat.mod_lt (x * y) (by decide : 0 < 2 ^ 64)
      by_cases hge : 2 ^ 64 ≤ acc % 2 ^ 64 + (x * y) % 2 ^ 64
      · have : (acc % 2 ^ 64 + (x * y) % 2 ^ 64) % 2 ^ 64 = acc % 2 ^ 64 + (x * y) % 2 ^ 64 - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have ha := Nat.mod_lt acc (by decide : 0 < 2 ^ 64)
    have hb := Nat.mod_lt (x * y) (by decide : 0 < 2 ^ 64)
    by_cases hge : 2 ^ 64 ≤ acc % 2 ^ 64 + (x * y) % 2 ^ 64
    · rw [if_pos (hult.mpr hge)]
      have h1 : (acc % 2 ^ 64 + (x * y) % 2 ^ 64) / 2 ^ 64 = 1 := by
        rw [Nat.div_eq_sub_div (by decide) hge, Nat.div_eq_of_lt (by omega)]
      rw [h1]; rfl
    · rw [if_neg (mt hult.mp hge)]
      have h0 : (acc % 2 ^ 64 + (x * y) % 2 ^ 64) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0]; rfl
  have hdiv : (acc + x * y) / 2 ^ 64 = acc / 2 ^ 64 + (x * y) / 2 ^ 64 + (acc % 2 ^ 64 + (x * y) % 2 ^ 64) / 2 ^ 64 := by
    have h1 := Nat.div_add_mod acc (2 ^ 64)
    have h2 := Nat.div_add_mod (x * y) (2 ^ 64)
    have h3 := Nat.div_add_mod (acc % 2 ^ 64 + (x * y) % 2 ^ 64) (2 ^ 64)
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt hacc_hi_lt, hphi_nat, hcy_val,
    bv_ofNat_toNat_of_lt htot_hi_lt]
  have hlt1 : acc / 2 ^ 64 + (x * y) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega), hdiv]

/-! ### Section 3: Memory Predicates (`Dp0Zeroed`, `Dp0RowAt`, `Dp0TableAt`, `CumATableAt`) -/

def dp0Range (dpBase : Word) : Nat × Nat := (dpBase.toNat, dpBase.toNat + 0x18000)

def cumARange : Nat × Nat := (0x40000, 0x43490)

/-- Rounded row length `((V + 4) / 4) * 4` (`412` for Shape A, `472` for Shape B). -/
abbrev dp0RowLen (V : Nat) : Nat := ((V + 4) / 4) * 4

/-- Zero-initialized 96 KiB region `[dpBase, dpBase + 0x18000)` before `build_dp0_only`. -/
def Dp0Zeroed (s : MachineState) (dpBase : Word) : Prop :=
  ∀ off < 12 * 1024, s.getMem (dpBase + BitVec.ofNat 64 (8 * off)) = 0#64

/-- Row `k` of `dp0` at `dpBase + 8192*k`: 64 zero padding words + exact `dpCnt` for `s < dp0RowLen V` + untouched zero tail. -/
def Dp0RowAt (s : MachineState) (dpBase : Word) (w V k : Nat) : Prop :=
  (∀ i < 64, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 8 * i)) = 0#64) ∧
  (∀ t < dp0RowLen V, s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t)) =
    BitVec.ofNat 64 (dpCnt w (w - 2) k 0 t)) ∧
  (∀ t, dp0RowLen V ≤ t → t < 960 → s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t)) = 0#64)

/-- Full DP0 table for rows `0..nh`. -/
def Dp0TableAt (s : MachineState) (dpBase : Word) (nh w V : Nat) : Prop :=
  ∀ k ≤ nh, Dp0RowAt s dpBase w V k

/-- Unified read from row `k` at signed offset `t - d` (handling negative zero-padding `t < d` for `d ≤ 64`). -/
theorem Dp0RowAt.read_sub {s : MachineState} {dpBase : Word} {w V k t d : Nat}
    (hrow : Dp0RowAt s dpBase w V k) (ht : t < dp0RowLen V) (hd : d ≤ 64) :
    s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ t then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (t - d)) else 0#64 := by
  have haddr : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t) - BitVec.ofNat 64 (8 * d) =
      dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t - 8 * d) := by
    rw [add_sub_assoc]; congr 1
    have hsum : BitVec.ofNat 64 (8192 * k + 512 + 8 * t - 8 * d) + BitVec.ofNat 64 (8 * d) =
        BitVec.ofNat 64 (8192 * k + 512 + 8 * t) := by rw [bv_ofNat_add]; congr 1; omega
    rw [← hsum]; abel
  rw [haddr]
  by_cases hdt : d ≤ t
  · rw [if_pos hdt, show 8192 * k + 512 + 8 * t - 8 * d = 8192 * k + 512 + 8 * (t - d) by omega]
    exact hrow.2.1 (t - d) (by omega)
  · rw [if_neg hdt, show 8192 * k + 512 + 8 * t - 8 * d = 8192 * k + 8 * (64 + t - d) by omega]
    exact hrow.1 (64 + t - d) (by omega)

/-- Extended signed lookup (`d ≤ 128`) using the untouched zero tail of row `k - 1`. -/
theorem Dp0TableAt.read_sub2 {s : MachineState} {dpBase : Word} {nh w V k t d : Nat}
    (hdp : Dp0TableAt s dpBase nh w V) (hV : V ≤ 560) (hk1 : 1 ≤ k) (hk : k ≤ nh)
    (ht : t < dp0RowLen V + d) (hd : d ≤ 128) :
    s.getMem (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t) - BitVec.ofNat 64 (8 * d)) =
      if d ≤ t then BitVec.ofNat 64 (dpCnt w (w - 2) k 0 (t - d)) else 0#64 := by
  have haddr : dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t) - BitVec.ofNat 64 (8 * d) =
      dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * t - 8 * d) := by
    rw [add_sub_assoc]; congr 1
    have hsum : BitVec.ofNat 64 (8192 * k + 512 + 8 * t - 8 * d) + BitVec.ofNat 64 (8 * d) =
        BitVec.ofNat 64 (8192 * k + 512 + 8 * t) := by rw [bv_ofNat_add]; congr 1; omega
    rw [← hsum]; abel
  rw [haddr]
  by_cases hdt : d ≤ t
  · rw [if_pos hdt, show 8192 * k + 512 + 8 * t - 8 * d = 8192 * k + 512 + 8 * (t - d) by omega]
    exact (hdp k hk).2.1 (t - d) (by omega)
  · rw [if_neg hdt]
    by_cases h64 : d ≤ t + 64
    · rw [show 8192 * k + 512 + 8 * t - 8 * d = 8192 * k + 8 * (64 + t - d) by omega]
      exact (hdp k hk).1 (64 + t - d) (by omega)
    · rw [show 8192 * k + 512 + 8 * t - 8 * d = 8192 * (k - 1) + 512 + 8 * (960 + 64 + t - d) by omega]
      exact (hdp (k - 1) (by omega)).2.2 (960 + 64 + t - d) (by unfold dp0RowLen; omega) (by omega)

theorem Dp0TableAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {dpBase : Word} {nh w V : Nat}
    (hm : MemEqOutside ranges s t) (hd : Dp0TableAt s dpBase nh w V)
    (hnh : nh ≤ 11) (hV : V ≤ 560) (hhi : dpBase.toNat + 0x18000 ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ ranges, dpBase.toNat + 0x18000 ≤ r.1 ∨ r.2 ≤ dpBase.toNat) :
    Dp0TableAt t dpBase nh w V := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro k hk
  refine ⟨fun i hi => ?_, fun u hu => ?_, fun u hlo hhiU => ?_⟩
  · have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 8 * i)).toNat = dpBase.toNat + (8192 * k + 8 * i) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm _ (fun r hr => by rw [hnat]; rcases hdisj r hr with h | h; left; omega; right; omega)]
    exact (hd k hk).1 i hi
  · unfold dp0RowLen at hu
    have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * u)).toNat =
        dpBase.toNat + (8192 * k + 512 + 8 * u) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm _ (fun r hr => by rw [hnat]; rcases hdisj r hr with h | h; left; omega; right; omega)]
    exact (hd k hk).2.1 u hu
  · have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * u)).toNat =
        dpBase.toNat + (8192 * k + 512 + 8 * u) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm _ (fun r hr => by rw [hnat]; rcases hdisj r hr with h | h; left; omega; right; omega)]
    exact (hd k hk).2.2 u hlo hhiU

/-- Exact 128-bit cumulative prefix entry `CUM_A[s0]` for `s0 ∈ [0, 399]`. -/
def cumAVal (s0 : Nat) : Nat :=
  mitmPref 43 41 11 11 2 398 s0

theorem cumAVal_mono {i j : Nat} (hij : i ≤ j) : cumAVal i ≤ cumAVal j :=
  mitmPref_mono 43 41 11 11 2 398 hij

theorem cumAVal_399 : cumAVal 399 = N_HTX 0 := by
  exact mitmPref_total 0

theorem cumAVal_lt_pow128 {idx : Nat} (hidx : idx ≤ 399) : cumAVal idx < 2 ^ 128 :=
  lt_of_le_of_lt (le_trans (cumAVal_mono hidx) (le_of_eq cumAVal_399)) (nhtx_lt_pow128 0)

/-- Cumulative 128-bit prefix table `CUM_A[0..399]` at `ADDR_CUM_A = 0x40000`. -/
def CumATableAt (s : MachineState) : Prop :=
  ∀ idx ≤ 399,
    s.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)) = BitVec.ofNat 64 (cumAVal idx) ∧
    s.getMem (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)) = BitVec.ofNat 64 (cumAVal idx / 2 ^ 64)

theorem CumATableAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside ranges s t) (hc : CumATableAt s)
    (hdisj : ∀ r ∈ ranges, 0x43490 ≤ r.1 ∨ r.2 ≤ 0x40000) :
    CumATableAt t := by
  intro idx hidx
  have h0 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx)).toNat = 0x40000 + 16 * idx := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  have h8 : (ADDR_CUM_A + BitVec.ofNat 64 (16 * idx + 8)).toNat = 0x40000 + 16 * idx + 8 := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_CUM_A]; omega
  exact ⟨(hm _ (fun r hr => by rw [h0]; rcases hdisj r hr with h | h; left; omega; right; omega)).trans (hc idx hidx).1,
         (hm _ (fun r hr => by rw [h8]; rcases hdisj r hr with h | h; left; omega; right; omega)).trans (hc idx hidx).2⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
