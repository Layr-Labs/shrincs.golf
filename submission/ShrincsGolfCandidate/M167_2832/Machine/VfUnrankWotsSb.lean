import ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

/-!
# `M167_2832` WOTS+C MitM Unranking: Shape-B 4-Way Jump & Linear Split Search (`VfUnrankWotsSb.lean`)

Proves `uwm_sb_full_spec` (`CODE_unrank_wots_mitm[84..252]`):
1. 4-way midpoint jump (`[84..163]`) comparing `rk` against `mitmPref 53 51 10 11 475` at `119, 238, 357`
   and subtracting the corresponding prefix so `s0Init ∈ {0, 119, 238, 357}` and `rem ≤ 118`.
2. Pointer init (`[164..183]`) and linear scan (`[184..252]`) over `Dp0InMem s ADDR_DP0_B 11 53 475`
   in `≤ 6610` steps / `≤ 10200` cycles with zero memory writes, computing
   `(s0*, rem*) = mitmFindS0 53 51 10 11 475 rk 0` and selecting `c0 ∈ {0, 1, 2}`, `rem''`,
   and `rCnt = dpAtMost 53 51 11 (2 - c0) (475 - s0*)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsBs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def uwmSbClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-! ### Fast O(V) Computation of `mitmPref 53 51 10 11 475` at `119, 238, 357` -/

private theorem getD_drop (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  have h := getD_drop l k 0; rw [Nat.add_zero] at h; rw [← h]; cases l.drop k <;> rfl

private theorem tail_drop (l : List Nat) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by rw [List.tail_drop]

private theorem getD_replicate_append (m : Nat) (l : List Nat) (s : Nat) :
    (List.replicate m 0 ++ l).getD s 0 = if m ≤ s then l.getD (s - m) 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate]
  by_cases h : s < m
  · rw [if_pos h, if_neg (by omega), List.getElem?_replicate, if_pos h]; rfl
  · rw [if_neg h, if_pos (by omega)]

private theorem getD_reverse_drop (l : List Nat) (hl : l.length = 476) (m s : Nat) (hs : s ≤ 475) :
    (l.reverse.drop m).getD s 0 = if m ≤ 475 - s then l.getD (475 - s - m) 0 else 0 := by
  rw [getD_drop]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : m ≤ 475 - s
  · rw [if_pos h, List.getElem?_reverse (by rw [hl]; omega), hl]
    congr 2; omega
  · rw [if_neg h, List.getElem?_eq_none (by rw [List.length_reverse, hl]; omega)]; rfl

private def convBGo : Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => acc.reverse
  | n + 1, win, front, backW, backB, acc =>
    let win' := win + front.headD 0 - backW.headD 0
    let val := win' - backB.headD 0
    convBGo n win' front.tail backW.tail backB.tail (val :: acc)

private def convBStep (prev : List Nat) : List Nat :=
  convBGo 476 0 prev (List.replicate 53 0 ++ prev) (List.replicate 51 0 ++ prev) []

private def dp0RowB : Nat → List Nat
  | 0 => 1 :: List.replicate 475 0
  | k + 1 => convBStep (dp0RowB k)

private theorem dp0_win_sum (w : Nat) (f : Nat → Nat) :
    ∀ s, (∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0) + (if w ≤ s then f (s - w) else 0) =
      (if s = 0 then 0 else ∑ d ∈ Finset.range w, if d ≤ s - 1 then f (s - 1 - d) else 0) + f s := by
  intro s
  cases s with
  | zero =>
    by_cases hwp : 0 < w
    · have hw0 : ¬ (w ≤ 0) := by omega
      rw [if_neg hw0, Nat.add_zero, if_pos rfl, Nat.zero_add,
        show w = (w - 1) + 1 by omega, Finset.sum_range_succ']
      simp
    · have : w = 0 := by omega
      subst this; simp
  | succ s' =>
    rw [if_neg (Nat.succ_ne_zero s'), Nat.add_sub_cancel]
    by_cases hwp : 0 < w
    · have hL : (∑ d ∈ Finset.range w, if d ≤ s' + 1 then f (s' + 1 - d) else 0) =
          f (s' + 1) + ∑ d ∈ Finset.range (w - 1), if d ≤ s' then f (s' - d) else 0 := by
        rw [show w = (w - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
        rw [Nat.add_comm]
        congr 1; apply Finset.sum_congr rfl; intro d _
        simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      have hR : (∑ d ∈ Finset.range w, if d ≤ s' then f (s' - d) else 0) =
          (∑ d ∈ Finset.range (w - 1), if d ≤ s' then f (s' - d) else 0) +
          (if w - 1 ≤ s' then f (s' - (w - 1)) else 0) := by
        rw [show w = (w - 1) + 1 by omega, Finset.sum_range_succ]; rfl
      rw [hL, hR]
      by_cases hle : w ≤ s' + 1
      · rw [if_pos hle, if_pos (by omega : w - 1 ≤ s'),
          show s' + 1 - w = s' - (w - 1) by omega]; omega
      · rw [if_neg hle, if_neg (by omega : ¬ w - 1 ≤ s')]; omega
    · have : w = 0 := by omega
      subst this; simp

private theorem dp0_win_sub_b (w b : Nat) (hb : b < w) (f : Nat → Nat) (s : Nat) :
    (∑ d ∈ Finset.range w, if d ≤ s then (if d = b then 0 else f (s - d)) else 0) +
      (if b ≤ s then f (s - b) else 0) =
    ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0 := by
  have h1 : ∀ d ∈ Finset.range w,
      (if d ≤ s then f (s - d) else 0) =
      (if d ≤ s then (if d = b then 0 else f (s - d)) else 0) +
      (if d = b then (if b ≤ s then f (s - b) else 0) else 0) := by
    intro d _; by_cases hdb : d = b <;> by_cases hds : d ≤ s <;> simp [hdb, hds]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_ite_eq' (Finset.range w) b, if_pos (Finset.mem_range.mpr hb)]

private theorem convBGo_spec (prev : List Nat) (f : Nat → Nat)
    (hprev : ∀ s ≤ 475, prev.getD s 0 = f s) :
    ∀ (n s win : Nat) (acc : List Nat),
      s + n = 476 →
      acc.length = s →
      win = (if s = 0 then 0 else ∑ d ∈ Finset.range 53, if d ≤ s - 1 then f (s - 1 - d) else 0) →
      (∀ i < s, acc.reverse.getD i 0 =
        ∑ d ∈ Finset.range 53, if d ≤ i then (if d = 51 then 0 else f (i - d)) else 0) →
      let res := convBGo n win (prev.drop s) ((List.replicate 53 0 ++ prev).drop s)
                   ((List.replicate 51 0 ++ prev).drop s) acc
      res.length = 476 ∧
      ∀ i ≤ 475, res.getD i 0 =
        ∑ d ∈ Finset.range 53, if d ≤ i then (if d = 51 then 0 else f (i - d)) else 0 := by
  intro n
  induction n with
  | zero =>
    intro s win acc hsn hlen _ hacc
    have hs476 : s = 476 := by omega
    subst hs476
    simp only [convBGo, List.length_reverse, hlen, true_and]
    intro i hi; exact hacc i (by omega)
  | succ n ih =>
    intro s win acc hsn hlen hwin hacc
    simp only [convBGo, headD_drop, tail_drop, getD_replicate_append]
    have hs475 : s ≤ 475 := by omega
    have hps : prev.getD s 0 = f s := hprev s hs475
    have hpsw : (if 53 ≤ s then prev.getD (s - 53) 0 else 0) = (if 53 ≤ s then f (s - 53) else 0) := by
      split_ifs with h; exact hprev _ (by omega); rfl
    have hpsb : (if 51 ≤ s then prev.getD (s - 51) 0 else 0) = (if 51 ≤ s then f (s - 51) else 0) := by
      split_ifs with h; exact hprev _ (by omega); rfl
    have hwin' : win + prev.getD s 0 - (if 53 ≤ s then prev.getD (s - 53) 0 else 0) =
        ∑ d ∈ Finset.range 53, if d ≤ s then f (s - d) else 0 := by
      have hws := dp0_win_sum 53 f s
      rw [hwin, hps, hpsw]; omega
    have hval' : (win + prev.getD s 0 - (if 53 ≤ s then prev.getD (s - 53) 0 else 0)) -
        (if 51 ≤ s then prev.getD (s - 51) 0 else 0) =
        ∑ d ∈ Finset.range 53, if d ≤ s then (if d = 51 then 0 else f (s - d)) else 0 := by
      have hsub := dp0_win_sub_b 53 51 (by decide) f s
      rw [hwin', hpsb]; omega
    apply ih (s + 1) _ _ (by omega) (by simp [hlen])
      (by simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hwin')
    intro i hi
    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases his : i < s
    · rw [if_pos (by rw [List.length_reverse, hlen]; exact his)]
      exact hacc i his
    · have hieq : i = s := by omega
      subst i
      rw [if_neg (by rw [List.length_reverse, hlen]; omega),
        show s - acc.reverse.length = 0 by rw [List.length_reverse, hlen]; omega]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      exact hval'

private theorem dp0RowB_spec : ∀ k, (dp0RowB k).length = 476 ∧ ∀ s ≤ 475, (dp0RowB k).getD s 0 = dpCnt 53 51 k 0 s := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [dp0RowB], fun s hs => ?_⟩
    cases s with
    | zero => simp [dp0RowB, dpCnt]
    | succ s' =>
      simp only [dp0RowB, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate,
        show s' < 475 by omega, ↓reduceIte, Option.getD_some, dpCnt, Nat.succ_ne_zero, and_false]
  | succ k ih =>
    unfold dp0RowB convBStep
    have h := convBGo_spec (dp0RowB k) (dpCnt 53 51 k 0) ih.2 476 0 0 [] rfl rfl rfl (fun _ hi => by omega)
    simp only [List.drop_zero] at h
    refine ⟨h.1, fun s hs => (h.2 s hs).trans ?_⟩
    rw [dpCnt]; apply Finset.sum_congr rfl; intro d _
    by_cases hds : d ≤ s <;> by_cases hdb : d = 51 <;> simp [hds, hdb]

private def sumBStep (fl0 fl1 fl2 fr0 fr1 fr2 : List Nat) : Nat :=
  let l0 := fl0.headD 0
  let l1 := 10 * fl1.headD 0
  let l2 := 45 * fl2.headD 0
  let r0 := fr0.headD 0
  let r1 := 11 * fr1.headD 0
  let r2 := 55 * fr2.headD 0
  l0 * (r0 + r1 + r2) + l1 * (r0 + r1) + l2 * r0

private def sumBGo : Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
    Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List Nat
  | 0, acc, fl0, fl1, fl2, fr0, fr1, fr2 => (acc, fl0, fl1, fl2, fr0, fr1, fr2)
  | n + 1, acc, fl0, fl1, fl2, fr0, fr1, fr2 =>
    sumBGo n (acc + sumBStep fl0 fl1 fl2 fr0 fr1 fr2)
      fl0.tail fl1.tail fl2.tail fr0.tail fr1.tail fr2.tail

private theorem sumBStep_eq (s0 : Nat) (hs0 : s0 ≤ 475) :
    let r8  := dp0RowB 8
    let r9  := dp0RowB 9
    let r10 := dp0RowB 10
    let r11 := dp0RowB 11
    sumBStep (r10.drop s0) ((List.replicate 51 0 ++ r9).drop s0) ((List.replicate 102 0 ++ r8).drop s0)
      (r11.reverse.drop s0) ((r10.reverse.drop 51).drop s0) ((r9.reverse.drop 102).drop s0) =
      mitmCnt 53 51 10 11 475 s0 := by
  dsimp only [sumBStep]
  rw [headD_drop, headD_drop, headD_drop, headD_drop, headD_drop, headD_drop]
  rw [getD_replicate_append, getD_replicate_append]
  rw [show (dp0RowB 11).reverse.getD s0 0 = ((dp0RowB 11).reverse.drop 0).getD s0 0 by simp]
  rw [getD_reverse_drop _ (dp0RowB_spec 11).1 0 s0 hs0,
      getD_reverse_drop _ (dp0RowB_spec 10).1 51 s0 hs0,
      getD_reverse_drop _ (dp0RowB_spec 9).1 102 s0 hs0]
  unfold mitmCnt mitmCnt0 mitmCnt1 mitmCnt2 dpAtMost
  have h10 := (dp0RowB_spec 10).2
  have h9  := (dp0RowB_spec 9).2
  have h8  := (dp0RowB_spec 8).2
  have h11 := (dp0RowB_spec 11).2
  have hl1 : dpCnt 53 51 10 1 s0 = if 51 ≤ s0 then 10 * dpCnt 53 51 9 0 (s0 - 51) else 0 := by
    rw [dpCnt_one_eq_mul_zero 53 51 (by decide) 10 s0 (by decide)]
  have hl2 : dpCnt 53 51 10 2 s0 = if 102 ≤ s0 then 45 * dpCnt 53 51 8 0 (s0 - 102) else 0 := by
    rw [dpCnt_two_eq_mul_zero 53 51 (by decide) 10 s0]
    simp only [show (2 : Nat) ≤ 10 by decide, true_and, show 10 * (10 - 1) / 2 = 45 from rfl,
      show 10 - 2 = 8 from rfl, show 2 * 51 = 102 from rfl]
  have hr1 : dpCnt 53 51 11 1 (475 - s0) = if 51 ≤ 475 - s0 then 11 * dpCnt 53 51 10 0 (475 - s0 - 51) else 0 := by
    rw [dpCnt_one_eq_mul_zero 53 51 (by decide) 11 (475 - s0) (by decide)]
  have hr2 : dpCnt 53 51 11 2 (475 - s0) = if 102 ≤ 475 - s0 then 55 * dpCnt 53 51 9 0 (475 - s0 - 102) else 0 := by
    rw [dpCnt_two_eq_mul_zero 53 51 (by decide) 11 (475 - s0)]
    simp only [show (2 : Nat) ≤ 11 by decide, true_and, show 11 * (11 - 1) / 2 = 55 from rfl,
      show 11 - 2 = 9 from rfl, show 2 * 51 = 102 from rfl]
  have g1 : 10 * (if 51 ≤ s0 then (dp0RowB 9).getD (s0 - 51) 0 else 0) = dpCnt 53 51 10 1 s0 := by
    rw [hl1]; split_ifs with h; rw [h9 _ (by omega)]; simp
  have g2 : 45 * (if 102 ≤ s0 then (dp0RowB 8).getD (s0 - 102) 0 else 0) = dpCnt 53 51 10 2 s0 := by
    rw [hl2]; split_ifs with h; rw [h8 _ (by omega)]; simp
  have g3 : 11 * (if 51 ≤ 475 - s0 then (dp0RowB 10).getD (475 - s0 - 51) 0 else 0) = dpCnt 53 51 11 1 (475 - s0) := by
    rw [hr1]; split_ifs with h; rw [h10 _ (by omega)]; simp
  have g4 : 55 * (if 102 ≤ 475 - s0 then (dp0RowB 9).getD (475 - s0 - 102) 0 else 0) = dpCnt 53 51 11 2 (475 - s0) := by
    rw [hr2]; split_ifs with h; rw [h9 _ (by omega)]; simp
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, Nat.one_ne_zero,
    Nat.zero_le, Nat.sub_zero, ↓reduceIte]
  rw [h10 s0 hs0, h11 (475 - s0) (by omega), g1, g2, g3, g4]

private theorem sumBGo_spec (n : Nat) :
    ∀ k, k + n ≤ 476 →
      let r8  := dp0RowB 8
      let r9  := dp0RowB 9
      let r10 := dp0RowB 10
      let r11 := dp0RowB 11
      let fl0 := r10
      let fl1 := List.replicate 51 0 ++ r9
      let fl2 := List.replicate 102 0 ++ r8
      let fr0 := r11.reverse
      let fr1 := r10.reverse.drop 51
      let fr2 := r9.reverse.drop 102
      sumBGo n (mitmPref 53 51 10 11 475 k)
        (fl0.drop k) (fl1.drop k) (fl2.drop k) (fr0.drop k) (fr1.drop k) (fr2.drop k) =
      (mitmPref 53 51 10 11 475 (k + n),
        fl0.drop (k + n), fl1.drop (k + n), fl2.drop (k + n),
        fr0.drop (k + n), fr1.drop (k + n), fr2.drop (k + n)) := by
  induction n with
  | zero =>
    intro k _; simp [sumBGo]
  | succ n ih =>
    intro k hk
    dsimp only [sumBGo]
    rw [sumBStep_eq k (by omega), ← mitmPref_succ,
      tail_drop, tail_drop, tail_drop, tail_drop, tail_drop, tail_drop]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1) (by omega)

private def sbPrefsFrom (r8 r9 r10 r11 : List Nat) : Nat × Nat × Nat :=
  let fl0 := r10
  let fl1 := List.replicate 51 0 ++ r9
  let fl2 := List.replicate 102 0 ++ r8
  let fr0 := r11.reverse
  let fr1 := r10.reverse.drop 51
  let fr2 := r9.reverse.drop 102
  let (p119, fl0, fl1, fl2, fr0, fr1, fr2) := sumBGo 119 0 fl0 fl1 fl2 fr0 fr1 fr2
  let (p238, fl0, fl1, fl2, fr0, fr1, fr2) := sumBGo 119 p119 fl0 fl1 fl2 fr0 fr1 fr2
  let (p357, _, _, _, _, _, _) := sumBGo 119 p238 fl0 fl1 fl2 fr0 fr1 fr2
  (p119, p238, p357)

private def sbPrefsFast : Nat × Nat × Nat :=
  let r8  := dp0RowB 8
  let r9  := convBStep r8
  let r10 := convBStep r9
  let r11 := convBStep r10
  sbPrefsFrom r8 r9 r10 r11

private theorem sbPrefsFast_eq_from :
    sbPrefsFast = sbPrefsFrom (dp0RowB 8) (dp0RowB 9) (dp0RowB 10) (dp0RowB 11) := by
  unfold sbPrefsFast
  have hr9 : convBStep (dp0RowB 8) = dp0RowB 9 := rfl
  have hr10 : convBStep (dp0RowB 9) = dp0RowB 10 := rfl
  have hr11 : convBStep (dp0RowB 10) = dp0RowB 11 := rfl
  dsimp only
  rw [hr9, hr10, hr11]

private theorem sbPrefsFast_eq :
    sbPrefsFast = (mitmPref 53 51 10 11 475 119, mitmPref 53 51 10 11 475 238, mitmPref 53 51 10 11 475 357) := by
  rw [sbPrefsFast_eq_from]
  unfold sbPrefsFrom
  have h1 := sumBGo_spec 119 0 (by decide)
  have h2 := sumBGo_spec 119 119 (by decide)
  have h3 := sumBGo_spec 119 238 (by decide)
  have h0 : mitmPref 53 51 10 11 475 0 = 0 := rfl
  simp only [List.drop_zero, h0, Nat.zero_add] at h1
  dsimp only at h1 h2 h3 ⊢
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [h3]

private abbrev SB_P119 : Nat := 4564925479172941354194707769015
private abbrev SB_P238 : Nat := 3471690304820462149848850418446533
private abbrev SB_P357 : Nat := 5544244748856777857067319039468626

private theorem sbPrefsFast_val : sbPrefsFast = (SB_P119, SB_P238, SB_P357) := by
  decide +kernel

private theorem sb_prefs_eq :
    (mitmPref 53 51 10 11 475 119, mitmPref 53 51 10 11 475 238, mitmPref 53 51 10 11 475 357) =
      (SB_P119, SB_P238, SB_P357) :=
  sbPrefsFast_eq.symm.trans sbPrefsFast_val

private theorem sb_pref_119 : mitmPref 53 51 10 11 475 119 = SB_P119 :=
  (Prod.mk.inj sb_prefs_eq).1

private theorem sb_pref_238 : mitmPref 53 51 10 11 475 238 = SB_P238 :=
  (Prod.mk.inj (Prod.mk.inj sb_prefs_eq).2).1

private theorem sb_pref_357 : mitmPref 53 51 10 11 475 357 = SB_P357 :=
  (Prod.mk.inj (Prod.mk.inj sb_prefs_eq).2).2

/-! ### Code Slices and Symbolic Blocks -/

private def uwmSbJ238a  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 84  11
private def uwmSbJ238b  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 95  10
private def uwmSbJ238c1 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 105 1
private def uwmSbJ238c2 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 106 1
private def uwmSbJ357a  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 107 11
private def uwmSbJ357b  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 118 10
private def uwmSbJ357c1 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 128 1
private def uwmSbJ357c2 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 129 1
private def uwmSbJSet357: List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 130 4
private def uwmSbJSet238: List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 134 2
private def uwmSbJ119a  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 136 11
private def uwmSbJ119b  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 147 8
private def uwmSbJ119c1 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 155 1
private def uwmSbJ119c2 : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 156 1
private def uwmSbJSet119: List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 157 1
private def uwmSbJSub   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 158 5
private def uwmSbJSet0  : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 163 1
private def uwmSbPtrA   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 164 10
private def uwmSbPtrB   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 174 10

private def uwmSbA0     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 184 8
private def uwmSbAr2    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 192 2
private def uwmSbA1     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 194 5
private def uwmSbAc1    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 199 1
private def uwmSbAc2    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 200 1
private def uwmSbB0     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 201 10
private def uwmSbBc1    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 211 1
private def uwmSbBc2    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 212 1
private def uwmSbCPre   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 213 6
private def uwmSbC0     : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 219 6
private def uwmSbCc1    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 225 1
private def uwmSbCc2    : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 226 1
private def uwmSbCSub   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 227 4
private def uwmSbNext   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 231 8
private def uwmSbHit0   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 239 5
private def uwmSbHit1   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 244 5
private def uwmSbHit2   : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 249 4

shrincs_block uwmSymSbJ238a   := symRun {} uwmSbJ238a   0x1000#64 14
shrincs_block uwmSymSbJ238b   := symRun {} uwmSbJ238b   0x1000#64 14
shrincs_block uwmSymSbJ238c1  := symRun {} uwmSbJ238c1  0x1000#64 4
shrincs_block uwmSymSbJ238c2  := symRun {} uwmSbJ238c2  0x1000#64 4
shrincs_block uwmSymSbJ357a   := symRun {} uwmSbJ357a   0x1000#64 14
shrincs_block uwmSymSbJ357b   := symRun {} uwmSbJ357b   0x1000#64 14
shrincs_block uwmSymSbJ357c1  := symRun {} uwmSbJ357c1  0x1000#64 4
shrincs_block uwmSymSbJ357c2  := symRun {} uwmSbJ357c2  0x1000#64 4
shrincs_block uwmSymSbJSet357 := symRun {} uwmSbJSet357 0x1000#64 8
shrincs_block uwmSymSbJSet238 := symRun {} uwmSbJSet238 0x1000#64 4
shrincs_block uwmSymSbJ119a   := symRun {} uwmSbJ119a   0x1000#64 14
shrincs_block uwmSymSbJ119b   := symRun {} uwmSbJ119b   0x1000#64 12
shrincs_block uwmSymSbJ119c1  := symRun {} uwmSbJ119c1  0x1000#64 4
shrincs_block uwmSymSbJ119c2  := symRun {} uwmSbJ119c2  0x1000#64 4
shrincs_block uwmSymSbJSet119 := symRun {} uwmSbJSet119 0x1000#64 4
shrincs_block uwmSymSbJSub    := symRun {} uwmSbJSub    0x1000#64 8
shrincs_block uwmSymSbJSet0   := symRun {} uwmSbJSet0   0x1000#64 4
shrincs_block uwmSymSbPtrA    := symRun {} uwmSbPtrA    0x1000#64 14
shrincs_block uwmSymSbPtrB    := symRun {} uwmSbPtrB    0x1000#64 14

shrincs_block uwmSymSbA0      := symRun {} uwmSbA0      0x1000#64 12
shrincs_block uwmSymSbAr2     := symRun {} uwmSbAr2     0x1000#64 6
shrincs_block uwmSymSbA1      := symRun {} uwmSbA1      0x1000#64 8
shrincs_block uwmSymSbAc1     := symRun {} uwmSbAc1     0x1000#64 4
shrincs_block uwmSymSbAc2     := symRun {} uwmSbAc2     0x1000#64 4
shrincs_block uwmSymSbB0      := symRun {} uwmSbB0      0x1000#64 14
shrincs_block uwmSymSbBc1     := symRun {} uwmSbBc1     0x1000#64 4
shrincs_block uwmSymSbBc2     := symRun {} uwmSbBc2     0x1000#64 4
shrincs_block uwmSymSbCPre    := symRun {} uwmSbCPre    0x1000#64 10
shrincs_block uwmSymSbC0      := symRun {} uwmSbC0      0x1000#64 10
shrincs_block uwmSymSbCc1     := symRun {} uwmSbCc1     0x1000#64 4
shrincs_block uwmSymSbCc2     := symRun {} uwmSbCc2     0x1000#64 4
shrincs_block uwmSymSbCSub    := symRun {} uwmSbCSub    0x1000#64 8
shrincs_block uwmSymSbNext    := symRun {} uwmSbNext    0x1000#64 12
shrincs_block uwmSymSbHit0    := symRun {} uwmSbHit0    0x1000#64 8
shrincs_block uwmSymSbHit1    := symRun {} uwmSbHit1    0x1000#64 8
shrincs_block uwmSymSbHit2    := symRun {} uwmSbHit2    0x1000#64 8

private theorem uwmIndepSbJ238a   : allPcIndep uwmSbJ238a   = true := rfl
private theorem uwmIndepSbJ238b   : allPcIndep uwmSbJ238b   = true := rfl
private theorem uwmIndepSbJ238c1  : allPcIndep uwmSbJ238c1  = true := rfl
private theorem uwmIndepSbJ238c2  : allPcIndep uwmSbJ238c2  = true := rfl
private theorem uwmIndepSbJ357a   : allPcIndep uwmSbJ357a   = true := rfl
private theorem uwmIndepSbJ357b   : allPcIndep uwmSbJ357b   = true := rfl
private theorem uwmIndepSbJ357c1  : allPcIndep uwmSbJ357c1  = true := rfl
private theorem uwmIndepSbJ357c2  : allPcIndep uwmSbJ357c2  = true := rfl
private theorem uwmIndepSbJSet357 : allPcIndep uwmSbJSet357 = true := rfl
private theorem uwmIndepSbJSet238 : allPcIndep uwmSbJSet238 = true := rfl
private theorem uwmIndepSbJ119a   : allPcIndep uwmSbJ119a   = true := rfl
private theorem uwmIndepSbJ119b   : allPcIndep uwmSbJ119b   = true := rfl
private theorem uwmIndepSbJ119c1  : allPcIndep uwmSbJ119c1  = true := rfl
private theorem uwmIndepSbJ119c2  : allPcIndep uwmSbJ119c2  = true := rfl
private theorem uwmIndepSbJSet119 : allPcIndep uwmSbJSet119 = true := rfl
private theorem uwmIndepSbJSub    : allPcIndep uwmSbJSub    = true := rfl
private theorem uwmIndepSbJSet0   : allPcIndep uwmSbJSet0   = true := rfl
private theorem uwmIndepSbPtrA    : allPcIndep uwmSbPtrA    = true := rfl
private theorem uwmIndepSbPtrB    : allPcIndep uwmSbPtrB    = true := rfl

private theorem uwmIndepSbA0      : allPcIndep uwmSbA0      = true := rfl
private theorem uwmIndepSbAr2     : allPcIndep uwmSbAr2     = true := rfl
private theorem uwmIndepSbA1      : allPcIndep uwmSbA1      = true := rfl
private theorem uwmIndepSbAc1     : allPcIndep uwmSbAc1     = true := rfl
private theorem uwmIndepSbAc2     : allPcIndep uwmSbAc2     = true := rfl
private theorem uwmIndepSbB0      : allPcIndep uwmSbB0      = true := rfl
private theorem uwmIndepSbBc1     : allPcIndep uwmSbBc1     = true := rfl
private theorem uwmIndepSbBc2     : allPcIndep uwmSbBc2     = true := rfl
private theorem uwmIndepSbCPre    : allPcIndep uwmSbCPre    = true := rfl
private theorem uwmIndepSbC0      : allPcIndep uwmSbC0      = true := rfl
private theorem uwmIndepSbCc1     : allPcIndep uwmSbCc1     = true := rfl
private theorem uwmIndepSbCc2     : allPcIndep uwmSbCc2     = true := rfl
private theorem uwmIndepSbCSub    : allPcIndep uwmSbCSub    = true := rfl
private theorem uwmIndepSbNext    : allPcIndep uwmSbNext    = true := rfl
private theorem uwmIndepSbHit0    : allPcIndep uwmSbHit0    = true := rfl
private theorem uwmIndepSbHit1    : allPcIndep uwmSbHit1    = true := rfl
private theorem uwmIndepSbHit2    : allPcIndep uwmSbHit2    = true := rfl

private theorem uwmMemSbJ238a   : uwmSymSbJ238a.res.st.mem   = [] := rfl
private theorem uwmMemSbJ238b   : uwmSymSbJ238b.res.st.mem   = [] := rfl
private theorem uwmMemSbJ238c1  : uwmSymSbJ238c1.res.st.mem  = [] := rfl
private theorem uwmMemSbJ238c2  : uwmSymSbJ238c2.res.st.mem  = [] := rfl
private theorem uwmMemSbJ357a   : uwmSymSbJ357a.res.st.mem   = [] := rfl
private theorem uwmMemSbJ357b   : uwmSymSbJ357b.res.st.mem   = [] := rfl
private theorem uwmMemSbJ357c1  : uwmSymSbJ357c1.res.st.mem  = [] := rfl
private theorem uwmMemSbJ357c2  : uwmSymSbJ357c2.res.st.mem  = [] := rfl
private theorem uwmMemSbJSet357 : uwmSymSbJSet357.res.st.mem = [] := rfl
private theorem uwmMemSbJSet238 : uwmSymSbJSet238.res.st.mem = [] := rfl
private theorem uwmMemSbJ119a   : uwmSymSbJ119a.res.st.mem   = [] := rfl
private theorem uwmMemSbJ119b   : uwmSymSbJ119b.res.st.mem   = [] := rfl
private theorem uwmMemSbJ119c1  : uwmSymSbJ119c1.res.st.mem  = [] := rfl
private theorem uwmMemSbJ119c2  : uwmSymSbJ119c2.res.st.mem  = [] := rfl
private theorem uwmMemSbJSet119 : uwmSymSbJSet119.res.st.mem = [] := rfl
private theorem uwmMemSbJSub    : uwmSymSbJSub.res.st.mem    = [] := rfl
private theorem uwmMemSbJSet0   : uwmSymSbJSet0.res.st.mem   = [] := rfl
private theorem uwmMemSbPtrA    : uwmSymSbPtrA.res.st.mem    = [] := rfl
private theorem uwmMemSbPtrB    : uwmSymSbPtrB.res.st.mem    = [] := rfl

private theorem uwmMemSbA0      : uwmSymSbA0.res.st.mem      = [] := rfl
private theorem uwmMemSbAr2     : uwmSymSbAr2.res.st.mem     = [] := rfl
private theorem uwmMemSbA1      : uwmSymSbA1.res.st.mem      = [] := rfl
private theorem uwmMemSbAc1     : uwmSymSbAc1.res.st.mem     = [] := rfl
private theorem uwmMemSbAc2     : uwmSymSbAc2.res.st.mem     = [] := rfl
private theorem uwmMemSbB0      : uwmSymSbB0.res.st.mem      = [] := rfl
private theorem uwmMemSbBc1     : uwmSymSbBc1.res.st.mem     = [] := rfl
private theorem uwmMemSbBc2     : uwmSymSbBc2.res.st.mem     = [] := rfl
private theorem uwmMemSbCPre    : uwmSymSbCPre.res.st.mem    = [] := rfl
private theorem uwmMemSbC0      : uwmSymSbC0.res.st.mem      = [] := rfl
private theorem uwmMemSbCc1     : uwmSymSbCc1.res.st.mem     = [] := rfl
private theorem uwmMemSbCc2     : uwmSymSbCc2.res.st.mem     = [] := rfl
private theorem uwmMemSbCSub    : uwmSymSbCSub.res.st.mem    = [] := rfl
private theorem uwmMemSbNext    : uwmSymSbNext.res.st.mem    = [] := rfl
private theorem uwmMemSbHit0    : uwmSymSbHit0.res.st.mem    = [] := rfl
private theorem uwmMemSbHit1    : uwmSymSbHit1.res.st.mem    = [] := rfl
private theorem uwmMemSbHit2    : uwmSymSbHit2.res.st.mem    = [] := rfl

private theorem u128_mul_parts {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 ((x * y) % 2 ^ 64) ∧
    rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 ((x * y) / 2 ^ 64) ∧
    x * y < 2 ^ 128 := by
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hxy : x * y < 2 ^ 128 := by rw [h128]; exact Nat.mul_lt_mul'' hx hy
  refine ⟨?_, ?_, hxy⟩
  · rw [bv_ofNat_mul]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  · apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy,
      bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by omega))]

/-- Generalized 3-instruction 128-bit unsigned `<` branch (`bltu a2, rHi; bne a2, rHi; bltu a1, rLo`). -/
private theorem u128_branch3_spec {image : Image} {base : Word}
    {rLo rHi : Reg} {idxB0 idxHit idxFall : Nat} {blk1 blk2 : List (BitVec 32)}
    {res1 res2 : Result}
    (hsym1 : symRun {} blk1 0x1000#64 4 = some res1) (indep1 : allPcIndep blk1 = true) (hmem1 : res1.st.mem = [])
    (hsym2 : symRun {} blk2 0x1000#64 4 = some res2) (indep2 : allPcIndep blk2 = true) (hmem2 : res2.st.mem = [])
    (hcode1 : CodeAt image (base + BitVec.ofNat 64 (4 * (idxB0 + 1))) blk1)
    (hcode2 : CodeAt image (base + BitVec.ofNat 64 (4 * (idxB0 + 2))) blk2)
    (h1pc : ∀ u : MachineState, res1.obligs u ∧
      (res1.st.toState u (E.eval u res1.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 1)) - 4096#64))).pc =
        base + BitVec.ofNat 64 (4 * (if u.getReg .x12 != u.getReg rHi then idxFall else idxB0 + 2)) ∧
      (∀ r, (res1.st.toState u (E.eval u res1.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 1)) - 4096#64))).getReg r = u.getReg r) ∧
      res1.steps = 1 ∧ res1.cycles = 1)
    (h2pc : ∀ u : MachineState, res2.obligs u ∧
      (res2.st.toState u (E.eval u res2.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 2)) - 4096#64))).pc =
        base + BitVec.ofNat 64 (4 * (if (u.getReg .x11).ult (u.getReg rLo) then idxHit else idxFall)) ∧
      (∀ r, (res2.st.toState u (E.eval u res2.pc + (base + BitVec.ofNat 64 (4 * (idxB0 + 2)) - 4096#64))).getReg r = u.getReg r) ∧
      res2.steps = 1 ∧ res2.cycles = 1)
    {A B : Nat} (hA : A < 2 ^ 128) (hB : B < 2 ^ 128) (u : MachineState)
    (hupc : u.pc = base + BitVec.ofNat 64 (4 * (if (BitVec.ofNat 64 (A / 2 ^ 64)).ult (BitVec.ofNat 64 (B / 2 ^ 64))
      then idxHit else idxB0 + 1)))
    (hx11 : u.getReg .x11 = BitVec.ofNat 64 (A % 2 ^ 64))
    (hx12 : u.getReg .x12 = BitVec.ofNat 64 (A / 2 ^ 64))
    (hrLo : u.getReg rLo = BitVec.ofNat 64 (B % 2 ^ 64))
    (hrHi : u.getReg rHi = BitVec.ofNat 64 (B / 2 ^ 64)) :
    ∃ v : MachineState, ∃ sc : Nat, sc ≤ 2 ∧ Steps image u sc sc v ∧
      v.pc = base + BitVec.ofNat 64 (4 * (if A < B then idxHit else idxFall)) ∧
      (∀ r, v.getReg r = u.getReg r) ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hlt := u128_lt_iff hA hB
  by_cases hhiLt : (BitVec.ofNat 64 (A / 2 ^ 64)).ult (BitVec.ofNat 64 (B / 2 ^ 64)) = true
  · have hAB : A < B := hlt.mp (Or.inl hhiLt)
    rw [if_pos hhiLt] at hupc
    exact ⟨u, 0, by omega, Steps.refl u, by rw [if_pos hAB]; exact hupc, fun _ => rfl, fun _ => rfl⟩
  · rw [if_neg hhiLt] at hupc
    obtain ⟨hobl1, hpc1, hreg1, hst1Eq, hcyc1Eq⟩ := h1pc u
    have hst1 := symRun_reloc hsym1 indep1 hcode1 u hupc hobl1
    set v1 := res1.st.toState u _ with hv1
    have hv1_mem : ∀ a, v1.getMem a = u.getMem a := SymState.memEq_of_nil hmem1 u _
    by_cases hhiEq : BitVec.ofNat 64 (A / 2 ^ 64) = BitVec.ofNat 64 (B / 2 ^ 64)
    · have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * (idxB0 + 2)) := by
        simpa only [hx12, hrHi, hhiEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using hpc1
      obtain ⟨hobl2, hpc2, hreg2, hst2Eq, hcyc2Eq⟩ := h2pc v1
      have hst2 := symRun_reloc hsym2 indep2 hcode2 v1 hv1pc hobl2
      set v2 := res2.st.toState v1 _ with hv2
      have hv2_regs : ∀ r, v2.getReg r = u.getReg r := fun r => (hreg2 r).trans (hreg1 r)
      have hv2_mem : ∀ a, v2.getMem a = u.getMem a := fun a => by rw [SymState.memEq_of_nil hmem2, hv1_mem]
      refine ⟨v2, 2, le_rfl, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), ?_, hv2_regs, hv2_mem⟩
      by_cases hloLt : (BitVec.ofNat 64 (A % 2 ^ 64)).ult (BitVec.ofNat 64 (B % 2 ^ 64)) = true
      · have hAB : A < B := hlt.mp (Or.inr ⟨hhiEq, hloLt⟩)
        simpa only [hreg1, hx11, hrLo, hloLt, hAB, ↓reduceIte] using hpc2
      · have hloF : (BitVec.ofNat 64 (A % 2 ^ 64)).ult (BitVec.ofNat 64 (B % 2 ^ 64)) = false :=
          Bool.eq_false_iff.mpr hloLt
        have hnotAB : ¬ A < B := fun h => by
          rcases hlt.mpr h with h' | ⟨_, h'⟩
          · exact hhiLt h'
          · exact hloLt h'
        simpa only [hreg1, hx11, hrLo, hloF, hnotAB, Bool.false_eq_true, ↓reduceIte] using hpc2
    · have hnotAB : ¬ A < B := fun h => by
        rcases hlt.mpr h with h' | ⟨h', _⟩
        · exact hhiLt h'
        · exact hhiEq h'
      refine ⟨v1, 1, by omega, Steps.of_eq hst1 (by omega) (by omega), ?_, hreg1, hv1_mem⟩
      simpa only [hx12, hrHi, bne_iff_ne, if_pos hhiEq, hnotAB, ↓reduceIte] using hpc1

/-! ### Part 1: Shape-B 4-Way Jump + Pointer Init (`[84..183]`) -/

private theorem uwm_sb_jump_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    {rk : Nat} (hrk : rk < N_HTX 2)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 84))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let s0Init := if rk < SB_P238 then (if rk < SB_P119 then 0 else 119) else (if rk < SB_P357 then 238 else 357)
    let rInit  := rk - mitmPref 53 51 10 11 475 s0Init
    ∃ t : MachineState, ∃ st : Nat,
      st ≤ 75 ∧ Steps image s st st t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 184) ∧
      mitmPref 53 51 10 11 475 s0Init ≤ rk ∧
      rk < mitmPref 53 51 10 11 475 (s0Init + 119) ∧
      s0Init + 118 ≤ 475 ∧
      t.getReg .x23 = BitVec.ofNat 64 s0Init ∧
      t.getReg .x11 = BitVec.ofNat 64 (rInit % 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (rInit / 2 ^ 64) ∧
      t.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0Init) ∧
      t.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0Init) - BitVec.ofNat 64 (8 * 51) ∧
      t.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0Init)) ∧
      t.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0Init)) - BitVec.ofNat 64 (8 * 51) ∧
      t.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - s0Init)) - BitVec.ofNat 64 (8 * 102) ∧
      t.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * s0Init) - BitVec.ofNat 64 (8 * 102) ∧
      t.getReg .x27 = 55#64 ∧
      RegsPreserved uwmSbClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro s0Init rInit
  have hN2_128 : N_HTX 2 < 2 ^ 128 := by decide
  have hrk128 : rk < 2 ^ 128 := lt_trans hrk hN2_128
  have htot2 : mitmPref 53 51 10 11 475 476 = N_HTX 2 := mitmPref_total 2
  -- Helper for pointer init `[164..183]` from any state `u` at `[164]`
  have doPtrs : ∀ (u : MachineState) (stPre : Nat),
      stPre ≤ 55 → Steps image s stPre stPre u →
      u.pc = base + BitVec.ofNat 64 (4 * 164) →
      u.getReg .x23 = BitVec.ofNat 64 s0Init →
      u.getReg .x11 = BitVec.ofNat 64 (rInit % 2 ^ 64) →
      u.getReg .x12 = BitVec.ofNat 64 (rInit / 2 ^ 64) →
      RegsPreserved uwmSbClob s u →
      (∀ a, u.getMem a = s.getMem a) →
      mitmPref 53 51 10 11 475 s0Init ≤ rk →
      rk < mitmPref 53 51 10 11 475 (s0Init + 119) →
      s0Init + 118 ≤ 475 →
      ∃ t : MachineState, ∃ st : Nat,
        st ≤ 75 ∧ Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 184) ∧
        mitmPref 53 51 10 11 475 s0Init ≤ rk ∧
        rk < mitmPref 53 51 10 11 475 (s0Init + 119) ∧
        s0Init + 118 ≤ 475 ∧
        t.getReg .x23 = BitVec.ofNat 64 s0Init ∧
        t.getReg .x11 = BitVec.ofNat 64 (rInit % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 (rInit / 2 ^ 64) ∧
        t.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0Init) ∧
        t.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0Init) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0Init)) ∧
        t.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0Init)) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - s0Init)) - BitVec.ofNat 64 (8 * 102) ∧
        t.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * s0Init) - BitVec.ofNat 64 (8 * 102) ∧
        t.getReg .x27 = 55#64 ∧
        RegsPreserved uwmSbClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u stPre hstP hstepsP hupc hu23 hu11 hu12 hregU hmemU hlo hhi hle
    have hsubPA : CodeAt image (base + BitVec.ofNat 64 (4 * 164)) uwmSbPtrA := by
      simpa [uwmSbPtrA] using CodeAt.sub hcode 164 10 (by decide)
    have hstPA := symRun_reloc uwmSymSbPtrA uwmIndepSbPtrA hsubPA u hupc
      (by simp [Result.obligs, uwmSymSbPtrA.res, Oblig.all])
    set v1 := uwmSymSbPtrA.res.st.toState u _ with hv1
    have hregPA : RegsPreserved [.x5, .x6, .x7, .x31] u v1 := SymState.regsPreserved (by decide) u _
    have hmemPA : ∀ a, v1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbPtrA, hmemU]
    have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 174) := by
      simp only [hv1, SymState.toState_pc, uwmSymSbPtrA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs0_sh3 : BitVec.ofNat 64 s0Init <<< 3 = BitVec.ofNat 64 (8 * s0Init) := by
      rw [bv_shl_ofNat_eq s0Init 3 (by decide) (by omega), show s0Init * 2 ^ 3 = 8 * s0Init by omega]
    have hv1_31 : v1.getReg .x31 = BitVec.ofNat 64 (8 * s0Init) := by
      simp only [hv1, SymState.toState_getReg, uwmSymSbPtrA.res, RegFile.get, E.eval, BinOp.eval,
        hu23, show (3#64 : Word).toNat % 64 = 3 from rfl, hs0_sh3]
    have hsubPB : CodeAt image (base + BitVec.ofNat 64 (4 * 174)) uwmSbPtrB := by
      simpa [uwmSbPtrB] using CodeAt.sub hcode 174 10 (by decide)
    have hstPB := symRun_reloc uwmSymSbPtrB uwmIndepSbPtrB hsubPB v1 hv1pc
      (by simp [Result.obligs, uwmSymSbPtrB.res, Oblig.all])
    set t := uwmSymSbPtrB.res.st.toState v1 _ with ht
    have hregPB : RegsPreserved [.x25, .x26, .x27, .x28] v1 t := SymState.regsPreserved (by decide) v1 _
    have hmemPB : ∀ a, t.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbPtrB, hmemPA]
    have hadd_p : ∀ (c : Word) (baseOff : Nat), c = ADDR_DP0_B + BitVec.ofNat 64 baseOff →
        BitVec.ofNat 64 (8 * s0Init) + c = ADDR_DP0_B + BitVec.ofNat 64 (baseOff + 8 * s0Init) := fun c b hc => by
      rw [BitVec.add_comm, hc, BitVec.add_assoc, bv_ofNat_add]
    have hadd_ps : ∀ (c : Word) (baseOff subOff : Nat), c = ADDR_DP0_B + BitVec.ofNat 64 baseOff - BitVec.ofNat 64 subOff →
        BitVec.ofNat 64 (8 * s0Init) + c = ADDR_DP0_B + BitVec.ofNat 64 (baseOff + 8 * s0Init) - BitVec.ofNat 64 subOff := fun c b d hc => by
      rw [BitVec.add_comm, hc, BitVec.sub_add_comm, BitVec.add_assoc, bv_ofNat_add]
    have hsub_p : ∀ (c : Word) (baseOff : Nat), 8 * s0Init ≤ baseOff → baseOff < 2 ^ 64 →
        c = ADDR_DP0_B + BitVec.ofNat 64 baseOff →
        c - BitVec.ofNat 64 (8 * s0Init) = ADDR_DP0_B + BitVec.ofNat 64 (baseOff - 8 * s0Init) := fun c b h1 h2 hc => by
      rw [hc, add_sub_assoc, bv_ofNat_sub h1 h2]
    have hsub_ps : ∀ (c : Word) (baseOff subOff : Nat), 8 * s0Init ≤ baseOff → baseOff < 2 ^ 64 →
        c = ADDR_DP0_B + BitVec.ofNat 64 baseOff - BitVec.ofNat 64 subOff →
        c - BitVec.ofNat 64 (8 * s0Init) = ADDR_DP0_B + BitVec.ofNat 64 (baseOff - 8 * s0Init) - BitVec.ofNat 64 subOff := fun c b d h1 h2 hc => by
      rw [hc, BitVec.sub_sub, BitVec.add_comm (BitVec.ofNat 64 d), ← BitVec.sub_sub, add_sub_assoc, bv_ofNat_sub h1 h2]
    refine ⟨t, stPre + 20, by omega,
      Steps.of_eq (hstepsP.trans (hstPA.trans hstPB))
        (by rw [show uwmSymSbPtrA.res.steps = 10 from rfl, show uwmSymSbPtrB.res.steps = 10 from rfl])
        (by rw [show uwmSymSbPtrA.res.cycles = 10 from rfl, show uwmSymSbPtrB.res.cycles = 10 from rfl]),
      by simp only [ht, SymState.toState_pc, uwmSymSbPtrB.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      hlo, hhi, hle,
      by rw [hregPB .x23 (by decide), hregPA .x23 (by decide), hu23],
      by rw [hregPB .x11 (by decide), hregPA .x11 (by decide), hu11],
      by rw [hregPB .x12 (by decide), hregPA .x12 (by decide), hu12],
      by rw [hregPB .x5 (by decide)]
         simp only [hv1, SymState.toState_getReg, uwmSymSbPtrA.res, RegFile.get, E.eval, BinOp.eval,
           hu23, show (3#64 : Word).toNat % 64 = 3 from rfl, hs0_sh3]
         rw [hadd_p _ (8192 * 10 + 512) (by decide)],
      by rw [hregPB .x6 (by decide)]
         simp only [hv1, SymState.toState_getReg, uwmSymSbPtrA.res, RegFile.get, E.eval, BinOp.eval,
           hu23, show (3#64 : Word).toNat % 64 = 3 from rfl, hs0_sh3]
         rw [hadd_ps _ (8192 * 9 + 512) (8 * 51) (by decide)],
      by rw [hregPB .x7 (by decide)]
         simp only [hv1, SymState.toState_getReg, uwmSymSbPtrA.res, RegFile.get, E.eval, BinOp.eval,
           hu23, show (3#64 : Word).toNat % 64 = 3 from rfl, hs0_sh3]
         rw [hsub_p _ (8192 * 11 + 512 + 8 * 475) (by omega) (by decide) (by decide),
           show 8192 * 11 + 512 + 8 * 475 - 8 * s0Init = 8192 * 11 + 512 + 8 * (475 - s0Init) by omega],
      by simp only [ht, SymState.toState_getReg, uwmSymSbPtrB.res, RegFile.get, E.eval, BinOp.eval, hv1_31]
         rw [hsub_ps _ (8192 * 10 + 512 + 8 * 475) (8 * 51) (by omega) (by decide) (by decide),
           show 8192 * 10 + 512 + 8 * 475 - 8 * s0Init = 8192 * 10 + 512 + 8 * (475 - s0Init) by omega],
      by simp only [ht, SymState.toState_getReg, uwmSymSbPtrB.res, RegFile.get, E.eval, BinOp.eval, hv1_31]
         rw [hsub_ps _ (8192 * 9 + 512 + 8 * 475) (8 * 102) (by omega) (by decide) (by decide),
           show 8192 * 9 + 512 + 8 * 475 - 8 * s0Init = 8192 * 9 + 512 + 8 * (475 - s0Init) by omega],
      by simp only [ht, SymState.toState_getReg, uwmSymSbPtrB.res, RegFile.get, E.eval, BinOp.eval, hv1_31]
         rw [hadd_ps _ (8192 * 8 + 512) (8 * 102) (by decide)],
      by simp only [ht, SymState.toState_getReg, uwmSymSbPtrB.res, RegFile.get, E.eval],
      hregU.trans ((hregPA.mono (by decide)).trans (hregPB.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun _ h => h) (fun _ h => h),
      hmemPB⟩
  -- Helper for subtract `(a1, a2) -= (t4, t5)` at `[158..162]` → `[164]`
  have doSub : ∀ (u : MachineState) (stPre : Nat) (P : Nat),
      stPre ≤ 50 → Steps image s stPre stPre u →
      u.pc = base + BitVec.ofNat 64 (4 * 158) →
      P = mitmPref 53 51 10 11 475 s0Init →
      P ≤ rk →
      rk < mitmPref 53 51 10 11 475 (s0Init + 119) →
      s0Init + 118 ≤ 475 →
      u.getReg .x23 = BitVec.ofNat 64 s0Init →
      u.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) →
      u.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) →
      u.getReg .x29 = BitVec.ofNat 64 (P % 2 ^ 64) →
      u.getReg .x30 = BitVec.ofNat 64 (P / 2 ^ 64) →
      RegsPreserved uwmSbClob s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, ∃ st ≤ 75,
        Steps image s st st t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 184) ∧
        mitmPref 53 51 10 11 475 s0Init ≤ rk ∧
        rk < mitmPref 53 51 10 11 475 (s0Init + 119) ∧
        s0Init + 118 ≤ 475 ∧
        t.getReg .x23 = BitVec.ofNat 64 s0Init ∧
        t.getReg .x11 = BitVec.ofNat 64 (rInit % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 (rInit / 2 ^ 64) ∧
        t.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0Init) ∧
        t.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0Init) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0Init)) ∧
        t.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0Init)) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - s0Init)) - BitVec.ofNat 64 (8 * 102) ∧
        t.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * s0Init) - BitVec.ofNat 64 (8 * 102) ∧
        t.getReg .x27 = 55#64 ∧
        RegsPreserved uwmSbClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u stPre P hstP hstepsP hupc hPeq hPle hhi hle hu23 hu11 hu12 hu29 hu30 hregU hmemU
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 158)) uwmSbJSub := by
      simpa [uwmSbJSub] using CodeAt.sub hcode 158 5 (by decide)
    have hstS := symRun_reloc uwmSymSbJSub uwmIndepSbJSub hsubS u hupc
      (by simp [Result.obligs, uwmSymSbJSub.res, Oblig.all])
    set v := uwmSymSbJSub.res.st.toState u _ with hv
    have hregS : RegsPreserved [.x11, .x12, .x31] u v := SymState.regsPreserved (by decide) u _
    have hsubEq := u128_sub_eq (A := rk) (B := P) hPle hrk128
    have hrEq : rk - P = rInit := by rw [hPeq]
    rw [hrEq] at hsubEq
    exact doPtrs v (stPre + 5) (by omega)
      (Steps.of_eq (hstepsP.trans hstS) (by rw [show uwmSymSbJSub.res.steps = 5 from rfl])
        (by rw [show uwmSymSbJSub.res.cycles = 5 from rfl]))
      (by simp only [hv, SymState.toState_pc, uwmSymSbJSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by rw [hregS .x23 (by decide), hu23])
      (by simp only [hv, SymState.toState_getReg, uwmSymSbJSub.res, RegFile.get, E.eval, BinOp.eval, hu11, hu29]; exact hsubEq.1)
      (by simp only [hv, SymState.toState_getReg, uwmSymSbJSub.res, RegFile.get, E.eval, BinOp.eval, hu11, hu12, hu29, hu30]; exact hsubEq.2)
      (hregU.trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun a => by rw [SymState.memEq_of_nil uwmMemSbJSub, hmemU])
      (by rw [← hPeq]; exact hPle) hhi hle
  -- Step 1: Load `P238` and compare `rk < P238` (`[84..106]`)
  have hst238a := symRun_reloc uwmSymSbJ238a uwmIndepSbJ238a (by simpa [uwmSbJ238a] using CodeAt.sub hcode 84 11 (by decide)) s hpc
    (by simp [Result.obligs, uwmSymSbJ238a.res, Oblig.all])
  set u1 := uwmSymSbJ238a.res.st.toState s _ with hu1
  have hreg1 : RegsPreserved [.x29] s u1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemSbJ238a s _
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (SB_P238 % 2 ^ 64) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbJ238a.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hst238b := symRun_reloc uwmSymSbJ238b uwmIndepSbJ238b (by simpa [uwmSbJ238b] using CodeAt.sub hcode 95 10 (by decide)) u1
    (by simp only [hu1, SymState.toState_pc, uwmSymSbJ238a.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
    (by simp [Result.obligs, uwmSymSbJ238b.res, Oblig.all])
  set u2 := uwmSymSbJ238b.res.st.toState u1 _ with hu2
  have hreg2 : RegsPreserved [.x30] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbJ238b, hmem1]
  have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (SB_P238 / 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, uwmSymSbJ238b.res, RegFile.get, E.eval, BinOp.eval]; decide
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 *
      (if (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (SB_P238 / 2 ^ 64)) then 136 else 105)) := by
    simp only [hu2, SymState.toState_pc, uwmSymSbJ238b.res, E.eval, BinOp.eval, CmpOp.eval,
      hreg1 .x12 (by decide), hx12]
    change (if (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (SB_P238 / 2 ^ 64)) then _ else _) + _ = _
    split_ifs <;> exact bv_reloc_off base _ _ _ rfl
  obtain ⟨u3, sc1, hsc1, hstC1, hu3pc, hu3_regs, hu3_mem⟩ :=
    u128_branch3_spec (base := base) (rLo := .x29) (rHi := .x30) (idxB0 := 104) (idxHit := 136) (idxFall := 107)
      uwmSymSbJ238c1 uwmIndepSbJ238c1 uwmMemSbJ238c1 uwmSymSbJ238c2 uwmIndepSbJ238c2 uwmMemSbJ238c2
      (by simpa [uwmSbJ238c1] using CodeAt.sub hcode 105 1 (by decide))
      (by simpa [uwmSbJ238c2] using CodeAt.sub hcode 106 1 (by decide))
      (fun u => ⟨by simp [Result.obligs, uwmSymSbJ238c1.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSbJ238c1.res, E.eval, CmpOp.eval]
           by_cases hc : (u.getReg .x12 != u.getReg .x30) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      (fun u => ⟨by simp [Result.obligs, uwmSymSbJ238c2.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSbJ238c2.res, E.eval, CmpOp.eval]
           by_cases hc : ((u.getReg .x11).ult (u.getReg .x29)) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      hrk128 (by decide) u2 hu2pc (by rw [hreg2 .x11 (by decide), hreg1 .x11 (by decide), hx11])
      (by rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hx12])
      (by rw [hreg2 .x29 (by decide), hu1_29]) hu2_30
  have hst_s3 : Steps image s (21 + sc1) (21 + sc1) u3 :=
    Steps.of_eq (hst238a.trans (hst238b.trans hstC1))
      (by rw [show uwmSymSbJ238a.res.steps = 11 from rfl, show uwmSymSbJ238b.res.steps = 10 from rfl]; omega)
      (by rw [show uwmSymSbJ238a.res.cycles = 11 from rfl, show uwmSymSbJ238b.res.cycles = 10 from rfl]; omega)
  have hreg_s3 : RegsPreserved uwmSbClob s u3 := fun r hr =>
    (hu3_regs r).trans ((hreg2.mono (by decide) r hr).trans (hreg1.mono (by decide) r hr))
  have hmem_s3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [hu3_mem, hmem2]
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) := by rw [hu3_regs, hreg2 .x11 (by decide), hreg1 .x11 (by decide), hx11]
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64) := by rw [hu3_regs, hreg2 .x12 (by decide), hreg1 .x12 (by decide), hx12]
  by_cases h238 : rk < SB_P238
  · -- Branch `rk < P238`: `[136..163]`
    rw [if_pos h238] at hu3pc
    have hst119a := symRun_reloc uwmSymSbJ119a uwmIndepSbJ119a (by simpa [uwmSbJ119a] using CodeAt.sub hcode 136 11 (by decide)) u3 hu3pc
      (by simp [Result.obligs, uwmSymSbJ119a.res, Oblig.all])
    set u4 := uwmSymSbJ119a.res.st.toState u3 _ with hu4
    have hreg4 : RegsPreserved [.x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbJ119a, hmem_s3]
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 (SB_P119 % 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, uwmSymSbJ119a.res, RegFile.get, E.eval, BinOp.eval]; decide
    have hst119b := symRun_reloc uwmSymSbJ119b uwmIndepSbJ119b (by simpa [uwmSbJ119b] using CodeAt.sub hcode 147 8 (by decide)) u4
      (by simp only [hu4, SymState.toState_pc, uwmSymSbJ119a.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [Result.obligs, uwmSymSbJ119b.res, Oblig.all])
    set u5 := uwmSymSbJ119b.res.st.toState u4 _ with hu5
    have hreg5 : RegsPreserved [.x30] u4 u5 := SymState.regsPreserved (by decide) u4 _
    have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbJ119b, hmem4]
    have hu5_30 : u5.getReg .x30 = BitVec.ofNat 64 (SB_P119 / 2 ^ 64) := by
      simp only [hu5, SymState.toState_getReg, uwmSymSbJ119b.res, RegFile.get, E.eval, BinOp.eval]; decide
    have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 *
        (if (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (SB_P119 / 2 ^ 64)) then 163 else 155)) := by
      simp only [hu5, SymState.toState_pc, uwmSymSbJ119b.res, E.eval, BinOp.eval, CmpOp.eval,
        hreg4 .x12 (by decide), hu3_12]
      change (if (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (SB_P119 / 2 ^ 64)) then _ else _) + _ = _
      split_ifs <;> exact bv_reloc_off base _ _ _ rfl
    obtain ⟨u6, sc2, hsc2, hstC2, hu6pc, hu6_regs, hu6_mem⟩ :=
      u128_branch3_spec (base := base) (rLo := .x29) (rHi := .x30) (idxB0 := 154) (idxHit := 163) (idxFall := 157)
        uwmSymSbJ119c1 uwmIndepSbJ119c1 uwmMemSbJ119c1 uwmSymSbJ119c2 uwmIndepSbJ119c2 uwmMemSbJ119c2
        (by simpa [uwmSbJ119c1] using CodeAt.sub hcode 155 1 (by decide))
        (by simpa [uwmSbJ119c2] using CodeAt.sub hcode 156 1 (by decide))
        (fun u => ⟨by simp [Result.obligs, uwmSymSbJ119c1.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbJ119c1.res, E.eval, CmpOp.eval]
             by_cases hc : (u.getReg .x12 != u.getReg .x30) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (fun u => ⟨by simp [Result.obligs, uwmSymSbJ119c2.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbJ119c2.res, E.eval, CmpOp.eval]
             by_cases hc : ((u.getReg .x11).ult (u.getReg .x29)) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        hrk128 (by decide) u5 hu5pc (by rw [hreg5 .x11 (by decide), hreg4 .x11 (by decide), hu3_11])
        (by rw [hreg5 .x12 (by decide), hreg4 .x12 (by decide), hu3_12])
        (by rw [hreg5 .x29 (by decide), hu4_29]) hu5_30
    have hst_s6 : Steps image s (21 + sc1 + 19 + sc2) (21 + sc1 + 19 + sc2) u6 :=
      Steps.of_eq (hst_s3.trans (hst119a.trans (hst119b.trans hstC2)))
        (by rw [show uwmSymSbJ119a.res.steps = 11 from rfl, show uwmSymSbJ119b.res.steps = 8 from rfl]; omega)
        (by rw [show uwmSymSbJ119a.res.cycles = 11 from rfl, show uwmSymSbJ119b.res.cycles = 8 from rfl]; omega)
    have hreg_s6 : RegsPreserved uwmSbClob s u6 := fun r hr =>
      (hu6_regs r).trans ((hreg5.mono (by decide) r hr).trans ((hreg4.mono (by decide) r hr).trans (hreg_s3 r hr)))
    have hmem_s6 : ∀ a, u6.getMem a = s.getMem a := fun a => by rw [hu6_mem, hmem5]
    by_cases h119 : rk < SB_P119
    · have hs0Eq : s0Init = 0 := by simp [s0Init, h238, h119]
      have hrEq : rInit = rk := by simp [rInit, hs0Eq, mitmPref]
      rw [if_pos h119] at hu6pc
      have hst0 := symRun_reloc uwmSymSbJSet0 uwmIndepSbJSet0 (by simpa [uwmSbJSet0] using CodeAt.sub hcode 163 1 (by decide)) u6 hu6pc
        (by simp [Result.obligs, uwmSymSbJSet0.res, Oblig.all])
      set u7 := uwmSymSbJSet0.res.st.toState u6 _ with hu7
      have hreg7 : RegsPreserved [.x23] u6 u7 := SymState.regsPreserved (by decide) u6 _
      exact doPtrs u7 (21 + sc1 + 19 + sc2 + 1) (by omega)
        (Steps.of_eq (hst_s6.trans hst0) (by rw [show uwmSymSbJSet0.res.steps = 1 from rfl])
          (by rw [show uwmSymSbJSet0.res.cycles = 1 from rfl]))
        (by simp only [hu7, SymState.toState_pc, uwmSymSbJSet0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by simp only [hu7, SymState.toState_getReg, uwmSymSbJSet0.res, RegFile.get, E.eval, hs0Eq])
        (by rw [hreg7 .x11 (by decide), hu6_regs, hreg5 .x11 (by decide), hreg4 .x11 (by decide), hu3_11, hrEq])
        (by rw [hreg7 .x12 (by decide), hu6_regs, hreg5 .x12 (by decide), hreg4 .x12 (by decide), hu3_12, hrEq])
        (hreg_s6.trans (hreg7.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun a => by rw [SymState.memEq_of_nil uwmMemSbJSet0, hmem_s6])
        (by simp [hs0Eq, mitmPref]) (by simp only [hs0Eq, Nat.zero_add, sb_pref_119]; exact h119) (by omega)
    · have hs0Eq : s0Init = 119 := by simp [s0Init, h238, h119]
      rw [if_neg h119] at hu6pc
      have hst119 := symRun_reloc uwmSymSbJSet119 uwmIndepSbJSet119 (by simpa [uwmSbJSet119] using CodeAt.sub hcode 157 1 (by decide)) u6 hu6pc
        (by simp [Result.obligs, uwmSymSbJSet119.res, Oblig.all])
      set u7 := uwmSymSbJSet119.res.st.toState u6 _ with hu7
      have hreg7 : RegsPreserved [.x23] u6 u7 := SymState.regsPreserved (by decide) u6 _
      exact doSub u7 (21 + sc1 + 19 + sc2 + 1) SB_P119 (by omega)
        (Steps.of_eq (hst_s6.trans hst119) (by rw [show uwmSymSbJSet119.res.steps = 1 from rfl])
          (by rw [show uwmSymSbJSet119.res.cycles = 1 from rfl]))
        (by simp only [hu7, SymState.toState_pc, uwmSymSbJSet119.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hs0Eq, sb_pref_119]) (by omega)
        (by rw [hs0Eq, show 119 + 119 = 238 from rfl, sb_pref_238]; exact h238) (by omega)
        (by simp only [hu7, SymState.toState_getReg, uwmSymSbJSet119.res, RegFile.get, E.eval, hs0Eq])
        (by rw [hreg7 .x11 (by decide), hu6_regs, hreg5 .x11 (by decide), hreg4 .x11 (by decide), hu3_11])
        (by rw [hreg7 .x12 (by decide), hu6_regs, hreg5 .x12 (by decide), hreg4 .x12 (by decide), hu3_12])
        (by rw [hreg7 .x29 (by decide), hu6_regs, hreg5 .x29 (by decide), hu4_29])
        (by rw [hreg7 .x30 (by decide), hu6_regs, hu5_30])
        (hreg_s6.trans (hreg7.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun a => by rw [SymState.memEq_of_nil uwmMemSbJSet119, hmem_s6])
  · -- Branch `rk ≥ P238`: `[107..135]`
    rw [if_neg h238] at hu3pc
    have hst357a := symRun_reloc uwmSymSbJ357a uwmIndepSbJ357a (by simpa [uwmSbJ357a] using CodeAt.sub hcode 107 11 (by decide)) u3 hu3pc
      (by simp [Result.obligs, uwmSymSbJ357a.res, Oblig.all])
    set u4 := uwmSymSbJ357a.res.st.toState u3 _ with hu4
    have hreg4 : RegsPreserved [.x5] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbJ357a, hmem_s3]
    have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (SB_P357 % 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, uwmSymSbJ357a.res, RegFile.get, E.eval, BinOp.eval]; decide
    have hst357b := symRun_reloc uwmSymSbJ357b uwmIndepSbJ357b (by simpa [uwmSbJ357b] using CodeAt.sub hcode 118 10 (by decide)) u4
      (by simp only [hu4, SymState.toState_pc, uwmSymSbJ357a.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp [Result.obligs, uwmSymSbJ357b.res, Oblig.all])
    set u5 := uwmSymSbJ357b.res.st.toState u4 _ with hu5
    have hreg5 : RegsPreserved [.x6] u4 u5 := SymState.regsPreserved (by decide) u4 _
    have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbJ357b, hmem4]
    have hu5_6 : u5.getReg .x6 = BitVec.ofNat 64 (SB_P357 / 2 ^ 64) := by
      simp only [hu5, SymState.toState_getReg, uwmSymSbJ357b.res, RegFile.get, E.eval, BinOp.eval]; decide
    have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 *
        (if (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (SB_P357 / 2 ^ 64)) then 134 else 128)) := by
      simp only [hu5, SymState.toState_pc, uwmSymSbJ357b.res, E.eval, BinOp.eval, CmpOp.eval,
        hreg4 .x12 (by decide), hu3_12]
      change (if (BitVec.ofNat 64 (rk / 2 ^ 64)).ult (BitVec.ofNat 64 (SB_P357 / 2 ^ 64)) then _ else _) + _ = _
      split_ifs <;> exact bv_reloc_off base _ _ _ rfl
    obtain ⟨u6, sc2, hsc2, hstC2, hu6pc, hu6_regs, hu6_mem⟩ :=
      u128_branch3_spec (base := base) (rLo := .x5) (rHi := .x6) (idxB0 := 127) (idxHit := 134) (idxFall := 130)
        uwmSymSbJ357c1 uwmIndepSbJ357c1 uwmMemSbJ357c1 uwmSymSbJ357c2 uwmIndepSbJ357c2 uwmMemSbJ357c2
        (by simpa [uwmSbJ357c1] using CodeAt.sub hcode 128 1 (by decide))
        (by simpa [uwmSbJ357c2] using CodeAt.sub hcode 129 1 (by decide))
        (fun u => ⟨by simp [Result.obligs, uwmSymSbJ357c1.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbJ357c1.res, E.eval, CmpOp.eval]
             by_cases hc : (u.getReg .x12 != u.getReg .x6) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (fun u => ⟨by simp [Result.obligs, uwmSymSbJ357c2.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbJ357c2.res, E.eval, CmpOp.eval]
             by_cases hc : ((u.getReg .x11).ult (u.getReg .x5)) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        hrk128 (by decide) u5 hu5pc (by rw [hreg5 .x11 (by decide), hreg4 .x11 (by decide), hu3_11])
        (by rw [hreg5 .x12 (by decide), hreg4 .x12 (by decide), hu3_12])
        (by rw [hreg5 .x5 (by decide), hu4_5]) hu5_6
    have hst_s6 : Steps image s (21 + sc1 + 21 + sc2) (21 + sc1 + 21 + sc2) u6 :=
      Steps.of_eq (hst_s3.trans (hst357a.trans (hst357b.trans hstC2)))
        (by rw [show uwmSymSbJ357a.res.steps = 11 from rfl, show uwmSymSbJ357b.res.steps = 10 from rfl]; omega)
        (by rw [show uwmSymSbJ357a.res.cycles = 11 from rfl, show uwmSymSbJ357b.res.cycles = 10 from rfl]; omega)
    have hreg_s6 : RegsPreserved uwmSbClob s u6 := fun r hr =>
      (hu6_regs r).trans ((hreg5.mono (by decide) r hr).trans ((hreg4.mono (by decide) r hr).trans (hreg_s3 r hr)))
    have hmem_s6 : ∀ a, u6.getMem a = s.getMem a := fun a => by rw [hu6_mem, hmem5]
    by_cases h357 : rk < SB_P357
    · have hs0Eq : s0Init = 238 := by simp [s0Init, h238, h357]
      rw [if_pos h357] at hu6pc
      have hst238 := symRun_reloc uwmSymSbJSet238 uwmIndepSbJSet238 (by simpa [uwmSbJSet238] using CodeAt.sub hcode 134 2 (by decide)) u6 hu6pc
        (by simp [Result.obligs, uwmSymSbJSet238.res, Oblig.all])
      set u7 := uwmSymSbJSet238.res.st.toState u6 _ with hu7
      have hreg7 : RegsPreserved [.x23] u6 u7 := SymState.regsPreserved (by decide) u6 _
      exact doSub u7 (21 + sc1 + 21 + sc2 + 2) SB_P238 (by omega)
        (Steps.of_eq (hst_s6.trans hst238) (by rw [show uwmSymSbJSet238.res.steps = 2 from rfl])
          (by rw [show uwmSymSbJSet238.res.cycles = 2 from rfl]))
        (by simp only [hu7, SymState.toState_pc, uwmSymSbJSet238.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hs0Eq, sb_pref_238]) (by omega)
        (by rw [hs0Eq, show 238 + 119 = 357 from rfl, sb_pref_357]; exact h357) (by omega)
        (by simp only [hu7, SymState.toState_getReg, uwmSymSbJSet238.res, RegFile.get, E.eval, hs0Eq])
        (by rw [hreg7 .x11 (by decide), hu6_regs, hreg5 .x11 (by decide), hreg4 .x11 (by decide), hu3_11])
        (by rw [hreg7 .x12 (by decide), hu6_regs, hreg5 .x12 (by decide), hreg4 .x12 (by decide), hu3_12])
        (by rw [hreg7 .x29 (by decide), hu6_regs, hreg5 .x29 (by decide), hreg4 .x29 (by decide), hu3_regs, hreg2 .x29 (by decide), hu1_29])
        (by rw [hreg7 .x30 (by decide), hu6_regs, hreg5 .x30 (by decide), hreg4 .x30 (by decide), hu3_regs, hu2_30])
        (hreg_s6.trans (hreg7.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun a => by rw [SymState.memEq_of_nil uwmMemSbJSet238, hmem_s6])
    · have hs0Eq : s0Init = 357 := by simp [s0Init, h238, h357]
      rw [if_neg h357] at hu6pc
      have hst357 := symRun_reloc uwmSymSbJSet357 uwmIndepSbJSet357 (by simpa [uwmSbJSet357] using CodeAt.sub hcode 130 4 (by decide)) u6 hu6pc
        (by simp [Result.obligs, uwmSymSbJSet357.res, Oblig.all])
      set u7 := uwmSymSbJSet357.res.st.toState u6 _ with hu7
      have hreg7 : RegsPreserved [.x23, .x29, .x30] u6 u7 := SymState.regsPreserved (by decide) u6 _
      exact doSub u7 (21 + sc1 + 21 + sc2 + 4) SB_P357 (by omega)
        (Steps.of_eq (hst_s6.trans hst357) (by rw [show uwmSymSbJSet357.res.steps = 4 from rfl])
          (by rw [show uwmSymSbJSet357.res.cycles = 4 from rfl]))
        (by simp only [hu7, SymState.toState_pc, uwmSymSbJSet357.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hs0Eq, sb_pref_357]) (by omega)
        (by rw [hs0Eq, show 357 + 119 = 476 from rfl, htot2]; exact hrk) (by omega)
        (by simp only [hu7, SymState.toState_getReg, uwmSymSbJSet357.res, RegFile.get, E.eval, hs0Eq])
        (by rw [hreg7 .x11 (by decide), hu6_regs, hreg5 .x11 (by decide), hreg4 .x11 (by decide), hu3_11])
        (by rw [hreg7 .x12 (by decide), hu6_regs, hreg5 .x12 (by decide), hreg4 .x12 (by decide), hu3_12])
        (by simp only [hu7, SymState.toState_getReg, uwmSymSbJSet357.res, RegFile.get, E.eval, BinOp.eval,
              hu6_regs, hreg5 .x5 (by decide), hu4_5, BitVec.add_zero])
        (by simp only [hu7, SymState.toState_getReg, uwmSymSbJSet357.res, RegFile.get, E.eval, BinOp.eval,
              hu6_regs, hu5_6, BitVec.add_zero])
        (hreg_s6.trans (hreg7.mono (by decide)) (fun _ h => h) (fun _ h => h))
        (fun a => by rw [SymState.memEq_of_nil uwmMemSbJSet357, hmem_s6])

/-! ### Part 2: Shape-B Linear Scan (`[184..252]`) -/

private theorem uwm_sb_iter_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    {s0 r : Nat} (hs0 : s0 ≤ 475) (hr128 : r < 2 ^ 128)
    (s : MachineState) (hdp : Dp0InMem s ADDR_DP0_B 11 53 475)
    (hpc  : s.pc = base + BitVec.ofNat 64 (4 * 184))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 s0)
    (hx5  : s.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0))
    (hx6  : s.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51))
    (hx7  : s.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0)))
    (hx28 : s.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 51))
    (hx25 : s.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 102))
    (hx26 : s.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 102))
    (hx27 : s.getReg .x27 = 55#64)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    let cnt0 := mitmCnt0 53 51 10 11 475 s0
    let cnt1 := mitmCnt1 53 51 10 11 475 s0
    let cnt  := mitmCnt  53 51 10 11 475 s0
    let hit  := r < cnt
    ∃ t : MachineState, ∃ st cyc : Nat,
      (if hit then st ≤ 47 ∧ cyc ≤ 77 else st ≤ 55 ∧ cyc ≤ 85) ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if hit then 253 else 184)) ∧
      (hit →
        let c0 := if r < cnt0 then 0 else if r - cnt0 < cnt1 then 1 else 2
        let rem'' := if r < cnt0 then r else if r - cnt0 < cnt1 then r - cnt0 else r - cnt0 - cnt1
        let rCnt := dpAtMost 53 51 11 (2 - c0) (475 - s0)
        0 < rCnt ∧
        t.getReg .x23 = BitVec.ofNat 64 s0 ∧
        t.getReg .x24 = BitVec.ofNat 64 c0 ∧
        t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt) ∧
      (¬ hit → s0 < 475 →
        t.getReg .x23 = BitVec.ofNat 64 (s0 + 1) ∧
        t.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) ∧
        t.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - (s0 + 1))) ∧
        t.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - (s0 + 1))) - BitVec.ofNat 64 (8 * 51) ∧
        t.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - (s0 + 1))) - BitVec.ofNat 64 (8 * 102) ∧
        t.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 102) ∧
        t.getReg .x27 = 55#64 ∧
        t.getReg .x11 = BitVec.ofNat 64 ((r - cnt) % 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((r - cnt) / 2 ^ 64)) ∧
      RegsPreserved uwmSbClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro cnt0 cnt1 cnt hit
  have hdpB_toNat : ∀ k' sv' d', k' ≤ 11 → sv' ≤ 475 → d' ≤ 102 → 8 * d' ≤ 8192 * k' + 512 + 8 * sv' →
      (ADDR_DP0_B + BitVec.ofNat 64 (8192 * k' + 512 + 8 * sv') - BitVec.ofNat 64 (8 * d')).toNat =
        0x28000 + (8192 * k' + 512 + 8 * sv' - 8 * d') := fun k' sv' d' hk' hsv' hd' hle => by
    rw [add_sub_assoc, bv_ofNat_sub hle (by omega), BitVec.toNat_add,
      show ADDR_DP0_B.toNat = 0x28000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsub8 : ∀ n, 8 ≤ n → n < 2 ^ 64 →
      BitVec.ofNat 64 n + (18446744073709551608#64 : Word) = BitVec.ofNat 64 (n - 8) := fun n h1 h2 => by
    rw [show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt h2]; omega), bv_ofNat_toNat_of_lt h2]
  -- DP0 values
  have hdp_l0 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0)) =
      BitVec.ofNat 64 (dpCnt 53 51 10 0 s0) := by
    simpa only [show 53 - 2 = 51 from rfl] using (hdp 10 (by decide)).2 s0 (by omega)
  have hdp_r0 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0))) =
      BitVec.ofNat 64 (dpCnt 53 51 11 0 (475 - s0)) := by
    simpa only [show 53 - 2 = 51 from rfl] using (hdp 11 le_rfl).2 (475 - s0) (by omega)
  have hdp_r1 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 51)) =
      if 51 ≤ 475 - s0 then BitVec.ofNat 64 (dpCnt 53 51 10 0 (475 - s0 - 51)) else 0#64 := by
    simpa only [show 53 - 2 = 51 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 10) (sv := 475 - s0) (d := 51) (by decide) (by decide) (by omega)
  have hdp_l1 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51)) =
      if 51 ≤ s0 then BitVec.ofNat 64 (dpCnt 53 51 9 0 (s0 - 51)) else 0#64 := by
    simpa only [show 53 - 2 = 51 from rfl] using
      Dp0InMem.getMem_sub hdp (k := 9) (sv := s0) (d := 51) (by decide) (by decide) (by omega)
  have hr1_mul : (if 51 ≤ 475 - s0 then BitVec.ofNat 64 (dpCnt 53 51 10 0 (475 - s0 - 51)) else 0#64) * 11#64 =
      BitVec.ofNat 64 (dpCnt 53 51 11 1 (475 - s0)) := by
    rw [dpCnt_one_eq_mul_zero 53 51 (by decide) 11 (475 - s0) (by decide), show (11 - 1 : Nat) = 10 from rfl]
    split_ifs with h
    · rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hl1_mul : (if 51 ≤ s0 then BitVec.ofNat 64 (dpCnt 53 51 9 0 (s0 - 51)) else 0#64) * 10#64 =
      BitVec.ofNat 64 (dpCnt 53 51 10 1 s0) := by
    rw [dpCnt_one_eq_mul_zero 53 51 (by decide) 10 s0 (by decide), show (10 - 1 : Nat) = 9 from rfl]
    split_ifs with h
    · rw [show (10#64 : Word) = BitVec.ofNat 64 10 from rfl, bv_ofNat_mul, Nat.mul_comm]
    · rfl
  have hrAtMost1 : BitVec.ofNat 64 (dpCnt 53 51 11 0 (475 - s0)) + BitVec.ofNat 64 (dpCnt 53 51 11 1 (475 - s0)) =
      BitVec.ofNat 64 (dpAtMost 53 51 11 1 (475 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [Nat.one_ne_zero, ↓reduceIte]
  have hrAtMost2 : BitVec.ofNat 64 (dpAtMost 53 51 11 1 (475 - s0)) + BitVec.ofNat 64 (dpCnt 53 51 11 2 (475 - s0)) =
      BitVec.ofNat 64 (dpAtMost 53 51 11 2 (475 - s0)) := by
    rw [bv_ofNat_add]; unfold dpAtMost; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, Nat.one_ne_zero, ↓reduceIte]
  -- `[184..191]` uwmSbA0
  have hoblA0 : uwmSymSbA0.res.obligs s := by
    simp only [Result.obligs, uwmSymSbA0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx7, hx28, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [hdpB_toNat 10 (475 - s0) 51 (by decide) (by omega) (by decide) (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hdpB_toNat 10 (475 - s0) 51 (by decide) (by omega) (by decide) (by omega)]; omega),
      accessValid_of_nat _ 8 (by have h := hdpB_toNat 11 (475 - s0) 0 (by decide) (by omega) (by decide) (by omega)
                                 simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                 rw [h]; unfold MEMORY_BYTES; omega)
        (by have h := hdpB_toNat 11 (475 - s0) 0 (by decide) (by omega) (by decide) (by omega)
            simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)⟩
  have hstA0 := symRun_reloc uwmSymSbA0 uwmIndepSbA0 (by simpa [uwmSbA0] using CodeAt.sub hcode 184 8 (by decide)) s hpc hoblA0
  set u1 := uwmSymSbA0.res.st.toState s _ with hu1
  have hregA0 : RegsPreserved [.x14, .x15, .x16, .x29, .x30] s u1 := SymState.regsPreserved (by decide) s _
  have hmemA0 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil uwmMemSbA0 s _
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (dpCnt 53 51 11 0 (475 - s0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval, hx7, BitVec.add_zero, hdp_r0]
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 (dpAtMost 53 51 11 1 (475 - s0)) := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval, BinOp.eval,
      hx7, hx28, BitVec.add_zero, hdp_r0, hdp_r1, hr1_mul, hrAtMost1]
  have hu1_30 : u1.getReg .x30 = 0#64 := by
    simp only [hu1, SymState.toState_getReg, uwmSymSbA0.res, RegFile.get, E.eval]
  -- `[192..193]` optional `r2` when `s0 < 374`
  have hr2Step : ∃ u1b : MachineState, ∃ stR2 cycR2 : Nat,
      stR2 ≤ 2 ∧ cycR2 ≤ 5 ∧ Steps image u1 stR2 cycR2 u1b ∧
      u1b.pc = base + BitVec.ofNat 64 (4 * 194) ∧
      u1b.getReg .x30 = BitVec.ofNat 64 (dpCnt 53 51 11 2 (475 - s0)) ∧
      RegsPreserved [.x30] u1 u1b ∧
      (∀ a, u1b.getMem a = s.getMem a) := by
    have hult : (BitVec.ofNat 64 s0).ult 374#64 = decide (s0 < 374) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (374#64 : Word).toNat = 374 from rfl]
    by_cases hlt374 : s0 < 374
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 192) := by
        simp only [hu1, SymState.toState_pc, uwmSymSbA0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx23, hult, decide_eq_true hlt374, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hoblR2 : uwmSymSbAr2.res.obligs u1 := by
        simp only [Result.obligs, uwmSymSbAr2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregA0 .x25 (by decide), hx25, BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8
          (by rw [hdpB_toNat 9 (475 - s0) 102 (by decide) (by omega) le_rfl (by omega)]; unfold MEMORY_BYTES; omega)
          (by rw [hdpB_toNat 9 (475 - s0) 102 (by decide) (by omega) le_rfl (by omega)]; omega)
      have hstR2 := symRun_reloc uwmSymSbAr2 uwmIndepSbAr2 (by simpa [uwmSbAr2] using CodeAt.sub hcode 192 2 (by decide)) u1 hu1pc hoblR2
      set u1b := uwmSymSbAr2.res.st.toState u1 _ with hu1b
      have hdp_r2_addr : ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 102) =
          ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (475 - s0 - 102)) := by
        rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
          show 8192 * 9 + 512 + 8 * (475 - s0) - 8 * 102 = 8192 * 9 + 512 + 8 * (475 - s0 - 102) by omega]
      have hdp_r2 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 102)) =
          BitVec.ofNat 64 (dpCnt 53 51 9 0 (475 - s0 - 102)) := by
        rw [hdp_r2_addr]
        simpa only [show 53 - 2 = 51 from rfl] using (hdp 9 (by decide)).2 (475 - s0 - 102) (by omega)
      refine ⟨u1b, 2, 5, le_rfl, le_rfl,
        Steps.of_eq hstR2 (by rw [show uwmSymSbAr2.res.steps = 2 from rfl]) (by rw [show uwmSymSbAr2.res.cycles = 5 from rfl]),
        by simp only [hu1b, SymState.toState_pc, uwmSymSbAr2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp only [hu1b, SymState.toState_getReg, uwmSymSbAr2.res, RegFile.get, E.eval, BinOp.eval,
             hregA0 .x25 (by decide), hregA0 .x27 (by decide), hx25, hx27, BitVec.add_zero, hmemA0, hdp_r2]
           rw [dpCnt_two_eq_mul_zero 53 51 (by decide) 11 (475 - s0), if_pos ⟨by decide, by omega⟩,
             show 11 * (11 - 1) / 2 = 55 from rfl, show 11 - 2 = 9 from rfl, show 2 * 51 = 102 from rfl,
             show (55#64 : Word) = BitVec.ofNat 64 55 from rfl, bv_ofNat_mul, Nat.mul_comm],
        SymState.regsPreserved (by decide) u1 _,
        fun a => by rw [SymState.memEq_of_nil uwmMemSbAr2, hmemA0]⟩
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 194) := by
        simp only [hu1, SymState.toState_pc, uwmSymSbA0.res, E.eval, BinOp.eval, CmpOp.eval,
          hx23, hult, decide_eq_false hlt374, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hr2_0 : dpCnt 53 51 11 2 (475 - s0) = 0 := by
        rw [dpCnt_two_eq_mul_zero 53 51 (by decide) 11 (475 - s0), if_neg (by omega)]
      refine ⟨u1, 0, 0, by omega, by omega, Steps.refl u1, hu1pc, by rw [hu1_30, hr2_0], fun _ _ => rfl, hmemA0⟩
  obtain ⟨u1b, stR2, cycR2, hstR2_le, hcycR2_le, hstR2, hu1bpc, hu1b_30, hregR2, hmem1b⟩ := hr2Step
  -- `[194..198]` uwmSbA1 (test `r < cnt0`)
  have hmul0 := u128_mul_parts
    (lt_trans (dpCnt_zero_lt_2p63 53 10 s0 (by decide) (by decide) (by decide)) (by decide))
    (lt_trans (dpAtMost_lt_2p63 53 11 2 (475 - s0) (by decide) (by decide) le_rfl) (by decide))
  have hcnt0_eq : dpCnt 53 51 10 0 s0 * dpAtMost 53 51 11 2 (475 - s0) = cnt0 := rfl
  rw [hcnt0_eq] at hmul0
  have hoblA1 : uwmSymSbA1.res.obligs u1b := by
    simp only [Result.obligs, uwmSymSbA1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregR2 .x5 (by decide), hregA0 .x5 (by decide), hx5, BitVec.add_zero, and_true]
    exact accessValid_of_nat _ 8 (by have h := hdpB_toNat 10 s0 0 (by decide) (by omega) (by decide) (by omega)
                                     simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
                                     rw [h]; unfold MEMORY_BYTES; omega)
      (by have h := hdpB_toNat 10 s0 0 (by decide) (by omega) (by decide) (by omega)
          simp only [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h; rw [h]; omega)
  have hstA1 := symRun_reloc uwmSymSbA1 uwmIndepSbA1 (by simpa [uwmSbA1] using CodeAt.sub hcode 194 5 (by decide)) u1b hu1bpc hoblA1
  set u2 := uwmSymSbA1.res.st.toState u1b _ with hu2
  have hregA1 : RegsPreserved [.x13, .x16, .x17, .x30] u1b u2 := SymState.regsPreserved (by decide) u1b _
  have hmemA1 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbA1, hmem1b]
  have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (dpAtMost 53 51 11 2 (475 - s0)) := by
    simp only [hu2, SymState.toState_getReg, uwmSymSbA1.res, RegFile.get, E.eval, BinOp.eval,
      hregR2 .x15 (by decide), hu1_15, hu1b_30, hrAtMost2]
  have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, uwmSymSbA1.res, RegFile.get, E.eval, BinOp.eval,
      hregR2 .x5 (by decide), hregA0 .x5 (by decide), hx5, hregR2 .x15 (by decide), hu1_15, hu1b_30,
      BitVec.add_zero, hmem1b, hdp_l0, hrAtMost2, hmul0.1]
  have hu2_17 : u2.getReg .x17 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, uwmSymSbA1.res, RegFile.get, E.eval, BinOp.eval,
      hregR2 .x5 (by decide), hregA0 .x5 (by decide), hx5, hregR2 .x15 (by decide), hu1_15, hu1b_30,
      BitVec.add_zero, hmem1b, hdp_l0, hrAtMost2, hmul0.2.1]
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 *
      (if (BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt0 / 2 ^ 64)) then 239 else 199)) := by
    simp only [hu2, SymState.toState_pc, uwmSymSbA1.res, E.eval, BinOp.eval, CmpOp.eval,
      hregR2 .x5 (by decide), hregA0 .x5 (by decide), hx5, hregR2 .x12 (by decide), hregA0 .x12 (by decide), hx12,
      hregR2 .x15 (by decide), hu1_15, hu1b_30, BitVec.add_zero, hmem1b, hdp_l0, hrAtMost2, hmul0.2.1]
    split_ifs <;> exact bv_reloc_off base _ _ _ rfl
  obtain ⟨u3, scA, hscA, hstCA, hu3pc, hu3_regs, hu3_mem⟩ :=
    u128_branch3_spec (base := base) (rLo := .x16) (rHi := .x17) (idxB0 := 198) (idxHit := 239) (idxFall := 201)
      uwmSymSbAc1 uwmIndepSbAc1 uwmMemSbAc1 uwmSymSbAc2 uwmIndepSbAc2 uwmMemSbAc2
      (by simpa [uwmSbAc1] using CodeAt.sub hcode 199 1 (by decide))
      (by simpa [uwmSbAc2] using CodeAt.sub hcode 200 1 (by decide))
      (fun u => ⟨by simp [Result.obligs, uwmSymSbAc1.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSbAc1.res, E.eval, CmpOp.eval]
           by_cases hc : (u.getReg .x12 != u.getReg .x17) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      (fun u => ⟨by simp [Result.obligs, uwmSymSbAc2.res, Oblig.all],
        by simp only [SymState.toState_pc, uwmSymSbAc2.res, E.eval, CmpOp.eval]
           by_cases hc : ((u.getReg .x11).ult (u.getReg .x16)) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
      hr128 hmul0.2.2 u2 hu2pc
      (by rw [hregA1 .x11 (by decide), hregR2 .x11 (by decide), hregA0 .x11 (by decide), hx11])
      (by rw [hregA1 .x12 (by decide), hregR2 .x12 (by decide), hregA0 .x12 (by decide), hx12])
      hu2_16 hu2_17
  have hreg_s3 : RegsPreserved uwmSbClob s u3 := fun r hr =>
    (hu3_regs r).trans ((hregA1.mono (by decide) r hr).trans ((hregR2.mono (by decide) r hr).trans (hregA0.mono (by decide) r hr)))
  have hmem_s3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [hu3_mem, hmemA1]
  have hst_s3 : Steps image s (8 + stR2 + 5 + scA) (11 + cycR2 + 11 + scA) u3 :=
    Steps.of_eq (hstA0.trans (hstR2.trans (hstA1.trans hstCA)))
      (by rw [show uwmSymSbA0.res.steps = 8 from rfl, show uwmSymSbA1.res.steps = 5 from rfl]; omega)
      (by rw [show uwmSymSbA0.res.cycles = 11 from rfl, show uwmSymSbA1.res.cycles = 11 from rfl]; omega)
  by_cases hlt0 : r < cnt0
  · have hhit : hit := by dsimp only [hit, cnt, cnt0]; unfold mitmCnt; omega
    rw [if_pos hlt0] at hu3pc
    have hstH0 := symRun_reloc uwmSymSbHit0 uwmIndepSbHit0 (by simpa [uwmSbHit0] using CodeAt.sub hcode 239 5 (by decide)) u3 hu3pc
      (by simp [Result.obligs, uwmSymSbHit0.res, Oblig.all])
    set t := uwmSymSbHit0.res.st.toState u3 _ with ht
    have hregH0 : RegsPreserved [.x10, .x11, .x12, .x24] u3 t := SymState.regsPreserved (by decide) u3 _
    have hrPos : 0 < dpAtMost 53 51 11 2 (475 - s0) := by
      by_contra h0; push Not at h0
      have h1 : dpAtMost 53 51 11 2 (475 - s0) = 0 := by omega
      have : cnt0 = 0 := by unfold cnt0 mitmCnt0; rw [h1, mul_zero]
      omega
    refine ⟨t, 8 + stR2 + 5 + scA + 5, 11 + cycR2 + 11 + scA + 5, by simp only [hhit, ↓reduceIte]; omega,
      Steps.of_eq (hst_s3.trans hstH0) (by rw [show uwmSymSbHit0.res.steps = 5 from rfl]) (by rw [show uwmSymSbHit0.res.cycles = 5 from rfl]),
      by simp only [hhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbHit0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      fun _ => ⟨by simp only [hlt0, ↓reduceIte, Nat.sub_zero]; exact hrPos,
        by rw [hregH0 .x23 (by decide), hu3_regs, hregA1 .x23 (by decide), hregR2 .x23 (by decide), hregA0 .x23 (by decide), hx23],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval,
             BinOp.eval, hu3_regs, hregA1 .x11 (by decide), hregR2 .x11 (by decide), hregA0 .x11 (by decide), hx11, BitVec.add_zero],
        by simp only [hlt0, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get, E.eval,
             BinOp.eval, hu3_regs, hregA1 .x12 (by decide), hregR2 .x12 (by decide), hregA0 .x12 (by decide), hx12, BitVec.add_zero],
        by simp only [hlt0, ↓reduceIte, Nat.sub_zero, ht, SymState.toState_getReg, uwmSymSbHit0.res, RegFile.get,
             E.eval, BinOp.eval, hu3_regs, hu2_30, BitVec.add_zero]⟩,
      fun h => absurd hhit h,
      hreg_s3.trans (hregH0.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil uwmMemSbHit0, hmem_s3]⟩
  · -- `r ≥ cnt0`: test `r - cnt0 < cnt1` (`[201..212]`)
    rw [if_neg hlt0] at hu3pc
    set r1 := r - cnt0
    have hsub0 := u128_sub_eq (A := r) (B := cnt0) (by omega) hr128
    have hmul1 := u128_mul_parts
      (lt_trans (dpCnt_one_lt_2p63 53 10 s0 (by decide) (by decide) (by decide)) (by decide))
      (lt_trans (dpAtMost_lt_2p63 53 11 1 (475 - s0) (by decide) (by decide) le_rfl) (by decide))
    have hcnt1_eq : dpCnt 53 51 10 1 s0 * dpAtMost 53 51 11 1 (475 - s0) = cnt1 := rfl
    rw [hcnt1_eq] at hmul1
    have hu3_6 : u3.getReg .x6 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51) := by
      rw [hu3_regs, hregA1 .x6 (by decide), hregR2 .x6 (by decide), hregA0 .x6 (by decide), hx6]
    have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) := by
      rw [hu3_regs, hregA1 .x11 (by decide), hregR2 .x11 (by decide), hregA0 .x11 (by decide), hx11]
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) := by
      rw [hu3_regs, hregA1 .x12 (by decide), hregR2 .x12 (by decide), hregA0 .x12 (by decide), hx12]
    have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 (dpCnt 53 51 11 0 (475 - s0)) := by
      rw [hu3_regs, hregA1 .x14 (by decide), hregR2 .x14 (by decide), hu1_14]
    have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 (dpAtMost 53 51 11 1 (475 - s0)) := by
      rw [hu3_regs, hregA1 .x15 (by decide), hregR2 .x15 (by decide), hu1_15]
    have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (cnt0 % 2 ^ 64) := by rw [hu3_regs, hu2_16]
    have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 (cnt0 / 2 ^ 64) := by rw [hu3_regs, hu2_17]
    have hoblB0 : uwmSymSbB0.res.obligs u3 := by
      simp only [Result.obligs, uwmSymSbB0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu3_6, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdpB_toNat 9 s0 51 (by decide) (by omega) (by decide) (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [hdpB_toNat 9 s0 51 (by decide) (by omega) (by decide) (by omega)]; omega)
    have hstB0 := symRun_reloc uwmSymSbB0 uwmIndepSbB0 (by simpa [uwmSbB0] using CodeAt.sub hcode 201 10 (by decide)) u3 hu3pc hoblB0
    set u4 := uwmSymSbB0.res.st.toState u3 _ with hu4
    have hregB0 : RegsPreserved [.x11, .x12, .x13, .x16, .x17, .x29] u3 u4 := SymState.regsPreserved (by decide) u3 _
    have hmemB0 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbB0, hmem_s3]
    have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (r1 % 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval, hu3_11, hu3_16]; exact hsub0.1
    have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 (r1 / 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval, hu3_11, hu3_12, hu3_16, hu3_17]; exact hsub0.2
    have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 (cnt1 % 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu3_6, hu3_15, BitVec.add_zero, hmem_s3, hdp_l1, hl1_mul, hmul1.1]
    have hu4_17 : u4.getReg .x17 = BitVec.ofNat 64 (cnt1 / 2 ^ 64) := by
      simp only [hu4, SymState.toState_getReg, uwmSymSbB0.res, RegFile.get, E.eval, BinOp.eval,
        hu3_6, hu3_15, BitVec.add_zero, hmem_s3, hdp_l1, hl1_mul, hmul1.2.1]
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 *
        (if (BitVec.ofNat 64 (r1 / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt1 / 2 ^ 64)) then 244 else 211)) := by
      simp only [hu4, SymState.toState_pc, uwmSymSbB0.res, E.eval, BinOp.eval, CmpOp.eval,
        hu3_6, hu3_11, hu3_12, hu3_15, hu3_16, hu3_17, BitVec.add_zero, hmem_s3, hdp_l1, hl1_mul,
        hsub0.2, hmul1.2.1]
      split_ifs <;> exact bv_reloc_off base _ _ _ rfl
    obtain ⟨u5, scB, hscB, hstCB, hu5pc, hu5_regs, hu5_mem⟩ :=
      u128_branch3_spec (base := base) (rLo := .x16) (rHi := .x17) (idxB0 := 210) (idxHit := 244) (idxFall := 213)
        uwmSymSbBc1 uwmIndepSbBc1 uwmMemSbBc1 uwmSymSbBc2 uwmIndepSbBc2 uwmMemSbBc2
        (by simpa [uwmSbBc1] using CodeAt.sub hcode 211 1 (by decide))
        (by simpa [uwmSbBc2] using CodeAt.sub hcode 212 1 (by decide))
        (fun u => ⟨by simp [Result.obligs, uwmSymSbBc1.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbBc1.res, E.eval, CmpOp.eval]
             by_cases hc : (u.getReg .x12 != u.getReg .x17) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (fun u => ⟨by simp [Result.obligs, uwmSymSbBc2.res, Oblig.all],
          by simp only [SymState.toState_pc, uwmSymSbBc2.res, E.eval, CmpOp.eval]
             by_cases hc : ((u.getReg .x11).ult (u.getReg .x16)) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
          fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
        (by omega) hmul1.2.2 u4 hu4pc hu4_11 hu4_12 hu4_16 hu4_17
    have hreg_s5 : RegsPreserved uwmSbClob s u5 := fun r hr =>
      (hu5_regs r).trans ((hregB0.mono (by decide) r hr).trans (hreg_s3 r hr))
    have hmem_s5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [hu5_mem, hmemB0]
    have hst_s5 : Steps image s (8 + stR2 + 5 + scA + 10 + scB) (11 + cycR2 + 11 + scA + 19 + scB) u5 :=
      Steps.of_eq (hst_s3.trans (hstB0.trans hstCB))
        (by rw [show uwmSymSbB0.res.steps = 10 from rfl]; omega)
        (by rw [show uwmSymSbB0.res.cycles = 19 from rfl]; omega)
    by_cases hlt1 : r1 < cnt1
    · have hhit : hit := by dsimp only [hit, cnt, cnt0, cnt1]; unfold mitmCnt; omega
      rw [if_pos hlt1] at hu5pc
      have hstH1 := symRun_reloc uwmSymSbHit1 uwmIndepSbHit1 (by simpa [uwmSbHit1] using CodeAt.sub hcode 244 5 (by decide)) u5 hu5pc
        (by simp [Result.obligs, uwmSymSbHit1.res, Oblig.all])
      set t := uwmSymSbHit1.res.st.toState u5 _ with ht
      have hregH1 : RegsPreserved [.x10, .x11, .x12, .x24] u5 t := SymState.regsPreserved (by decide) u5 _
      have hrPos : 0 < dpAtMost 53 51 11 1 (475 - s0) := by
        by_contra h0; push Not at h0
        have h1 : dpAtMost 53 51 11 1 (475 - s0) = 0 := by omega
        have : cnt1 = 0 := by unfold cnt1 mitmCnt1; rw [h1, mul_zero]
        omega
      refine ⟨t, 8 + stR2 + 5 + scA + 10 + scB + 5, 11 + cycR2 + 11 + scA + 19 + scB + 5, by simp only [hhit, ↓reduceIte]; omega,
        Steps.of_eq (hst_s5.trans hstH1) (by rw [show uwmSymSbHit1.res.steps = 5 from rfl]) (by rw [show uwmSymSbHit1.res.cycles = 5 from rfl]),
        by simp only [hhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbHit1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun _ => ⟨by simp only [hlt0, hlt1, ↓reduceIte, show 2 - 1 = 1 from rfl]; exact hrPos,
          by rw [hregH1 .x23 (by decide), hu5_regs, hregB0 .x23 (by decide), hu3_regs, hregA1 .x23 (by decide), hregR2 .x23 (by decide), hregA0 .x23 (by decide), hx23],
          by simp only [hlt0, hlt1, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get, E.eval],
          by simp only [hlt0, hlt1, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get, E.eval,
               BinOp.eval, hu5_regs, hu4_11, BitVec.add_zero],
          by simp only [hlt0, hlt1, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get, E.eval,
               BinOp.eval, hu5_regs, hu4_12, BitVec.add_zero],
          by simp only [hlt0, hlt1, ↓reduceIte, show 2 - 1 = 1 from rfl, ht, SymState.toState_getReg, uwmSymSbHit1.res, RegFile.get,
               E.eval, BinOp.eval, hu5_regs, hregB0 .x15 (by decide), hu3_15, BitVec.add_zero]⟩,
        fun h => absurd hhit h,
        hreg_s5.trans (hregH1.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil uwmMemSbHit1, hmem_s5]⟩
    · -- `r1 ≥ cnt1`: subtract `cnt1`, check `s0 < 102`, optionally check `r2 < cnt2` (`[213..238]`)
      rw [if_neg hlt1] at hu5pc
      set r2 := r1 - cnt1
      have hsub1 := u128_sub_eq (A := r1) (B := cnt1) (by omega) (by omega)
      have hstCPre := symRun_reloc uwmSymSbCPre uwmIndepSbCPre (by simpa [uwmSbCPre] using CodeAt.sub hcode 213 6 (by decide)) u5 hu5pc
        (by simp [Result.obligs, uwmSymSbCPre.res, Oblig.all])
      set u6 := uwmSymSbCPre.res.st.toState u5 _ with hu6
      have hregCPre : RegsPreserved [.x11, .x12, .x29] u5 u6 := SymState.regsPreserved (by decide) u5 _
      have hmemCPre : ∀ a, u6.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbCPre, hmem_s5]
      have hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 (r2 % 2 ^ 64) := by
        simp only [hu6, SymState.toState_getReg, uwmSymSbCPre.res, RegFile.get, E.eval, BinOp.eval, hu5_regs, hu4_11, hu4_16]; exact hsub1.1
      have hu6_12 : u6.getReg .x12 = BitVec.ofNat 64 (r2 / 2 ^ 64) := by
        simp only [hu6, SymState.toState_getReg, uwmSymSbCPre.res, RegFile.get, E.eval, BinOp.eval, hu5_regs, hu4_11, hu4_12, hu4_16, hu4_17]; exact hsub1.2
      have hreg_s6 : RegsPreserved uwmSbClob s u6 := hreg_s5.trans (hregCPre.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hst_s6 : Steps image s (8 + stR2 + 5 + scA + 10 + scB + 6) (11 + cycR2 + 11 + scA + 19 + scB + 6) u6 :=
        Steps.of_eq (hst_s5.trans hstCPre) (by rw [show uwmSymSbCPre.res.steps = 6 from rfl]) (by rw [show uwmSymSbCPre.res.cycles = 6 from rfl])
      have hu5_23 : u5.getReg .x23 = BitVec.ofNat 64 s0 := by
        rw [hu5_regs, hregB0 .x23 (by decide), hu3_regs, hregA1 .x23 (by decide), hregR2 .x23 (by decide), hregA0 .x23 (by decide), hx23]
      have hu6_5 : u6.getReg .x5 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) := by
        rw [hregCPre .x5 (by decide), hu5_regs, hregB0 .x5 (by decide), hu3_regs, hregA1 .x5 (by decide), hregR2 .x5 (by decide), hregA0 .x5 (by decide), hx5]
      have hu6_6 : u6.getReg .x6 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51) := by
        rw [hregCPre .x6 (by decide), hu5_regs, hregB0 .x6 (by decide), hu3_6]
      have hu6_7 : u6.getReg .x7 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0)) := by
        rw [hregCPre .x7 (by decide), hu5_regs, hregB0 .x7 (by decide), hu3_regs, hregA1 .x7 (by decide), hregR2 .x7 (by decide), hregA0 .x7 (by decide), hx7]
      have hu6_28 : u6.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 51) := by
        rw [hregCPre .x28 (by decide), hu5_regs, hregB0 .x28 (by decide), hu3_regs, hregA1 .x28 (by decide), hregR2 .x28 (by decide), hregA0 .x28 (by decide), hx28]
      have hu6_25 : u6.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 102) := by
        rw [hregCPre .x25 (by decide), hu5_regs, hregB0 .x25 (by decide), hu3_regs, hregA1 .x25 (by decide), hregR2 .x25 (by decide), hregA0 .x25 (by decide), hx25]
      have hu6_26 : u6.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 102) := by
        rw [hregCPre .x26 (by decide), hu5_regs, hregB0 .x26 (by decide), hu3_regs, hregA1 .x26 (by decide), hregR2 .x26 (by decide), hregA0 .x26 (by decide), hx26]
      have hu6_27 : u6.getReg .x27 = 55#64 := by
        rw [hregCPre .x27 (by decide), hu5_regs, hregB0 .x27 (by decide), hu3_regs, hregA1 .x27 (by decide), hregR2 .x27 (by decide), hregA0 .x27 (by decide), hx27]
      -- Helper for `uwmSbNext` (`[231..238]`)
      have doNext : ∀ (v : MachineState) (stP cycP : Nat),
          stP ≤ 47 → cycP ≤ 77 → ¬ hit → Steps image s stP cycP v →
          v.pc = base + BitVec.ofNat 64 (4 * 231) →
          v.getReg .x23 = BitVec.ofNat 64 s0 →
          v.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) →
          v.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51) →
          v.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0)) →
          v.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 51) →
          v.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 102) →
          v.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 102) →
          v.getReg .x27 = 55#64 →
          v.getReg .x11 = BitVec.ofNat 64 ((r - cnt) % 2 ^ 64) →
          v.getReg .x12 = BitVec.ofNat 64 ((r - cnt) / 2 ^ 64) →
          RegsPreserved uwmSbClob s v → (∀ a, v.getMem a = s.getMem a) →
          ∃ t : MachineState, ∃ st cyc : Nat,
            (if hit then st ≤ 47 ∧ cyc ≤ 77 else st ≤ 55 ∧ cyc ≤ 85) ∧
            Steps image s st cyc t ∧
            t.pc = base + BitVec.ofNat 64 (4 * if hit then 253 else 184) ∧
            (hit →
              let c0 := if r < cnt0 then 0 else if r - cnt0 < cnt1 then 1 else 2
              let rem'' := if r < cnt0 then r else if r - cnt0 < cnt1 then r - cnt0 else r - cnt0 - cnt1
              let rCnt := dpAtMost 53 51 11 (2 - c0) (475 - s0)
              0 < rCnt ∧
              t.getReg .x23 = BitVec.ofNat 64 s0 ∧
              t.getReg .x24 = BitVec.ofNat 64 c0 ∧
              t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
              t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
              t.getReg .x12 = BitVec.ofNat 64 rCnt) ∧
            (¬ hit → s0 < 475 →
              t.getReg .x23 = BitVec.ofNat 64 (s0 + 1) ∧
              t.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (s0 + 1)) ∧
              t.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 51) ∧
              t.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - (s0 + 1))) ∧
              t.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - (s0 + 1))) - BitVec.ofNat 64 (8 * 51) ∧
              t.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - (s0 + 1))) - BitVec.ofNat 64 (8 * 102) ∧
              t.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * (s0 + 1)) - BitVec.ofNat 64 (8 * 102) ∧
              t.getReg .x27 = 55#64 ∧
              t.getReg .x11 = BitVec.ofNat 64 ((r - cnt) % 2 ^ 64) ∧
              t.getReg .x12 = BitVec.ofNat 64 ((r - cnt) / 2 ^ 64)) ∧
            RegsPreserved uwmSbClob s t ∧
            (∀ a, t.getMem a = s.getMem a) := by
        intro v stP cycP hstP hcycP hnhit hstepsP hvpc hv23 hv5 hv6 hv7 hv28 hv25 hv26 hv27 hv11 hv12 hregV hmemV
        have hstN := symRun_reloc uwmSymSbNext uwmIndepSbNext (by simpa [uwmSbNext] using CodeAt.sub hcode 231 8 (by decide)) v hvpc
          (by simp [Result.obligs, uwmSymSbNext.res, Oblig.all])
        set t := uwmSymSbNext.res.st.toState v _ with ht
        have hregN : RegsPreserved [.x5, .x6, .x7, .x23, .x25, .x26, .x28] v t := SymState.regsPreserved (by decide) v _
        refine ⟨t, stP + 8, cycP + 8, by simp only [hnhit, ↓reduceIte]; omega,
          Steps.of_eq (hstepsP.trans hstN) (by rw [show uwmSymSbNext.res.steps = 8 from rfl]) (by rw [show uwmSymSbNext.res.cycles = 8 from rfl]),
          by simp only [hnhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbNext.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          fun h => absurd h hnhit,
          fun _ hs0Lt => ⟨
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv23,
                 show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv5]
               rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
                 show 8192 * 10 + 512 + 8 * s0 + 8 = 8192 * 10 + 512 + 8 * (s0 + 1) by omega],
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv6]
               rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
                 bv_ofNat_add, show 8192 * 9 + 512 + 8 * s0 + 8 = 8192 * 9 + 512 + 8 * (s0 + 1) by omega],
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv7]
               rw [BitVec.add_assoc, hsub8 _ (by omega) (by omega),
                 show 8192 * 11 + 512 + 8 * (475 - s0) - 8 = 8192 * 11 + 512 + 8 * (475 - (s0 + 1)) by omega],
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv28]
               rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
                 show 8192 * 10 + 512 + 8 * (475 - s0) - 8 = 8192 * 10 + 512 + 8 * (475 - (s0 + 1)) by omega],
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv25]
               rw [BitVec.sub_add_comm, BitVec.add_assoc, hsub8 _ (by omega) (by omega),
                 show 8192 * 9 + 512 + 8 * (475 - s0) - 8 = 8192 * 9 + 512 + 8 * (475 - (s0 + 1)) by omega],
            by simp only [ht, SymState.toState_getReg, uwmSymSbNext.res, RegFile.get, E.eval, BinOp.eval, hv26]
               rw [BitVec.sub_add_comm, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
                 bv_ofNat_add, show 8192 * 8 + 512 + 8 * s0 + 8 = 8192 * 8 + 512 + 8 * (s0 + 1) by omega],
            by rw [hregN .x27 (by decide), hv27],
            by rw [hregN .x11 (by decide), hv11],
            by rw [hregN .x12 (by decide), hv12]⟩,
          hregV.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil uwmMemSbNext, hmemV]⟩
      have hult102 : (BitVec.ofNat 64 s0).ult 102#64 = decide (s0 < 102) := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (102#64 : Word).toNat = 102 from rfl]
      by_cases hlt102 : s0 < 102
      · have hcnt2_0 : mitmCnt2 53 51 10 11 475 s0 = 0 := by
          unfold mitmCnt2; rw [dpCnt_two_eq_mul_zero 53 51 (by decide) 10 s0, if_neg (by omega)]; simp
        have hnhit : ¬ hit := by dsimp only [hit, cnt, cnt0, cnt1]; unfold mitmCnt; omega
        have hr2_eq : r2 = r - cnt := by dsimp only [r2, r1, cnt, cnt0, cnt1]; unfold mitmCnt; omega
        exact doNext u6 (8 + stR2 + 5 + scA + 10 + scB + 6) (11 + cycR2 + 11 + scA + 19 + scB + 6) (by omega) (by omega)
          hnhit hst_s6
          (by simp only [hu6, SymState.toState_pc, uwmSymSbCPre.res, E.eval, BinOp.eval, CmpOp.eval,
                hu5_23, hult102, decide_eq_true hlt102, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
          (by rw [hregCPre .x23 (by decide), hu5_23]) hu6_5 hu6_6 hu6_7 hu6_28 hu6_25 hu6_26 hu6_27
          (by rw [hu6_11, hr2_eq]) (by rw [hu6_12, hr2_eq]) hreg_s6 hmemCPre
      · -- `102 ≤ s0`: compute `cnt2` and test `r2 < cnt2` (`[219..230]`)
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 219) := by
          simp only [hu6, SymState.toState_pc, uwmSymSbCPre.res, E.eval, BinOp.eval, CmpOp.eval,
            hu5_23, hult102, decide_eq_false hlt102, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hdp_l2_addr : ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 102) =
            ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8 + 512 + 8 * (s0 - 102)) := by
          rw [add_sub_assoc, bv_ofNat_sub (by omega) (by omega),
            show 8192 * 8 + 512 + 8 * s0 - 8 * 102 = 8192 * 8 + 512 + 8 * (s0 - 102) by omega]
        have hdp_l2 : s.getMem (ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8 + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 102)) =
            BitVec.ofNat 64 (dpCnt 53 51 8 0 (s0 - 102)) := by
          rw [hdp_l2_addr]
          simpa only [show 53 - 2 = 51 from rfl] using (hdp 8 (by decide)).2 (s0 - 102) (by omega)
        have hl2_mul : BitVec.ofNat 64 (dpCnt 53 51 8 0 (s0 - 102)) * 45#64 = BitVec.ofNat 64 (dpCnt 53 51 10 2 s0) := by
          rw [dpCnt_two_eq_mul_zero 53 51 (by decide) 10 s0, if_pos ⟨by decide, by omega⟩,
            show 10 * (10 - 1) / 2 = 45 from rfl, show 10 - 2 = 8 from rfl, show 2 * 51 = 102 from rfl,
            show (45#64 : Word) = BitVec.ofNat 64 45 from rfl, bv_ofNat_mul, Nat.mul_comm]
        set cnt2 := mitmCnt2 53 51 10 11 475 s0
        have hmul2 := u128_mul_parts
          (lt_trans (dpCnt_two_lt_2p63 53 10 s0 (by decide) (by decide) (by decide)) (by decide))
          (lt_trans (dpCnt_zero_lt_2p63 53 11 (475 - s0) (by decide) (by decide) le_rfl) (by decide))
        have hcnt2_eq : dpCnt 53 51 10 2 s0 * dpCnt 53 51 11 0 (475 - s0) = cnt2 := by unfold cnt2 mitmCnt2 dpAtMost; rfl
        rw [hcnt2_eq] at hmul2
        have hoblC0 : uwmSymSbC0.res.obligs u6 := by
          simp only [Result.obligs, uwmSymSbC0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu6_26, BitVec.add_zero, and_true]
          exact accessValid_of_nat _ 8 (by rw [hdpB_toNat 8 s0 102 (by decide) (by omega) le_rfl (by omega)]; unfold MEMORY_BYTES; omega)
            (by rw [hdpB_toNat 8 s0 102 (by decide) (by omega) le_rfl (by omega)]; omega)
        have hstC0 := symRun_reloc uwmSymSbC0 uwmIndepSbC0 (by simpa [uwmSbC0] using CodeAt.sub hcode 219 6 (by decide)) u6 hu6pc hoblC0
        set u7 := uwmSymSbC0.res.st.toState u6 _ with hu7
        have hregC0 : RegsPreserved [.x13, .x16, .x17] u6 u7 := SymState.regsPreserved (by decide) u6 _
        have hmemC0 : ∀ a, u7.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil uwmMemSbC0, hmemCPre]
        have hu6_14 : u6.getReg .x14 = BitVec.ofNat 64 (dpCnt 53 51 11 0 (475 - s0)) := by
          rw [hregCPre .x14 (by decide), hu5_regs, hregB0 .x14 (by decide), hu3_14]
        have hu7_16 : u7.getReg .x16 = BitVec.ofNat 64 (cnt2 % 2 ^ 64) := by
          simp only [hu7, SymState.toState_getReg, uwmSymSbC0.res, RegFile.get, E.eval, BinOp.eval,
            hu6_26, hu6_14, BitVec.add_zero, hmemCPre, hdp_l2, hl2_mul, hmul2.1]
        have hu7_17 : u7.getReg .x17 = BitVec.ofNat 64 (cnt2 / 2 ^ 64) := by
          simp only [hu7, SymState.toState_getReg, uwmSymSbC0.res, RegFile.get, E.eval, BinOp.eval,
            hu6_26, hu6_14, BitVec.add_zero, hmemCPre, hdp_l2, hl2_mul, hmul2.2.1]
        have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 *
            (if (BitVec.ofNat 64 (r2 / 2 ^ 64)).ult (BitVec.ofNat 64 (cnt2 / 2 ^ 64)) then 249 else 225)) := by
          simp only [hu7, SymState.toState_pc, uwmSymSbC0.res, E.eval, BinOp.eval, CmpOp.eval,
            hu6_26, hu6_14, hu6_12, BitVec.add_zero, hmemCPre, hdp_l2, hl2_mul, hmul2.2.1]
          split_ifs <;> exact bv_reloc_off base _ _ _ rfl
        obtain ⟨u8, scC, hscC, hstCC, hu8pc, hu8_regs, hu8_mem⟩ :=
          u128_branch3_spec (base := base) (rLo := .x16) (rHi := .x17) (idxB0 := 224) (idxHit := 249) (idxFall := 227)
            uwmSymSbCc1 uwmIndepSbCc1 uwmMemSbCc1 uwmSymSbCc2 uwmIndepSbCc2 uwmMemSbCc2
            (by simpa [uwmSbCc1] using CodeAt.sub hcode 225 1 (by decide))
            (by simpa [uwmSbCc2] using CodeAt.sub hcode 226 1 (by decide))
            (fun u => ⟨by simp [Result.obligs, uwmSymSbCc1.res, Oblig.all],
              by simp only [SymState.toState_pc, uwmSymSbCc1.res, E.eval, CmpOp.eval]
                 by_cases hc : (u.getReg .x12 != u.getReg .x17) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
              fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
            (fun u => ⟨by simp [Result.obligs, uwmSymSbCc2.res, Oblig.all],
              by simp only [SymState.toState_pc, uwmSymSbCc2.res, E.eval, CmpOp.eval]
                 by_cases hc : ((u.getReg .x11).ult (u.getReg .x16)) = true <;> simp only [hc, ↓reduceIte] <;> exact bv_reloc_off base _ _ _ rfl,
              fun r => SymState.regsPreserved (clob := []) (by decide) u _ r (by simp), rfl, rfl⟩)
            (by omega) hmul2.2.2 u7 hu7pc (by rw [hregC0 .x11 (by decide), hu6_11]) (by rw [hregC0 .x12 (by decide), hu6_12]) hu7_16 hu7_17
        have hreg_s8 : RegsPreserved uwmSbClob s u8 := fun r hr =>
          (hu8_regs r).trans ((hregC0.mono (by decide) r hr).trans (hreg_s6 r hr))
        have hmem_s8 : ∀ a, u8.getMem a = s.getMem a := fun a => by rw [hu8_mem, hmemC0]
        have hst_s8 : Steps image s (8 + stR2 + 5 + scA + 10 + scB + 6 + 6 + scC)
            (11 + cycR2 + 11 + scA + 19 + scB + 6 + 15 + scC) u8 :=
          Steps.of_eq (hst_s6.trans (hstC0.trans hstCC))
            (by rw [show uwmSymSbC0.res.steps = 6 from rfl]; omega)
            (by rw [show uwmSymSbC0.res.cycles = 15 from rfl]; omega)
        by_cases hlt2 : r2 < cnt2
        · have hhit : hit := by dsimp only [hit, cnt, cnt0, cnt1, cnt2, r2, r1]; unfold mitmCnt; omega
          rw [if_pos hlt2] at hu8pc
          have hstH2 := symRun_reloc uwmSymSbHit2 uwmIndepSbHit2 (by simpa [uwmSbHit2] using CodeAt.sub hcode 249 4 (by decide)) u8 hu8pc
            (by simp [Result.obligs, uwmSymSbHit2.res, Oblig.all])
          set t := uwmSymSbHit2.res.st.toState u8 _ with ht
          have hregH2 : RegsPreserved [.x10, .x11, .x12, .x24] u8 t := SymState.regsPreserved (by decide) u8 _
          have hrPos : 0 < dpAtMost 53 51 11 0 (475 - s0) := by
            by_contra h0; push Not at h0
            have h1 : dpAtMost 53 51 11 0 (475 - s0) = 0 := by omega
            have : cnt2 = 0 := by unfold cnt2 mitmCnt2; rw [h1, mul_zero]
            omega
          refine ⟨t, 8 + stR2 + 5 + scA + 10 + scB + 6 + 6 + scC + 4, 11 + cycR2 + 11 + scA + 19 + scB + 6 + 15 + scC + 4,
            by simp only [hhit, ↓reduceIte]; omega,
            Steps.of_eq (hst_s8.trans hstH2) (by rw [show uwmSymSbHit2.res.steps = 4 from rfl]) (by rw [show uwmSymSbHit2.res.cycles = 4 from rfl]),
            by simp only [hhit, ↓reduceIte, ht, SymState.toState_pc, uwmSymSbHit2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            fun _ => ⟨by simp only [hlt0, hlt1, ↓reduceIte, Nat.sub_self]; exact hrPos,
              by rw [hregH2 .x23 (by decide), hu8_regs, hregC0 .x23 (by decide), hregCPre .x23 (by decide), hu5_23],
              by simp only [hlt0, hlt1, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit2.res, RegFile.get, E.eval],
              by simp only [hlt0, hlt1, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit2.res, RegFile.get, E.eval,
                   BinOp.eval, hu8_regs, hregC0 .x11 (by decide), hu6_11, BitVec.add_zero],
              by simp only [hlt0, hlt1, ↓reduceIte, ht, SymState.toState_getReg, uwmSymSbHit2.res, RegFile.get, E.eval,
                   BinOp.eval, hu8_regs, hregC0 .x12 (by decide), hu6_12, BitVec.add_zero],
              by simp only [hlt0, hlt1, ↓reduceIte, Nat.sub_self, ht, SymState.toState_getReg, uwmSymSbHit2.res, RegFile.get,
                   E.eval, BinOp.eval, hu8_regs, hregC0 .x14 (by decide), hu6_14, BitVec.add_zero]; unfold dpAtMost; rfl⟩,
            fun h => absurd hhit h,
            hreg_s8.trans (hregH2.mono (by decide)) (fun _ h => h) (fun _ h => h),
            fun a => by rw [SymState.memEq_of_nil uwmMemSbHit2, hmem_s8]⟩
        · have hnhit : ¬ hit := by dsimp only [hit, cnt, cnt0, cnt1, cnt2, r2, r1]; unfold mitmCnt; omega
          rw [if_neg hlt2] at hu8pc
          have hr3_eq : r2 - cnt2 = r - cnt := by dsimp only [r2, r1, cnt, cnt0, cnt1, cnt2]; unfold mitmCnt; omega
          have hsub2 := u128_sub_eq (A := r2) (B := cnt2) (by omega) (by omega)
          rw [hr3_eq] at hsub2
          have hstCSub := symRun_reloc uwmSymSbCSub uwmIndepSbCSub (by simpa [uwmSbCSub] using CodeAt.sub hcode 227 4 (by decide)) u8 hu8pc
            (by simp [Result.obligs, uwmSymSbCSub.res, Oblig.all])
          set u9 := uwmSymSbCSub.res.st.toState u8 _ with hu9
          have hregCSub : RegsPreserved [.x11, .x12, .x29] u8 u9 := SymState.regsPreserved (by decide) u8 _
          exact doNext u9 (8 + stR2 + 5 + scA + 10 + scB + 6 + 6 + scC + 4) (11 + cycR2 + 11 + scA + 19 + scB + 6 + 15 + scC + 4)
            (by omega) (by omega) hnhit
            (Steps.of_eq (hst_s8.trans hstCSub) (by rw [show uwmSymSbCSub.res.steps = 4 from rfl]) (by rw [show uwmSymSbCSub.res.cycles = 4 from rfl]))
            (by simp only [hu9, SymState.toState_pc, uwmSymSbCSub.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
            (by rw [hregCSub .x23 (by decide), hu8_regs, hregC0 .x23 (by decide), hregCPre .x23 (by decide), hu5_23])
            (by rw [hregCSub .x5 (by decide), hu8_regs, hregC0 .x5 (by decide), hu6_5])
            (by rw [hregCSub .x6 (by decide), hu8_regs, hregC0 .x6 (by decide), hu6_6])
            (by rw [hregCSub .x7 (by decide), hu8_regs, hregC0 .x7 (by decide), hu6_7])
            (by rw [hregCSub .x28 (by decide), hu8_regs, hregC0 .x28 (by decide), hu6_28])
            (by rw [hregCSub .x25 (by decide), hu8_regs, hregC0 .x25 (by decide), hu6_25])
            (by rw [hregCSub .x26 (by decide), hu8_regs, hregC0 .x26 (by decide), hu6_26])
            (by rw [hregCSub .x27 (by decide), hu8_regs, hregC0 .x27 (by decide), hu6_27])
            (by simp only [hu9, SymState.toState_getReg, uwmSymSbCSub.res, RegFile.get, E.eval, BinOp.eval,
                  hu8_regs, hregC0 .x11 (by decide), hu6_11, hu7_16]; exact hsub2.1)
            (by simp only [hu9, SymState.toState_getReg, uwmSymSbCSub.res, RegFile.get, E.eval, BinOp.eval,
                  hu8_regs, hregC0 .x11 (by decide), hregC0 .x12 (by decide), hu6_11, hu6_12, hu7_16, hu7_17]; exact hsub2.2)
            (hreg_s8.trans (hregCSub.mono (by decide)) (fun _ h => h) (fun _ h => h))
            (fun a => by rw [SymState.memEq_of_nil uwmMemSbCSub, hmem_s8])

private theorem uwm_sb_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm) :
    ∀ (rem s0 r : Nat) (_hs0 : s0 + rem ≤ 475)
      (_hr : mitmPref 53 51 10 11 475 s0 + r < mitmPref 53 51 10 11 475 (s0 + rem + 1)) (s : MachineState),
      Dp0InMem s ADDR_DP0_B 11 53 475 →
      s.pc = base + BitVec.ofNat 64 (4 * 184) →
      s.getReg .x23 = BitVec.ofNat 64 s0 →
      s.getReg .x5  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * s0) →
      s.getReg .x6  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 51) →
      s.getReg .x7  = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 11 + 512 + 8 * (475 - s0)) →
      s.getReg .x28 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 10 + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 51) →
      s.getReg .x25 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 9  + 512 + 8 * (475 - s0)) - BitVec.ofNat 64 (8 * 102) →
      s.getReg .x26 = ADDR_DP0_B + BitVec.ofNat 64 (8192 * 8  + 512 + 8 * s0) - BitVec.ofNat 64 (8 * 102) →
      s.getReg .x27 = 55#64 →
      s.getReg .x11 = BitVec.ofNat 64 (r % 2 ^ 64) →
      s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
      let res := mitmFindS0 53 51 10 11 475 r s0
      let s0' := res.1
      let rem' := res.2
      let cnt0' := mitmCnt0 53 51 10 11 475 s0'
      let cnt1' := mitmCnt1 53 51 10 11 475 s0'
      let c0' := if rem' < cnt0' then 0 else if rem' - cnt0' < cnt1' then 1 else 2
      let rem'' := if rem' < cnt0' then rem' else if rem' - cnt0' < cnt1' then rem' - cnt0' else rem' - cnt0' - cnt1'
      let rCnt' := dpAtMost 53 51 11 (2 - c0') (475 - s0')
      ∃ t : MachineState, ∃ st cyc : Nat,
        st ≤ 55 * rem + 47 ∧ cyc ≤ 85 * rem + 77 ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 253) ∧
        s0' ≤ 475 ∧ rem' < mitmCnt 53 51 10 11 475 s0' ∧ rem'' < 2 ^ 128 ∧ 0 < rCnt' ∧
        t.getReg .x23 = BitVec.ofNat 64 s0' ∧
        t.getReg .x24 = BitVec.ofNat 64 c0' ∧
        t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
        t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
        t.getReg .x12 = BitVec.ofNat 64 rCnt' ∧
        RegsPreserved uwmSbClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hN2_128 : N_HTX 2 < 2 ^ 128 := by decide
  have htot2 : mitmPref 53 51 10 11 475 476 = N_HTX 2 := mitmPref_total 2
  have hmono : ∀ a b, a ≤ b → mitmPref 53 51 10 11 475 a ≤ mitmPref 53 51 10 11 475 b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (by rw [mitmPref_succ]; exact Nat.le_add_right _ _)
  intro rem
  induction rem with
  | zero =>
    intro s0 r hs0 hr s hdp hpc hx23 hx5 hx6 hx7 hx28 hx25 hx26 hx27 hx11 hx12
    rw [Nat.add_zero] at hr
    have hleN := hmono (s0 + 1) 476 (by omega)
    have hr128 : r < 2 ^ 128 := by omega
    have hhit : r < mitmCnt 53 51 10 11 475 s0 := by
      have hsucc := mitmPref_succ 53 51 10 11 475 s0; omega
    have hfind : mitmFindS0 53 51 10 11 475 r s0 = (s0, r) := by
      rw [mitmFindS0, if_pos (by omega), if_pos hhit]
    obtain ⟨t, st, cyc, hbd, hst, htpc, hHitOut, _, hreg, hmem⟩ :=
      uwm_sb_iter_spec hcode (by omega) hr128 s hdp hpc hx23 hx5 hx6 hx7 hx28 hx25 hx26 hx27 hx11 hx12
    rw [if_pos hhit] at hbd htpc
    obtain ⟨hrPos, ht23, ht24, ht10, ht11, ht12⟩ := hHitOut hhit
    exact ⟨t, st, cyc, by omega, by omega, hst, htpc,
      by simp only [hfind]; omega, by simpa only [hfind] using hhit,
      by simp only [hfind]; split_ifs <;> omega,
      by simpa only [hfind] using hrPos,
      by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
      by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
      by simpa only [hfind] using ht12, hreg, hmem⟩
  | succ rem ih =>
    intro s0 r hs0 hr s hdp hpc hx23 hx5 hx6 hx7 hx28 hx25 hx26 hx27 hx11 hx12
    have hleN := hmono (s0 + (rem + 1) + 1) 476 (by omega)
    have hr128 : r < 2 ^ 128 := by omega
    obtain ⟨u, st1, cyc1, hbd1, hst1, hupc, hHitOut, hNextOut, hreg1, hmem1⟩ :=
      uwm_sb_iter_spec hcode (by omega) hr128 s hdp hpc hx23 hx5 hx6 hx7 hx28 hx25 hx26 hx27 hx11 hx12
    by_cases hhit : r < mitmCnt 53 51 10 11 475 s0
    · rw [if_pos hhit] at hbd1 hupc
      have hfind : mitmFindS0 53 51 10 11 475 r s0 = (s0, r) := by
        rw [mitmFindS0, if_pos (by omega), if_pos hhit]
      obtain ⟨hrPos, ht23, ht24, ht10, ht11, ht12⟩ := hHitOut hhit
      exact ⟨u, st1, cyc1, by omega, by omega, hst1, hupc,
        by simp only [hfind]; omega, by simpa only [hfind] using hhit,
        by simp only [hfind]; split_ifs <;> omega,
        by simpa only [hfind] using hrPos,
        by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12, hreg1, hmem1⟩
    · rw [if_neg hhit] at hbd1 hupc
      have hfind : mitmFindS0 53 51 10 11 475 r s0 =
          mitmFindS0 53 51 10 11 475 (r - mitmCnt 53 51 10 11 475 s0) (s0 + 1) := by
        rw [mitmFindS0, if_pos (by omega), if_neg hhit]
      obtain ⟨hu23, hu5, hu6, hu7, hu28, hu25, hu26, hu27, hu11, hu12⟩ := hNextOut hhit (by omega)
      have hdpU : Dp0InMem u ADDR_DP0_B 11 53 475 := fun k hk =>
        ⟨fun j hj => by rw [hmem1]; exact (hdp k hk).1 j hj,
         fun sv hsv => by rw [hmem1]; exact (hdp k hk).2 sv hsv⟩
      have hr2 : mitmPref 53 51 10 11 475 (s0 + 1) + (r - mitmCnt 53 51 10 11 475 s0) <
          mitmPref 53 51 10 11 475 (s0 + 1 + rem + 1) := by
        rw [mitmPref_succ, show s0 + 1 + rem + 1 = s0 + (rem + 1) + 1 by omega]; omega
      obtain ⟨t, stT, cycT, hstT_le, hcycT_le, hstT, htpc, hs0', hrem', hrem128, hrPos',
              ht23, ht24, ht10, ht11, ht12, hregT, hmemT⟩ :=
        ih (s0 + 1) (r - mitmCnt 53 51 10 11 475 s0) (by omega) hr2 u hdpU hupc
          hu23 hu5 hu6 hu7 hu28 hu25 hu26 hu27 hu11 hu12
      exact ⟨t, st1 + stT, cyc1 + cycT, by omega, by omega, hst1.trans hstT, htpc,
        by simpa only [hfind] using hs0', by simpa only [hfind] using hrem',
        by simpa only [hfind] using hrem128, by simpa only [hfind] using hrPos',
        by simpa only [hfind] using ht23, by simpa only [hfind] using ht24,
        by simpa only [hfind] using ht10, by simpa only [hfind] using ht11,
        by simpa only [hfind] using ht12,
        hreg1.trans hregT (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemT, hmem1]⟩

/-- Complete Shape-B split search (`[84..252]`): 4-way midpoint jump + ≤118 linear iterations,
    running in `≤ 6,620` steps / `≤ 10,200` cycles with zero memory writes. -/
theorem uwm_sb_full_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_unrank_wots_mitm)
    {rk : Nat} (hrk : rk < N_HTX 2)
    (s : MachineState) (hdp : Dp0InMem s ADDR_DP0_B 11 53 475)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 84))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    let res := mitmFindS0 53 51 10 11 475 rk 0
    let s0' := res.1
    let rem' := res.2
    let cnt0' := mitmCnt0 53 51 10 11 475 s0'
    let cnt1' := mitmCnt1 53 51 10 11 475 s0'
    let c0' := if rem' < cnt0' then 0 else if rem' - cnt0' < cnt1' then 1 else 2
    let rem'' := if rem' < cnt0' then rem' else if rem' - cnt0' < cnt1' then rem' - cnt0' else rem' - cnt0' - cnt1'
    let rCnt' := dpAtMost 53 51 11 (2 - c0') (475 - s0')
    ∃ t : MachineState, ∃ st cyc : Nat,
      st ≤ 6620 ∧ cyc ≤ 10200 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 253) ∧
      s0' ≤ 475 ∧ rem' < mitmCnt 53 51 10 11 475 s0' ∧ rem'' < 2 ^ 128 ∧ 0 < rCnt' ∧
      t.getReg .x23 = BitVec.ofNat 64 s0' ∧
      t.getReg .x24 = BitVec.ofNat 64 c0' ∧
      t.getReg .x10 = BitVec.ofNat 64 (rem'' % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (rem'' / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 rCnt' ∧
      RegsPreserved uwmSbClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, stJ, hstJ_le, hstJ, hupc, hlo, hhi, hle, hu23, hu11, hu12,
          hu5, hu6, hu7, hu28, hu25, hu26, hu27, hregJ, hmemJ⟩ :=
    uwm_sb_jump_spec hcode hrk s hpc hx11 hx12
  set s0Init := if rk < SB_P238 then (if rk < SB_P119 then 0 else 119) else (if rk < SB_P357 then 238 else 357)
  set rInit := rk - mitmPref 53 51 10 11 475 s0Init
  have hdpU : Dp0InMem u ADDR_DP0_B 11 53 475 := fun k hk =>
    ⟨fun j hj => by rw [hmemJ]; exact (hdp k hk).1 j hj,
     fun sv hsv => by rw [hmemJ]; exact (hdp k hk).2 sv hsv⟩
  obtain ⟨t, stL, cycL, hstL_le, hcycL_le, hstL, htpc, hs0', hrem', hrem128, hrPos',
          ht23, ht24, ht10, ht11, ht12, hregL, hmemL⟩ :=
    uwm_sb_loop_spec hcode 118 s0Init rInit hle
      (by rw [show s0Init + 118 + 1 = s0Init + 119 by omega, Nat.add_sub_of_le hlo]; exact hhi)
      u hdpU hupc hu23 hu5 hu6 hu7 hu28 hu25 hu26 hu27 hu11 hu12
  -- Show `mitmFindS0 53 51 10 11 475 rInit s0Init = mitmFindS0 53 51 10 11 475 rk 0`
  have hfindEq : mitmFindS0 53 51 10 11 475 rInit s0Init = mitmFindS0 53 51 10 11 475 rk 0 := by
    have hsp := mitmFindS0_of_bracket 53 51 10 11 475
    have hL : ∀ k, k ≤ s0Init → mitmPref 53 51 10 11 475 k ≤ rk →
        mitmFindS0 53 51 10 11 475 (rk - mitmPref 53 51 10 11 475 k) k =
        mitmFindS0 53 51 10 11 475 rk 0 := by
      intro k; induction k with
      | zero => intro _ _; simp [mitmPref]
      | succ k ih =>
        intro hk hleK
        have hpref := mitmPref_succ 53 51 10 11 475 k
        have hstep : mitmFindS0 53 51 10 11 475 (rk - mitmPref 53 51 10 11 475 k) k =
            mitmFindS0 53 51 10 11 475 (rk - mitmPref 53 51 10 11 475 (k + 1)) (k + 1) := by
          rw [mitmFindS0, if_pos (by omega), if_neg (by omega),
            show rk - mitmPref 53 51 10 11 475 k - mitmCnt 53 51 10 11 475 k =
              rk - mitmPref 53 51 10 11 475 (k + 1) by omega]
        rw [← hstep, ih (by omega) (by omega)]
    exact hL s0Init le_rfl hlo
  rw [hfindEq] at hs0' hrem' hrem128 hrPos' ht23 ht24 ht10 ht11 ht12
  exact ⟨t, stJ + stL, stJ + cycL, by omega, by omega, hstJ.trans hstL, htpc,
    hs0', hrem', hrem128, hrPos', ht23, ht24, ht10, ht11, ht12,
    hregJ.trans hregL (fun _ h => h) (fun _ h => h),
    fun a => by rw [hmemL, hmemJ]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsSb
