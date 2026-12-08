import ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

/-!
# `M167_2832` W19 `CODE_build_cum_a` Stub & RODATA MITM Checkpoint Table Proof (`VfCumAProof.lean`)

In Wave 19 (`WOTS_C = 2`), `CODE_build_cum_a` is an immediate 1-cycle `ret`, and the
`C = 2` MITM prefix-sum checkpoints live in RODATA:
- `CKPT_A` at `DATA_BASE + 0x5e0` (`16` 128-bit entries, step `26`):
  `mitmPref 43 41 11 11 404 (26 * k)` for `k < 16`
- `CKPT_B` at `DATA_BASE + 0x9a8` (`8` 128-bit entries, step `66`):
  `mitmPref 65 63 10 10 527 (66 * k)` for `k < 8`
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. 1-Cycle `build_cum_a` Specification -/

theorem buildCumA_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_build_cum_a)
    (s : MachineState) (hpc : s.pc = base) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hret := Steps.of_ret hcode 0 rfl s (by simpa using hpc)
  simpa using hret

/-! ### 2. `mitmPref` Monotonicity & 128-Bit Bounds -/

theorem mitmPref_mono (w b l0 l1 V : Nat) {a c : Nat} (h : a ≤ c) :
    mitmPref w b l0 l1 V a ≤ mitmPref w b l0 l1 V c := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact le_trans ih (by change _ ≤ mitmPref w b l0 l1 V _ + _; exact Nat.le_add_right _ _)

theorem mitmPref_A_405 : mitmPref 43 41 11 11 404 405 = N_HTX 0 :=
  mitmPref_total 0

theorem mitmPref_B_528 : mitmPref 65 63 10 10 527 528 = N_HTX 2 :=
  mitmPref_total 2

theorem mitmPref_lt_2p128_A (n : Nat) (hn : n ≤ 405) :
    mitmPref 43 41 11 11 404 n < 2 ^ 128 := by
  have h1 := mitmPref_mono 43 41 11 11 404 hn
  rw [mitmPref_A_405] at h1
  have h2 : N_HTX 0 < 2 ^ 128 := by decide
  omega

theorem mitmPref_lt_2p128_B (n : Nat) (hn : n ≤ 528) :
    mitmPref 65 63 10 10 527 n < 2 ^ 128 := by
  have h1 := mitmPref_mono 65 63 10 10 527 hn
  rw [mitmPref_B_528] at h1
  have h2 : N_HTX 2 < 2 ^ 128 := by decide
  omega

/-! ### 3. Fast `dp0` Recurrence & Kernel Verification of RODATA Checkpoints -/

private def convSpec (w : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0

private theorem convSpec_zero (w : Nat) (f : Nat → Nat) :
    convSpec w f 0 = if w = 0 then 0 else f 0 := by
  unfold convSpec
  cases w with
  | zero => simp
  | succ w' =>
    rw [Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range w', if k + 1 ≤ 0 then f (0 - (k + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    simp [hrest]

private theorem convSpec_succ (w : Nat) (f : Nat → Nat) (s : Nat) :
    convSpec w f (s + 1) =
      if w = 0 then 0
      else if w ≤ s + 1 then convSpec w f s + f (s + 1) - f (s + 1 - w)
      else convSpec w f s + f (s + 1) := by
  cases w with
  | zero => simp [convSpec]
  | succ w' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hshift : convSpec (w' + 1) f (s + 1) =
        f (s + 1) + ∑ k ∈ Finset.range w', if k ≤ s then f (s - k) else 0 := by
      unfold convSpec; rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_sub_add_right]
      have hiff : ∀ k, (k + 1 ≤ s + 1) ↔ (k ≤ s) := fun _ => by omega
      simp only [hiff]; ring
    have hprev : convSpec (w' + 1) f s =
        (∑ k ∈ Finset.range w', if k ≤ s then f (s - k) else 0) +
          (if w' ≤ s then f (s - w') else 0) := by
      unfold convSpec; rw [Finset.sum_range_succ]
    by_cases hle : w' + 1 ≤ s + 1
    · have hw' : w' ≤ s := by omega
      simp only [hle, ↓reduceIte]
      rw [if_pos hw'] at hprev
      rw [show s + 1 - (w' + 1) = s - w' by omega]; omega
    · have hw' : ¬ (w' ≤ s) := by omega
      simp only [hle, ↓reduceIte]
      rw [if_neg hw', Nat.add_zero] at hprev; omega

private def convWinGo : Nat → Nat → List Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => acc.reverse
  | rem + 1, pref, front, back, lag, acc =>
    let a := front.headD 0
    if lag > 0 then
      let p' := pref + a
      convWinGo rem p' front.tail back (lag - 1) (p' :: acc)
    else
      let p' := pref + a - back.headD 0
      convWinGo rem p' front.tail back.tail 0 (p' :: acc)

private def convWin (w maxS : Nat) (cur : List Nat) : List Nat :=
  convWinGo (maxS + 1) 0 cur cur w []

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  cases h : l.drop k with
  | nil =>
    have hle : l.length ≤ k := List.drop_eq_nil_iff.mp h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  | cons a rest =>
    have hlt : k < l.length := by
      by_contra hge; exact List.cons_ne_nil a rest (h.symm.trans (List.drop_eq_nil_iff.mpr (by omega)))
    have ha : l[k] = a := by
      have := congrArg List.head? h
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      exact Option.some.inj this
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, ha]

private theorem convWinGo_spec (w : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s, cur.getD s 0 = f s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = convSpec w f i) →
      ∀ (pref : Nat),
      (if k = 0 then pref = 0 else pref = convSpec w f (k - 1)) →
      let res := convWinGo rem pref (cur.drop k) (cur.drop (k - w)) (w - k) acc
      res.length = k + rem ∧ ∀ i < k + rem, res.getD i 0 = convSpec w f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc pref _
    simp only [convWinGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc pref hpref
    simp only [convWinGo, headD_drop, List.tail_drop, hcur]
    have hstep_val :
        (if w - k > 0 then pref + f k else pref + f k - f (k - w)) = convSpec w f k := by
      cases k with
      | zero =>
        simp only [↓reduceIte] at hpref
        have hpos : w - 0 > 0 := by omega
        simp only [hpos, ↓reduceIte, hpref, Nat.zero_add, convSpec_zero, show w ≠ 0 by omega]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpref
        rw [hpref, convSpec_succ w f k']
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : k' + 1 < w
        · simp [show w - (k' + 1) > 0 by omega, show ¬ (w ≤ k' + 1) by omega]
        · simp [show w ≤ k' + 1 by omega]
    have hacc' : ∀ (v : Nat), v = convSpec w f k →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 = convSpec w f i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq; simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : w - k > 0
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w) = cur.drop (k + 1 - w) := by
        rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega]
      rw [hback, show w - k - 1 = w - (k + 1) by omega]
      have hres := ih (k + 1) ((pref + f k) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k) (by simp [hstep_val])
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      rw [show k - w + 1 = k + 1 - w by omega]
      have hres := ih (k + 1) ((pref + f k - f (k - w)) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k - f (k - w)) (by simp [hstep_val])
      rw [show w - (k + 1) = 0 by omega] at hres
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem convWin_spec (w maxS : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s ≤ maxS, cur.getD s 0 = f s) (hcur0 : ∀ s > maxS, cur.getD s 0 = 0) :
    (convWin w maxS cur).length = maxS + 1 ∧
      ∀ s ≤ maxS, (convWin w maxS cur).getD s 0 = convSpec w f s := by
  let g : Nat → Nat := fun s => if s ≤ maxS then f s else 0
  have hg : ∀ s, cur.getD s 0 = g s := by
    intro s; by_cases hs : s ≤ maxS
    · simp only [g, hs, ↓reduceIte]; exact hcur s hs
    · simp only [g, hs, ↓reduceIte]; exact hcur0 s (by omega)
  have hgo := convWinGo_spec w hw cur g hg (maxS + 1) 0 [] rfl (by intro i hi; cases hi) 0 rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [convWin, hgo.2 s (by omega)]
  apply Finset.sum_congr rfl; intro d _
  by_cases hd : d ≤ s
  · simp [hd, g, show s - d ≤ maxS by omega]
  · simp [hd]

private def dp0RowStep (w b V : Nat) (r : List Nat) : List Nat :=
  List.zipWith (· - ·) (convWin w V r) (List.replicate b 0 ++ r)

private def dp0Row (w b V : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate V 0
  | k + 1 => dp0RowStep w b V (dp0Row w b V k)

private theorem dp0Row_spec (w b V : Nat) (hw : 0 < w) (hb : b < w) : ∀ k,
    (dp0Row w b V k).length = V + 1 ∧
      ∀ s ≤ V, (dp0Row w b V k).getD s 0 = dpCnt w b k 0 s := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [dp0Row], fun s hs => ?_⟩
    cases s with
    | zero => simp [dp0Row, dpCnt]
    | succ s' =>
      simp [dp0Row, dpCnt, List.getD_eq_getElem?_getD, show s' + 1 < V + 1 by omega]
  | succ k ih =>
    obtain ⟨hlen, hget⟩ := ih
    set r := dp0Row w b V k
    have hc := convWin_spec w V hw r (dpCnt w b k 0) hget
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hshLen : (List.replicate b 0 ++ r).length = b + (V + 1) := by simp [hlen]
    refine ⟨by change (List.zipWith (· - ·) (convWin w V r) (List.replicate b 0 ++ r)).length = V + 1; rw [List.length_zipWith, hc.1, hshLen]; omega,
      fun s hs => ?_⟩
    simp only [dp0Row, dp0RowStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem (by rw [hc.1]; omega),
      List.getElem?_eq_getElem (by rw [hshLen]; omega)]
    simp only [Option.map_some, Option.getD_some]
    have hlen_c : s < (convWin w V r).length := by rw [hc.1]; omega
    have h1 : (convWin w V r)[s]'hlen_c = convSpec w (dpCnt w b k 0) s := by
      have := hc.2 s hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_c] at this; exact this
    have h2 : (List.replicate b 0 ++ r)[s]'(by rw [hshLen]; omega) =
        if b ≤ s then dpCnt w b k 0 (s - b) else 0 := by
      by_cases hbs : b ≤ s
      · rw [if_pos hbs, List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        have := hget (s - b) (by omega)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : s - b < r.length)] using this
      · rw [if_neg hbs, List.getElem_append_left (by simp; omega), List.getElem_replicate]
    rw [h1, h2]
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    have hsplit : dpCnt w b (k + 1) 0 s + (if b ≤ s then dpCnt w b k 0 (s - b) else 0) =
        convSpec w (dpCnt w b k 0) s := by
      simp only [dpCnt, convSpec, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest : (∑ d ∈ (Finset.range w).erase b,
          if d ≤ s then (if d = b then 0 else dpCnt w b k 0 (s - d)) else 0) =
          ∑ d ∈ (Finset.range w).erase b, if d ≤ s then dpCnt w b k 0 (s - d) else 0 :=
        Finset.sum_congr rfl fun d hd => by rw [if_neg (Finset.ne_of_mem_erase hd)]
      rw [hrest]; split_ifs <;> omega
    omega

private def mitmCntFast (b l0 V : Nat) (r0 r1 r2 : List Nat) (s0 : Nat) : Nat :=
  let s1 := V - s0
  let c1 := l0
  let c2 := l0 * (l0 - 1) / 2
  let L0 := r0.getD s0 0
  let L1 := if b ≤ s0 then c1 * r1.getD (s0 - b) 0 else 0
  let L2 := if 2 * b ≤ s0 then c2 * r2.getD (s0 - 2 * b) 0 else 0
  let R0 := r0.getD s1 0
  let R1 := R0 + if b ≤ s1 then c1 * r1.getD (s1 - b) 0 else 0
  let R2 := R1 + if 2 * b ≤ s1 then c2 * r2.getD (s1 - 2 * b) 0 else 0
  L0 * R2 + L1 * R1 + L2 * R0

private theorem mitmCntFast_eq (w b l0 V : Nat) (hw : 0 < w) (hb : b < w)
    (s0 : Nat) (hs0 : s0 ≤ V) :
    mitmCntFast b l0 V (dp0Row w b V l0) (dp0Row w b V (l0 - 1)) (dp0Row w b V (l0 - 2)) s0 =
      mitmCnt w b l0 l0 V s0 := by
  have h0 := (dp0Row_spec w b V hw hb l0).2
  have h1 := (dp0Row_spec w b V hw hb (l0 - 1)).2
  have h2 := (dp0Row_spec w b V hw hb (l0 - 2)).2
  have hL0 : (dp0Row w b V l0).getD s0 0 = dpCnt w b l0 0 s0 := h0 s0 hs0
  have hR0 : (dp0Row w b V l0).getD (V - s0) 0 = dpCnt w b l0 0 (V - s0) := h0 (V - s0) (by omega)
  have hL1 : (if b ≤ s0 then l0 * (dp0Row w b V (l0 - 1)).getD (s0 - b) 0 else 0) =
      dpCnt w b l0 1 s0 := by
    rw [dpCnt_one_eq w b hb l0 s0]
    split_ifs with hbs
    · rw [h1 (s0 - b) (by omega)]
    · rfl
  have hR1 : (if b ≤ V - s0 then l0 * (dp0Row w b V (l0 - 1)).getD (V - s0 - b) 0 else 0) =
      dpCnt w b l0 1 (V - s0) := by
    rw [dpCnt_one_eq w b hb l0 (V - s0)]
    split_ifs with hbs
    · rw [h1 (V - s0 - b) (by omega)]
    · rfl
  have hL2 : (if 2 * b ≤ s0 then l0 * (l0 - 1) / 2 * (dp0Row w b V (l0 - 2)).getD (s0 - 2 * b) 0 else 0) =
      dpCnt w b l0 2 s0 := by
    rw [dpCnt_two_eq_mul_zero w b hb l0 s0]
    split_ifs with hbs
    · rw [h2 (s0 - 2 * b) (by omega)]
    · rfl
  have hR2 : (if 2 * b ≤ V - s0 then l0 * (l0 - 1) / 2 * (dp0Row w b V (l0 - 2)).getD (V - s0 - 2 * b) 0 else 0) =
      dpCnt w b l0 2 (V - s0) := by
    rw [dpCnt_two_eq_mul_zero w b hb l0 (V - s0)]
    split_ifs with hbs
    · rw [h2 (V - s0 - 2 * b) (by omega)]
    · rfl
  unfold mitmCntFast mitmCnt mitmCnt0 mitmCnt1 mitmCnt2 dpAtMost
  simp only [hL0, hR0, hL1, hR1, hL2, hR2]

private def mitmPrefListGo (f : Nat → Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, cur, acc => (cur :: acc).reverse
  | rem + 1, s0, cur, acc => mitmPrefListGo f rem (s0 + 1) (cur + f s0) (cur :: acc)

private def mitmPrefList (w b l0 V : Nat) : List Nat :=
  let r0 := dp0Row w b V l0
  let r1 := dp0Row w b V (l0 - 1)
  let r2 := dp0Row w b V (l0 - 2)
  mitmPrefListGo (mitmCntFast b l0 V r0 r1 r2) (V + 1) 0 0 []

private theorem mitmPrefListGo_spec (f : Nat → Nat) (P : Nat → Nat)
    (hP : ∀ i, P (i + 1) = P i + f i) :
    ∀ rem s0 acc, acc.length = s0 →
      (∀ i < s0, acc.reverse.getD i 0 = P i) →
      let res := mitmPrefListGo f rem s0 (P s0) acc
      res.length = s0 + rem + 1 ∧ ∀ i ≤ s0 + rem, res.getD i 0 = P i := by
  intro rem
  induction rem with
  | zero =>
    intro s0 acc hlen hacc
    simp only [mitmPrefListGo, List.length_reverse, List.length_cons, hlen, Nat.add_zero]
    refine ⟨trivial, fun i hi => ?_⟩
    rw [List.reverse_cons]
    by_cases hlt : i < s0
    · have hlenr : acc.reverse.length = s0 := by simp [hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
      simpa [List.getD_eq_getElem?_getD] using hacc i hlt
    · have heq : i = s0 := by omega
      have hlenr : acc.reverse.length = s0 := by simp [hlen]
      subst heq; simp [List.getD_eq_getElem?_getD, hlenr]
  | succ rem ih =>
    intro s0 acc hlen hacc
    simp only [mitmPrefListGo]
    rw [← hP s0]
    have hacc' : ∀ i < s0 + 1, (P s0 :: acc).reverse.getD i 0 = P i := by
      intro i hi; rw [List.reverse_cons]
      by_cases hlt : i < s0
      · have hlenr : acc.reverse.length = s0 := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = s0 := by omega
        have hlenr : acc.reverse.length = s0 := by simp [hlen]
        subst heq; simp [List.getD_eq_getElem?_getD, hlenr]
    have hres := ih (s0 + 1) (P s0 :: acc) (by simp [hlen]) hacc'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem mitmPrefList_getD (w b l0 V : Nat) (hw : 0 < w) (hb : b < w)
    (n : Nat) (hn : n ≤ V + 1) :
    (mitmPrefList w b l0 V).getD n 0 = mitmPref w b l0 l0 V n := by
  set r0 := dp0Row w b V l0
  set r1 := dp0Row w b V (l0 - 1)
  set r2 := dp0Row w b V (l0 - 2)
  let f := mitmCntFast b l0 V r0 r1 r2
  let P : Nat → Nat := fun i =>
    if i ≤ V + 1 then mitmPref w b l0 l0 V i else mitmPref w b l0 l0 V (V + 1) +
      ∑ j ∈ Finset.Ico (V + 1) i, f j
  have hP0 : P 0 = 0 := by simp [P, mitmPref]
  have hP : ∀ i, P (i + 1) = P i + f i := by
    intro i
    by_cases hi : i ≤ V
    · simp only [P, show i + 1 ≤ V + 1 by omega, show i ≤ V + 1 by omega, ↓reduceIte]
      dsimp only [f, r0, r1, r2]; rw [mitmPref, mitmCntFast_eq w b l0 V hw hb i hi]
    · simp only [P, show ¬ (i + 1 ≤ V + 1) by omega, ↓reduceIte]
      by_cases heq : i = V + 1
      · subst heq; simp [Finset.sum_Ico_succ_top (by omega : V + 1 ≤ V + 1)]
      · simp only [show ¬ (i ≤ V + 1) by omega, ↓reduceIte]
        rw [Finset.sum_Ico_succ_top (by omega : V + 1 ≤ i)]; omega
  have hgo := mitmPrefListGo_spec f P hP (V + 1) 0 [] rfl (fun i hi => by omega)
  rw [hP0] at hgo
  have hget := hgo.2 n (by omega)
  simp only [P, hn, ↓reduceIte] at hget
  exact hget

/-- 128-bit unsigned integer stored at `DATA_BASE + off + 16 * k` in RODATA. -/
def rodataU128 (wordOff k : Nat) : Nat :=
  (rodataWord (wordOff + 2 * k)).toNat + 2 ^ 64 * (rodataWord (wordOff + 2 * k + 1)).toNat

private theorem ckptA_fast_check :
    let prefs := mitmPrefList 43 41 11 404
    (List.range 16).all (fun k => rodataU128 188 k == prefs.getD (26 * k) 0) = true := by
  decide +kernel

private theorem ckptB_fast_check :
    let prefs := mitmPrefList 65 63 10 527
    (List.range 8).all (fun k => rodataU128 309 k == prefs.getD (66 * k) 0) = true := by
  decide +kernel

theorem ckptA_rodata (k : Nat) (hk : k < 16) :
    rodataU128 188 k = mitmPref 43 41 11 11 404 (26 * k) := by
  have hall := List.all_eq_true.mp ckptA_fast_check k (List.mem_range.mpr hk)
  rw [beq_iff_eq] at hall
  exact hall.trans (mitmPrefList_getD 43 41 11 404 (by decide) (by decide) (26 * k) (by omega))

theorem ckptB_rodata (k : Nat) (hk : k < 8) :
    rodataU128 309 k = mitmPref 65 63 10 10 527 (66 * k) := by
  have hall := List.all_eq_true.mp ckptB_fast_check k (List.mem_range.mpr hk)
  rw [beq_iff_eq] at hall
  exact hall.trans (mitmPrefList_getD 65 63 10 527 (by decide) (by decide) (66 * k) (by omega))

theorem RodataAt.getCkptA {s : MachineState} (hro : RodataAt s) (k : Nat) (hk : k < 16) :
    s.getMem (DATA_BASE + 0x5e0#64 + BitVec.ofNat 64 (16 * k)) =
      BitVec.ofNat 64 (mitmPref 43 41 11 11 404 (26 * k) % 2 ^ 64) ∧
    s.getMem (DATA_BASE + 0x5e0#64 + BitVec.ofNat 64 (16 * k) + 8#64) =
      BitVec.ofNat 64 (mitmPref 43 41 11 11 404 (26 * k) / 2 ^ 64) := by
  have hval := ckptA_rodata k hk
  unfold rodataU128 at hval
  have hloLt := (rodataWord (188 + 2 * k)).isLt
  have hhiLt := (rodataWord (188 + 2 * k + 1)).isLt
  have hmod : mitmPref 43 41 11 11 404 (26 * k) % 2 ^ 64 = (rodataWord (188 + 2 * k)).toNat := by
    rw [← hval]; omega
  have hdiv : mitmPref 43 41 11 11 404 (26 * k) / 2 ^ 64 = (rodataWord (188 + 2 * k + 1)).toNat := by
    rw [← hval]; omega
  have ha0 : DATA_BASE + 0x5e0#64 + BitVec.ofNat 64 (16 * k) =
      DATA_BASE + BitVec.ofNat 64 (8 * (188 + 2 * k)) := by
    rw [add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have ha1 : DATA_BASE + 0x5e0#64 + BitVec.ofNat 64 (16 * k) + 8#64 =
      DATA_BASE + BitVec.ofNat 64 (8 * (188 + 2 * k + 1)) := by
    rw [ha0, add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  exact ⟨by rw [ha0, hro.getMem_word _ (by omega), hmod, BitVec.ofNat_toNat, BitVec.setWidth_eq],
         by rw [ha1, hro.getMem_word _ (by omega), hdiv, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

theorem RodataAt.getCkptB {s : MachineState} (hro : RodataAt s) (k : Nat) (hk : k < 8) :
    s.getMem (DATA_BASE + 0x9a8#64 + BitVec.ofNat 64 (16 * k)) =
      BitVec.ofNat 64 (mitmPref 65 63 10 10 527 (66 * k) % 2 ^ 64) ∧
    s.getMem (DATA_BASE + 0x9a8#64 + BitVec.ofNat 64 (16 * k) + 8#64) =
      BitVec.ofNat 64 (mitmPref 65 63 10 10 527 (66 * k) / 2 ^ 64) := by
  have hval := ckptB_rodata k hk
  unfold rodataU128 at hval
  have hloLt := (rodataWord (309 + 2 * k)).isLt
  have hhiLt := (rodataWord (309 + 2 * k + 1)).isLt
  have hmod : mitmPref 65 63 10 10 527 (66 * k) % 2 ^ 64 = (rodataWord (309 + 2 * k)).toNat := by
    rw [← hval]; omega
  have hdiv : mitmPref 65 63 10 10 527 (66 * k) / 2 ^ 64 = (rodataWord (309 + 2 * k + 1)).toNat := by
    rw [← hval]; omega
  have ha0 : DATA_BASE + 0x9a8#64 + BitVec.ofNat 64 (16 * k) =
      DATA_BASE + BitVec.ofNat 64 (8 * (309 + 2 * k)) := by
    rw [add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have ha1 : DATA_BASE + 0x9a8#64 + BitVec.ofNat 64 (16 * k) + 8#64 =
      DATA_BASE + BitVec.ofNat 64 (8 * (309 + 2 * k + 1)) := by
    rw [ha0, add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  exact ⟨by rw [ha0, hro.getMem_word _ (by omega), hmod, BitVec.ofNat_toNat, BitVec.setWidth_eq],
         by rw [ha1, hro.getMem_word _ (by omega), hdiv, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
