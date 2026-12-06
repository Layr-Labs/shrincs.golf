import ShrincsGolfCandidate.F5_2871.Digits

/-!
# F5_2871 meet-in-the-middle WOTS+C unranker for all four HT layers (`UnrankL.lean`)

n2852 port (ercument 2,854 parameters: L2 (21, 53, 470), L3 (20, 69, 526)): generic as written; adds
`cnt_succ_le_pow` / `cnt_le_pow_pred` because `53 ^ 11 ≥ 2 ^ 63`. n2850: the layer restriction `2 ≤ l.val` is
dropped (layers 0·1 decode by rank too; `43 ^ 11 < 2 ^ 64`).
-/

namespace ShrincsGolfCandidate.F5_2871.UnrankL

open BigOperators
open ShrincsGolfCandidate.F5_2871.Digits

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-! ### Frozen Definitions -/

/-- `cnt w k s = #{e ∈ [0,w)^k | Σ e = s}`. -/
def cnt (w : Nat) : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | k + 1, s => ∑ d ∈ Finset.range w, if d ≤ s then cnt w k (s - d) else 0

/-- First digit scan of a lexicographic half: least `d` with `r < cnt w k (s - d)` after subtracting earlier blocks.
    Returns `(d, r')`. Out of range (never reached for valid input): returns the current `(d, r)`. -/
def halfFind (w k s : Nat) (d r : Nat) : Nat × Nat :=
  if d < w ∧ d ≤ s then
    if r < cnt w k (s - d) then (d, r) else halfFind w k s (d + 1) (r - cnt w k (s - d))
  else (d, r)
termination_by w - d

/-- Lexicographic unrank of a `k`-tuple in `[0,w)^k` with sum `s` (smallest first digit first). -/
def half (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, s, r => let p := halfFind w k s 0 r; p.1 :: half w k (s - p.1) p.2

/-- Split-sum scan: least `sA` with `rem < cnt w A sA * cnt w B (V - sA)` after subtracting earlier blocks. -/
def mitmFind (w A B V : Nat) (sA rem : Nat) : Nat × Nat :=
  if sA ≤ V then
    if rem < cnt w A sA * cnt w B (V - sA) then (sA, rem)
    else mitmFind w A B V (sA + 1) (rem - cnt w A sA * cnt w B (V - sA))
  else (sA, rem)
termination_by V + 1 - sA

/-- Complement-digit unrank: `e ∈ [0,w)^(A+B)`, `Σ e = V`. -/
def unrankE (w A B V r : Nat) : List Nat :=
  let p := mitmFind w A B V 0 r
  let sB := V - p.1
  half w A p.1 (p.2 / cnt w B sB) ++ half w B sB (p.2 % cnt w B sB)

def rkA (l : Fin 4) : Nat := htL l / 2
def rkB (l : Fin 4) : Nat := htL l - htL l / 2

/-- Layer codeword (digit list) of rank `r`: `d_i = w - 1 - e_i`. -/
def unrankList (l : Fin 4) (r : Nat) : List Nat :=
  (unrankE (htW l) (rkA l) (rkB l) (htVerifyChains l) r).map (fun e => htW l - 1 - e)

def unrankL (l : Fin 4) (r : Nat) (c : Fin (htL l)) : Nat := (unrankList l r).getD c.val 0

/-- Inverse (lexicographic rank of a half). -/
def halfRank (w : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => (∑ d' ∈ Finset.range d, cnt w rest.length (d + rest.sum - d')) + halfRank w rest

def rankE (w A B V : Nat) (e : List Nat) : Nat :=
  let sA := (e.take A).sum
  (∑ x ∈ Finset.range sA, cnt w A x * cnt w B (V - x)) +
    halfRank w (e.take A) * cnt w B (V - sA) + halfRank w (e.drop A)

def rankL (l : Fin 4) (f : Fin (htL l) → Nat) : Nat :=
  rankE (htW l) (rkA l) (rkB l) (htVerifyChains l) ((List.ofFn f).map (fun d => htW l - 1 - d))

/-! ### `cnt` Properties & Layer Count Identity -/

theorem cnt_window (w k s : Nat) (hw : 0 < w) :
    cnt w (k + 1) s + (if w ≤ s then cnt w k (s - w) else 0) =
      (if 0 < s then cnt w (k + 1) (s - 1) else 0) + cnt w k s := by
  cases s with
  | zero =>
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add, show ¬ (w ≤ 0) by omega, Nat.add_zero]
    simp only [cnt]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hne
      simp [show ¬ (d ≤ 0) by omega]
    · intro h
      exact absurd (Finset.mem_range.mpr hw) h
  | succ s =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, cnt]
    rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then cnt w k (s + 1 - d) else 0) w]
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ s
    · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
    · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]

theorem cnt_le_pow (w k s : Nat) : cnt w k s ≤ w ^ k := by
  induction k generalizing s with
  | zero =>
    simp only [cnt, pow_zero]
    split_ifs <;> omega
  | succ k ih =>
    simp only [cnt]
    calc ∑ d ∈ Finset.range w, (if d ≤ s then cnt w k (s - d) else 0)
        ≤ ∑ _d ∈ Finset.range w, w ^ k := by
          refine Finset.sum_le_sum fun d _ => ?_
          split_ifs
          · exact ih (s - d)
          · exact Nat.zero_le _
      _ = w * w ^ k := by simp
      _ = w ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem cnt_lt_two64 (l : Fin 4) (k s : Nat) (hk : k ≤ rkB l) :
    cnt (htW l) k s < 2 ^ 64 := by
  have hpow : (htW l) ^ rkB l < 2 ^ 64 := by
    fin_cases l <;> decide
  exact lt_of_le_of_lt (le_trans (cnt_le_pow (htW l) k s) (Nat.pow_le_pow_right (htW_pos l) hk)) hpow

theorem card_cnt (w k s : Nat) :
    (Finset.univ.filter (fun e : Fin k → Fin w => ∑ i, (e i).val = s)).card = cnt w k s := by
  induction k generalizing s with
  | zero =>
    cases s <;> simp [cnt]
  | succ k ih =>
    simp only [cnt]
    let lastVal : (Fin (k + 1) → Fin w) → Nat := fun v => (v (Fin.last k)).val
    have hmaps : ∀ v ∈ Finset.univ.filter (fun e : Fin (k + 1) → Fin w => ∑ i, (e i).val = s),
        lastVal v ∈ Finset.range w := fun v _ => Finset.mem_range.mpr (v (Fin.last k)).isLt
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte, ← ih (s - d)]
      apply Finset.card_bij (fun (v : Fin (k + 1) → Fin w) _ => fun i : Fin k => v i.castSucc)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Fin.sum_univ_castSucc] at hv
        change (∑ i : Fin k, (v i.castSucc).val) + (v (Fin.last k)).val = s ∧
          (v (Fin.last k)).val = d at hv
        omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hv1.2.trans hv2.2.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨Fin.snoc u ⟨d, hdw⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, lastVal]
          exact ⟨by omega, trivial⟩
        · funext j; simp
    · simp only [hds, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hlast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Fin.sum_univ_castSucc] at hv
      change (∑ i : Fin k, (v i.castSucc).val) + (v (Fin.last k)).val = s at hv
      change (v (Fin.last k)).val = d at hlast
      omega

/-- One digit: at most one tuple (`n2852`). -/
theorem cnt_one_le (w s : Nat) : cnt w 1 s ≤ 1 := by
  rw [← card_cnt]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at ha hb
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact Fin.ext (ha.trans hb.symm)

/-- The last digit is forced by the sum: `cnt w (k + 1) s ≤ w ^ k` (`n2852`: `53 ^ 11 ≥ 2 ^ 63`, so the
    machine bounds use `w ^ (B - 1)`). -/
theorem cnt_succ_le_pow (w k s : Nat) : cnt w (k + 1) s ≤ w ^ k := by
  induction k generalizing s with
  | zero => simpa using cnt_one_le w s
  | succ k ih =>
    show (∑ d ∈ Finset.range w, if d ≤ s then cnt w (k + 1) (s - d) else 0) ≤ w ^ (k + 1)
    calc ∑ d ∈ Finset.range w, (if d ≤ s then cnt w (k + 1) (s - d) else 0)
        ≤ ∑ _d ∈ Finset.range w, w ^ k := by
          refine Finset.sum_le_sum fun d _ => ?_
          split_ifs
          · exact ih (s - d)
          · exact Nat.zero_le _
      _ = w * w ^ k := by simp
      _ = w ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Every row `k ≤ B` of a `B`-digit half fits under `w ^ (B - 1)`. -/
theorem cnt_le_pow_pred (w B k s : Nat) (hw : 0 < w) (hB : 1 ≤ B) (hk : k ≤ B) : cnt w k s ≤ w ^ (B - 1) := by
  rcases k with _ | k
  · have h0 : cnt w 0 s ≤ 1 := by simp only [cnt]; split_ifs <;> omega
    exact h0.trans (Nat.one_le_pow _ _ hw)
  · exact (cnt_succ_le_pow w k s).trans (Nat.pow_le_pow_right hw (by omega))

private theorem cnt_add (w a : Nat) : ∀ b s,
    cnt w (a + b) s = ∑ x ∈ Finset.range (s + 1), cnt w a x * cnt w b (s - x) := by
  intro b
  induction b with
  | zero =>
    intro s
    rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [cnt]
    · intro x hx hne
      simp [cnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ b ih =>
    intro s
    rw [← Nat.add_assoc, cnt]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then cnt w (a + b) (s - d) else 0) =
        ∑ x ∈ Finset.range (s + 1), cnt w a x *
          (if d ≤ s - x then cnt w b (s - x - d) else 0) := by
      intro d _
      by_cases hds : d ≤ s
      · rw [if_pos hds, ih (s - d)]
        conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
        have hzero : ∑ y ∈ Finset.range d, cnt w a (s - d + 1 + y) *
            (if d ≤ s - (s - d + 1 + y) then cnt w b (s - (s - d + 1 + y) - d) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hyd : y < d := Finset.mem_range.mp hy
          rw [if_neg (by omega), mul_zero]
        rw [hzero, Nat.add_zero]
        apply Finset.sum_congr rfl
        intro x hx
        have hxle : x ≤ s - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [if_pos (by omega), show s - x - d = s - d - x by omega]
      · rw [if_neg hds]
        symm
        apply Finset.sum_eq_zero
        intro x _
        rw [if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum]
    rfl

private theorem cnt_compl (w k s : Nat) (hw : 0 < w) (hs : s ≤ k * (w - 1)) :
    cnt w k s = cnt w k (k * (w - 1) - s) := by
  rw [← card_cnt, ← card_cnt]
  have hsum_compl : ∀ e : Fin k → Fin w,
      (∑ i : Fin k, (w - 1 - (e i).val)) + (∑ i : Fin k, (e i).val) = k * (w - 1) := by
    intro e
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin k, (w - 1 - (e i).val) + (e i).val = w - 1 := fun i => by
      have := (e i).isLt; omega
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp
  refine Finset.card_bij
    (fun (e : Fin k → Fin w) _ => fun i : Fin k => (⟨w - 1 - (e i).val, by omega⟩ : Fin w))
    ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have hc := hsum_compl e
    omega
  · intro e₁ _ e₂ _ h
    funext i
    have hi := congrArg Fin.val (congrFun h i)
    dsimp only at hi
    have h1 := (e₁ i).isLt
    have h2 := (e₂ i).isLt
    exact Fin.ext (by omega)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨fun i => ⟨w - 1 - (e i).val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hc := hsum_compl e
      omega
    · funext i
      apply Fin.ext
      dsimp only
      have hi := (e i).isLt
      omega

private theorem rkA_add_rkB (l : Fin 4) : rkA l + rkB l = htL l := by
  unfold rkA rkB; omega

private theorem htTargetSum_le (l : Fin 4) : htTargetSum l ≤ htL l * (htW l - 1) := by
  fin_cases l <;> decide

theorem layerCount_eq_mitm (l : Fin 4) :
    layerCount l = ∑ x ∈ Finset.range (htVerifyChains l + 1),
      cnt (htW l) (rkA l) x * cnt (htW l) (rkB l) (htVerifyChains l - x) := by
  rw [← card_tuples_sum_eq_layerCount l, card_cnt,
    cnt_compl (htW l) (htL l) (htTargetSum l) (htW_pos l) (htTargetSum_le l)]
  change cnt (htW l) (htL l) (htVerifyChains l) = _
  rw [← rkA_add_rkB l, cnt_add]

/-! ### Generic Half & MitM Unrank Specifications -/

private def cntSeg (w k s lo hi : Nat) : Nat :=
  ∑ d ∈ Finset.Ico lo hi, if d ≤ s then cnt w k (s - d) else 0

private theorem cntSeg_full (w k s : Nat) : cntSeg w k s 0 w = cnt w (k + 1) s := by
  unfold cntSeg
  rw [Nat.Ico_zero_eq_range, cnt]

private theorem cntSeg_succ (w k s lo hi : Nat) (h : lo < hi) :
    cntSeg w k s lo hi = (if lo ≤ s then cnt w k (s - lo) else 0) + cntSeg w k s (lo + 1) hi := by
  unfold cntSeg
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem cntSeg_zero_above (w k s lo hi : Nat) (h : s < lo) :
    cntSeg w k s lo hi = 0 := by
  unfold cntSeg
  apply Finset.sum_eq_zero
  intro d hd
  have hlo : lo ≤ d := (Finset.mem_Ico.mp hd).1
  simp [show ¬ d ≤ s by omega]

private theorem cntSeg_range_of_le (w k s hi : Nat) (h : hi ≤ s) :
    cntSeg w k s 0 hi = ∑ d ∈ Finset.range hi, cnt w k (s - d) := by
  unfold cntSeg
  rw [Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro d hd
  have hds : d ≤ s := by have := Finset.mem_range.mp hd; omega
  rw [if_pos hds]

private theorem halfFind_spec (w k s : Nat) :
    ∀ d r, d ≤ w → r < cntSeg w k s d w →
      let p := halfFind w k s d r
      d ≤ p.1 ∧ p.1 < w ∧ p.1 ≤ s ∧ p.2 < cnt w k (s - p.1) ∧
        cntSeg w k s d p.1 + p.2 = r := by
  intro d
  induction hrem : w - d generalizing d with
  | zero =>
    intro r hdw hr
    have hEq : d = w := by omega
    subst hEq
    unfold cntSeg at hr
    simp at hr
  | succ m ih =>
    intro r hdw hr
    have hlt : d < w := by omega
    rw [cntSeg_succ w k s d w hlt] at hr
    by_cases hds : d ≤ s
    · rw [halfFind, if_pos ⟨hlt, hds⟩]
      rw [if_pos hds] at hr
      by_cases hrc : r < cnt w k (s - d)
      · rw [if_pos hrc]
        refine ⟨le_rfl, hlt, hds, hrc, ?_⟩
        simp [cntSeg]
      · rw [if_neg hrc]
        have hr' : r - cnt w k (s - d) < cntSeg w k s (d + 1) w := by omega
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (by omega) _ (by omega) hr'
        refine ⟨by omega, h2, h3, h4, ?_⟩
        rw [cntSeg_succ w k s d _ (by omega), if_pos hds]
        omega
    · exfalso
      rw [if_neg hds, Nat.zero_add, cntSeg_zero_above w k s (d + 1) w (by omega)] at hr
      omega

private theorem half_spec (w : Nat) : ∀ k s r, r < cnt w k s →
    let e := half w k s r
    e.length = k ∧ e.sum = s ∧ (∀ x ∈ e, x < w) ∧ halfRank w e = r := by
  intro k
  induction k with
  | zero =>
    intro s r hr
    unfold cnt at hr
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at hr
      simp [half, halfRank]
      omega
    · simp [hs] at hr
  | succ k ih =>
    intro s r hr
    have hr' : r < cntSeg w k s 0 w := by rw [cntSeg_full]; exact hr
    obtain ⟨_, hdw, hds, hr2, hseg⟩ := halfFind_spec w k s 0 r (Nat.zero_le _) hr'
    set p := halfFind w k s 0 r
    obtain ⟨hlen, hsum, hmem, hrk⟩ := ih (s - p.1) p.2 hr2
    change (p.1 :: half w k (s - p.1) p.2).length = k + 1 ∧
      (p.1 :: half w k (s - p.1) p.2).sum = s ∧
      (∀ x ∈ p.1 :: half w k (s - p.1) p.2, x < w) ∧
      halfRank w (p.1 :: half w k (s - p.1) p.2) = r
    refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hdw
      · exact hmem x hx
    · simp only [halfRank, hlen, hsum, show p.1 + (s - p.1) = s by omega, hrk]
      rw [← cntSeg_range_of_le w k s p.1 hds]
      exact hseg

private def mitmPref (w A B V n : Nat) : Nat :=
  ∑ x ∈ Finset.range n, cnt w A x * cnt w B (V - x)

private theorem mitmFind_spec (w A B V : Nat) :
    ∀ sA rem, sA ≤ V + 1 →
      mitmPref w A B V sA + rem < mitmPref w A B V (V + 1) →
      let p := mitmFind w A B V sA rem
      sA ≤ p.1 ∧ p.1 ≤ V ∧ p.2 < cnt w A p.1 * cnt w B (V - p.1) ∧
        mitmPref w A B V p.1 + p.2 = mitmPref w A B V sA + rem := by
  intro sA
  induction hrem : V + 1 - sA generalizing sA with
  | zero =>
    intro rem hsA hr
    have : sA = V + 1 := by omega
    subst this
    omega
  | succ m ih =>
    intro rem hsA hr
    have hle : sA ≤ V := by omega
    rw [mitmFind, if_pos hle]
    by_cases hrc : rem < cnt w A sA * cnt w B (V - sA)
    · rw [if_pos hrc]
      exact ⟨le_rfl, hle, hrc, rfl⟩
    · rw [if_neg hrc]
      have hpr : mitmPref w A B V (sA + 1) + (rem - cnt w A sA * cnt w B (V - sA)) =
          mitmPref w A B V sA + rem := by
        simp only [mitmPref, Finset.sum_range_succ]
        omega
      obtain ⟨h1, h2, h3, h4⟩ :=
        ih (sA + 1) (by omega) (rem - cnt w A sA * cnt w B (V - sA)) (by omega) (by omega)
      exact ⟨by omega, h2, h3, by omega⟩

private theorem unrankE_spec (w A B V r : Nat) (hr : r < mitmPref w A B V (V + 1)) :
    let e := unrankE w A B V r
    e.length = A + B ∧ e.sum = V ∧ (∀ x ∈ e, x < w) ∧ rankE w A B V e = r := by
  obtain ⟨_, hsAV, hrem, hpref⟩ :=
    mitmFind_spec w A B V 0 r (Nat.zero_le _) (by simpa [mitmPref] using hr)
  set p := mitmFind w A B V 0 r
  set sA := p.1
  set rem := p.2
  set sB := V - sA
  have hpref0 : mitmPref w A B V sA + rem = r := by simpa [mitmPref] using hpref
  have hBpos : 0 < cnt w B sB := by
    by_contra h0
    push Not at h0
    have : cnt w B sB = 0 := by omega
    rw [this, mul_zero] at hrem
    omega
  have hq_lt : rem / cnt w B sB < cnt w A sA := (Nat.div_lt_iff_lt_mul hBpos).mpr hrem
  have hrB_lt : rem % cnt w B sB < cnt w B sB := Nat.mod_lt rem hBpos
  obtain ⟨hlA, hsA, hmA, hrkA⟩ := half_spec w A sA (rem / cnt w B sB) hq_lt
  obtain ⟨hlB, hsB, hmB, hrkB⟩ := half_spec w B sB (rem % cnt w B sB) hrB_lt
  set eA := half w A sA (rem / cnt w B sB)
  set eB := half w B sB (rem % cnt w B sB)
  change (eA ++ eB).length = A + B ∧ (eA ++ eB).sum = V ∧
    (∀ x ∈ eA ++ eB, x < w) ∧ rankE w A B V (eA ++ eB) = r
  refine ⟨by simp [hlA, hlB], by simp [hsA, hsB]; omega, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hmA x hx
    · exact hmB x hx
  · unfold rankE
    dsimp only
    rw [List.take_left' hlA, List.drop_left' hlA, hsA, hrkA, hrkB, add_assoc]
    have hdm : rem / cnt w B sB * cnt w B sB + rem % cnt w B sB = rem := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod rem (cnt w B sB)
    change mitmPref w A B V sA + (rem / cnt w B sB * cnt w B sB + rem % cnt w B sB) = r
    rw [hdm, hpref0]

/-! ### Layer-Level Unranking Bijection Theorems -/

private theorem list_sum_eq_fin_sum (u : List Nat) :
    u.sum = ∑ i : Fin u.length, u.getD i.val 0 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp

theorem unrankList_length (l : Fin 4) (r : Nat) (hr : r < layerCount l) :
    (unrankList l r).length = htL l := by
  have hr' : r < mitmPref (htW l) (rkA l) (rkB l) (htVerifyChains l) (htVerifyChains l + 1) := by
    unfold mitmPref
    rw [← layerCount_eq_mitm l]
    exact hr
  obtain ⟨hlen, _, _, _⟩ := unrankE_spec (htW l) (rkA l) (rkB l) (htVerifyChains l) r hr'
  unfold unrankList
  rw [List.length_map, hlen, rkA_add_rkB]

theorem unrankL_lt (l : Fin 4) (r : Nat) (hr : r < layerCount l) (c : Fin (htL l)) :
    unrankL l r c < htW l := by
  have hr' : r < mitmPref (htW l) (rkA l) (rkB l) (htVerifyChains l) (htVerifyChains l + 1) := by
    unfold mitmPref
    rw [← layerCount_eq_mitm l]
    exact hr
  obtain ⟨hlen, _, _, _⟩ := unrankE_spec (htW l) (rkA l) (rkB l) (htVerifyChains l) r hr'
  set e := unrankE (htW l) (rkA l) (rkB l) (htVerifyChains l) r
  have hlenL : e.length = htL l := by rw [hlen, rkA_add_rkB]
  have hc : c.val < (e.map (fun x => htW l - 1 - x)).length := by simp [hlenL]
  change (e.map (fun x => htW l - 1 - x)).getD c.val 0 < htW l
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, List.getElem_map]
  have hw := htW_pos l
  omega

theorem unrankL_sum (l : Fin 4) (r : Nat) (hr : r < layerCount l) :
    ∑ c : Fin (htL l), unrankL l r c = htTargetSum l := by
  have hr' : r < mitmPref (htW l) (rkA l) (rkB l) (htVerifyChains l) (htVerifyChains l + 1) := by
    unfold mitmPref
    rw [← layerCount_eq_mitm l]
    exact hr
  obtain ⟨hlen, hsum, hmem, _⟩ := unrankE_spec (htW l) (rkA l) (rkB l) (htVerifyChains l) r hr'
  set e := unrankE (htW l) (rkA l) (rkB l) (htVerifyChains l) r
  have hlenL : e.length = htL l := by rw [hlen, rkA_add_rkB]
  have hpt : ∀ c : Fin (htL l), unrankL l r c + e.getD c.val 0 = htW l - 1 := by
    intro c
    have hc : c.val < e.length := by omega
    have hlt : e[c.val] < htW l := hmem e[c.val] (List.getElem_mem hc)
    have heget : e.getD c.val 0 = e[c.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    have hlget : unrankL l r c = htW l - 1 - e[c.val] := by
      change (e.map (fun x => htW l - 1 - x)).getD c.val 0 = _
      have hc' : c.val < (e.map (fun x => htW l - 1 - x)).length := by simp [hc]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some, List.getElem_map]
    rw [hlget, heget]
    omega
  have htot : (∑ c : Fin (htL l), unrankL l r c) + (∑ c : Fin (htL l), e.getD c.val 0) =
      htL l * (htW l - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun c _ => hpt c)]
    simp
  have hesum : ∑ c : Fin (htL l), e.getD c.val 0 = htVerifyChains l := by
    rw [Fin.sum_univ_eq_sum_range (fun i => e.getD i 0), ← hlenL,
      ← Fin.sum_univ_eq_sum_range (fun i => e.getD i 0), ← list_sum_eq_fin_sum, hsum]
  have hle := htTargetSum_le l
  unfold htVerifyChains at hesum
  omega

theorem rankL_unrankL (l : Fin 4) (r : Nat) (hr : r < layerCount l) :
    rankL l (unrankL l r) = r := by
  have hr' : r < mitmPref (htW l) (rkA l) (rkB l) (htVerifyChains l) (htVerifyChains l + 1) := by
    unfold mitmPref
    rw [← layerCount_eq_mitm l]
    exact hr
  obtain ⟨hlen, _, hmem, hrk⟩ := unrankE_spec (htW l) (rkA l) (rkB l) (htVerifyChains l) r hr'
  set e := unrankE (htW l) (rkA l) (rkB l) (htVerifyChains l) r
  have hlenL : e.length = htL l := by rw [hlen, rkA_add_rkB]
  have hlist : (List.ofFn (unrankL l r)).map (fun d => htW l - 1 - d) = e := by
    apply List.ext_getElem
    · simp [hlenL]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_ofFn]
      have hiL : i < htL l := by omega
      have hmap : i < (e.map (fun x => htW l - 1 - x)).length := by simp [hi2]
      have hunr : unrankL l r ⟨i, hiL⟩ = htW l - 1 - e[i] := by
        change (e.map (fun x => htW l - 1 - x)).getD i 0 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmap, Option.getD_some, List.getElem_map]
      rw [hunr]
      have hlt : e[i] < htW l := hmem e[i] (List.getElem_mem hi2)
      omega
  unfold rankL
  rw [hlist]
  exact hrk

theorem unrankL_rankL (l : Fin 4) (f : Fin (htL l) → Nat)
    (hf : ∀ c, f c < htW l) (hs : ∑ c, f c = htTargetSum l) :
    rankL l f < layerCount l ∧ unrankL l (rankL l f) = f := by
  let φ : Fin (layerCount l) →
      { g : Fin (htL l) → Fin (htW l) // (∑ i : Fin (htL l), (g i).val) = htTargetSum l } :=
    fun r => ⟨fun c => ⟨unrankL l r.val c, unrankL_lt l r.val r.isLt c⟩,
      unrankL_sum l r.val r.isLt⟩
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, ?_⟩
    · intro r₁ r₂ h
      have hunr : unrankL l r₁.val = unrankL l r₂.val :=
        funext fun c => congrArg Fin.val (congrFun (congrArg Subtype.val h) c)
      have hrk := congrArg (rankL l) hunr
      rw [rankL_unrankL l r₁.val r₁.isLt, rankL_unrankL l r₂.val r₂.isLt] at hrk
      exact Fin.ext hrk
    · rw [Fintype.card_fin, Fintype.card_subtype, card_tuples_sum_eq_layerCount l]
  obtain ⟨r, hr⟩ := hbij.2 ⟨fun c => ⟨f c, hf c⟩, hs⟩
  have hunr : unrankL l r.val = f :=
    funext fun c => congrArg Fin.val (congrFun (congrArg Subtype.val hr) c)
  have hrk : rankL l f = r.val := by
    rw [← hunr]
    exact rankL_unrankL l r.val r.isLt
  rw [hrk]
  exact ⟨r.isLt, hunr⟩

theorem unrankL_inj (l : Fin 4) {r₁ r₂ : Nat}
    (h₁ : r₁ < layerCount l) (h₂ : r₂ < layerCount l) (h : unrankL l r₁ = unrankL l r₂) : r₁ = r₂ := by
  have := congrArg (rankL l) h
  rwa [rankL_unrankL l r₁ h₁, rankL_unrankL l r₂ h₂] at this

end ShrincsGolfCandidate.F5_2871.UnrankL
