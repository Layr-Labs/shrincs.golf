import ShrincsGolfCandidate.RhoB2.PairOps
import ShrincsGolfCandidate.Fable.T1.PairDP

/-!
# PairListSpec (9L5 Butterfly Exact-Step List Algebra)

Exact algebraic specifications for `Fable.T1.PairDP`:
- `divCeil` upper bound over `ℚ`,
- clamped vector/matrix accessors `vfun11` (length `12`, cap `11`) and `mfun8` (`9×9`, cap `8`),
- `up`, `step1`, `step2`, `addMat3`, `iter`, `wins`, `scanRemTd`,
- `dot`, `dot2`, `dot2_11`, `dot2_10`, `dotS1Td`, and `mkSym9`.
-/

namespace ShrincsGolfCandidate.RhoB2

open Finset BigOperators
open ShrincsGolfCandidate.Fable.T1.PairDP

private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem op1_def (w : ℚ) (g : ℕ → ℚ) (c : ℕ) :
    op1 w g c = w * g c + g (c + 1) := by
  simp only [op1, opA_def, one_mul]

private theorem op2_def (w : ℚ) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    op2 w M c1 c2 = w * M c1 c2 + M (c1 + 1) c2 + M c1 (c2 + 1) := by
  simp only [op2, opB_def, one_mul]

private theorem headD_eq_getD0 (l : List ℕ) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

theorem opB_iter_iter_comm (a b1 b2 a' b1' b2' : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ m n c1 c2,
      ((opB a b1 b2)^[m] ((opB a' b1' b2')^[n] M)) c1 c2 =
        ((opB a' b1' b2')^[n] ((opB a b1 b2)^[m] M)) c1 c2
  | 0, _, _, _ => rfl
  | m + 1, n, c1, c2 => by
    simp only [Function.iterate_succ_apply']
    have h1 : opB a b1 b2 ((opB a' b1' b2')^[n] ((opB a b1 b2)^[m] M)) =
        (opB a' b1' b2')^[n] (opB a b1 b2 ((opB a b1 b2)^[m] M)) :=
      opB_iter_comm a b1 b2 a' b1' b2' ((opB a b1 b2)^[m] M) n
    have hm : ((opB a' b1' b2')^[n] ((opB a b1 b2)^[m] M)) =
        ((opB a b1 b2)^[m] ((opB a' b1' b2')^[n] M)) := by
      funext x y; exact (opB_iter_iter_comm a b1 b2 a' b1' b2' M m n x y).symm
    rw [← hm]
    exact congrFun (congrFun h1 c1) c2

/-! ### Division ceiling -/

theorem divCeil_ge (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (divCeil a b : ℚ) := by
  unfold divCeil
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have hdiv : a ≤ ((a + b - 1) / b) * b := by
    have hlt := Nat.lt_div_mul_add hb (a := a + b - 1)
    omega
  exact_mod_cast hdiv

/-! ### Clamped readers & `Sq` -/

def Sq (n : ℕ) (M : List (List ℕ)) : Prop :=
  M.length = n ∧ ∀ r ∈ M, r.length = n

theorem Sq.row_len {n : ℕ} {M : List (List ℕ)} (hM : Sq n M) {i : ℕ} (hi : i < n) :
    (M.getD i []).length = n := by
  have hi' : i < M.length := hM.1 ▸ hi
  rw [getD_eq_getElem' M [] hi']
  exact hM.2 _ (List.getElem_mem hi')

def vfun11 (V : List ℕ) (c : ℕ) : ℚ := (V.getD (min c 11) 0 : ℚ)

def mfun8 (M : List (List ℕ)) (c1 c2 : ℕ) : ℚ :=
  ((M.getD (min c1 8) []).getD (min c2 8) 0 : ℚ)

theorem vfun11_nonneg (V : List ℕ) (c : ℕ) : 0 ≤ vfun11 V c := by
  unfold vfun11; positivity

theorem mfun8_nonneg (M : List (List ℕ)) (c1 c2 : ℕ) : 0 ≤ mfun8 M c1 c2 := by
  unfold mfun8; positivity

theorem vfun11_clamped (V : List ℕ) : Clamped1 11 (vfun11 V) := by
  intro c; simp [vfun11]

theorem mfun8_clamped (M : List (List ℕ)) : Clamped2 8 (mfun8 M) := by
  intro c1 c2; simp [mfun8]

theorem vfun11_eq (V : List ℕ) {c : ℕ} (hc : c ≤ 11) : vfun11 V c = (V.getD c 0 : ℚ) := by
  simp [vfun11, Nat.min_eq_left hc]

theorem mfun8_eq (M : List (List ℕ)) {c1 c2 : ℕ} (h1 : c1 ≤ 8) (h2 : c2 ≤ 8) :
    mfun8 M c1 c2 = ((M.getD c1 []).getD c2 0 : ℚ) := by
  simp [mfun8, Nat.min_eq_left h1, Nat.min_eq_left h2]

/-! ### `up`, `step1`, `step2`, `addMat3` -/

theorem length_up {α : Type} : ∀ l : List α, (up l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    simp only [up, List.length_cons]
    have ih := length_up (y :: ys)
    simp only [List.length_cons] at ih
    omega

theorem getD_up {α : Type} : ∀ (l : List α) (i : ℕ) (d : α),
    i < l.length → (up l).getD i d = l.getD (min (i + 1) (l.length - 1)) d
  | [], i, _, h => absurd h (by simp)
  | [_], 0, _, _ => rfl
  | [_], i + 1, _, h => absurd h (by simp)
  | _ :: _ :: _, 0, _, _ => rfl
  | _ :: y :: ys, i + 1, d, h => by
    have h1 : i < (y :: ys).length := by simp only [List.length_cons] at h ⊢; omega
    have ih := getD_up (y :: ys) i d h1
    change (up (y :: ys)).getD i d = (_ :: y :: ys).getD (min (i + 2) ((y :: ys).length)) d
    rw [ih]
    have hmin : min (i + 2) (y :: ys).length = min (i + 1) ((y :: ys).length - 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hmin, List.getD_cons_succ]

theorem length_lin2 (w : ℕ) : ∀ a b : List ℕ, (lin2 w a b).length = min a.length b.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by
    simp only [lin2, List.length_cons, length_lin2 w as bs]; omega

theorem getD_lin2 (w : ℕ) : ∀ (a b : List ℕ) (i : ℕ), i < min a.length b.length →
    (lin2 w a b).getD i 0 = w * a.getD i 0 + b.getD i 0
  | [], _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, i + 1, h => by
    simp only [lin2, List.getD_cons_succ]
    apply getD_lin2
    simp only [List.length_cons] at h
    omega

theorem length_step1 (w : ℕ) (V : List ℕ) : (step1 w V).length = V.length := by
  simp [step1, length_lin2, length_up]

theorem vfun11_step1 (w : ℕ) (V : List ℕ) (hV : V.length = 12) (c : ℕ) :
    vfun11 (step1 w V) c = op1 (w : ℚ) (vfun11 V) c := by
  have hc : min c 11 < min V.length (up V).length := by rw [length_up, hV]; omega
  rw [vfun11, step1, getD_lin2 w V (up V) _ hc, getD_up V _ 0 (by rw [hV]; omega)]
  rw [hV, op1_def, vfun11, vfun11]
  have hm : min (min c 11 + 1) (12 - 1) = min (c + 1) 11 := by omega
  rw [hm]
  push_cast
  ring

theorem vfun11_iter_step1 (w : ℕ) (V : List ℕ) (hV : V.length = 12) :
    ∀ (n c : ℕ), vfun11 (iter (step1 w) n V) c = (op1 (w : ℚ))^[n] (vfun11 V) c
  | 0, _ => rfl
  | n + 1, c => by
    have hlen : (iter (step1 w) n V).length = 12 := by
      clear c
      induction n generalizing V with
      | zero => exact hV
      | succ k ih => simpa [iter] using ih (step1 w V) (by rw [length_step1, hV])
    have hcomm : iter (step1 w) (n + 1) V = step1 w (iter (step1 w) n V) := by
      clear c hlen
      induction n generalizing V with
      | zero => rfl
      | succ k ih => exact ih (step1 w V) (by rw [length_step1, hV])
    rw [hcomm, vfun11_step1 w _ hlen c, Function.iterate_succ_apply', op1_def, op1_def]
    rw [vfun11_iter_step1 w V hV n c, vfun11_iter_step1 w V hV n (c + 1)]

theorem length_lin3 (w : ℕ) : ∀ a b c : List ℕ,
    (lin3 w a b c).length = min a.length (min b.length c.length)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | _ :: as, _ :: bs, _ :: cs => by
    simp only [lin3, List.length_cons, length_lin3 w as bs cs]; omega

theorem getD_lin3 (w : ℕ) : ∀ (a b c : List ℕ) (i : ℕ), i < min a.length (min b.length c.length) →
    (lin3 w a b c).getD i 0 = w * a.getD i 0 + b.getD i 0 + c.getD i 0
  | [], _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, [], _, h => absurd h (by simp)
  | _ :: _, _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, _ :: cs, i + 1, h => by
    simp only [lin3, List.getD_cons_succ]
    apply getD_lin3
    simp only [List.length_cons] at h
    omega

theorem length_rows2 (w : ℕ) : ∀ a b : List (List ℕ), (rows2 w a b).length = min a.length b.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by
    simp only [rows2, List.length_cons, length_rows2 w as bs]; omega

theorem getD_rows2 (w : ℕ) : ∀ (a b : List (List ℕ)) (i : ℕ), i < min a.length b.length →
    (rows2 w a b).getD i [] = lin3 w (a.getD i []) (b.getD i []) (up (a.getD i []))
  | [], _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, i + 1, h => by
    simp only [rows2, List.getD_cons_succ]
    apply getD_rows2
    simp only [List.length_cons] at h
    omega

theorem Sq_rows2 (w : ℕ) : ∀ {a b : List (List ℕ)},
    a.length = 9 → (∀ r ∈ a, r.length = 9) →
    b.length = 9 → (∀ r ∈ b, r.length = 9) →
    Sq 9 (rows2 w a b) := by
  intro a b ha har hb hbr
  refine ⟨by rw [length_rows2, ha, hb]; omega, fun row hrow => ?_⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hrow
  have hi9 : i < 9 := by rw [length_rows2, ha, hb] at hi; omega
  rw [← hget, ← getD_eq_getElem' (rows2 w a b) [] hi,
    getD_rows2 w a b i (by rw [ha, hb]; omega)]
  have hra : (a.getD i []).length = 9 := by
    rw [getD_eq_getElem' a [] (ha ▸ hi9)]
    exact har _ (List.getElem_mem _)
  have hrb : (b.getD i []).length = 9 := by
    rw [getD_eq_getElem' b [] (hb ▸ hi9)]
    exact hbr _ (List.getElem_mem _)
  rw [length_lin3, length_up, hra, hrb]
  omega

theorem Sq_step2 (w : ℕ) {M : List (List ℕ)} (hM : Sq 9 M) : Sq 9 (step2 w M) := by
  refine Sq_rows2 w hM.1 hM.2 (by rw [length_up, hM.1]) (fun r hr => ?_)
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hr
  have hi9 : i < 9 := by rw [length_up, hM.1] at hi; exact hi
  rw [← hget, ← getD_eq_getElem' (up M) [] hi, getD_up M i [] (hM.1 ▸ hi9), hM.1]
  exact hM.row_len (by omega)

theorem mfun8_step2 (w : ℕ) {M : List (List ℕ)} (hM : Sq 9 M) (c1 c2 : ℕ) :
    mfun8 (step2 w M) c1 c2 = op2 (w : ℚ) (mfun8 M) c1 c2 := by
  have hi1 : min c1 8 < min M.length (up M).length := by rw [length_up, hM.1]; omega
  rw [mfun8, step2, getD_rows2 w M (up M) _ hi1, getD_up M _ [] (hM.1 ▸ (by omega : min c1 8 < 9))]
  have hlen1 : (M.getD (min c1 8) []).length = 9 := hM.row_len (by omega)
  have hlen2 : (M.getD (min (min c1 8 + 1) (M.length - 1)) []).length = 9 := by
    rw [hM.1]; exact hM.row_len (by omega)
  have hi2 : min c2 8 < min (M.getD (min c1 8) []).length
      (min (M.getD (min (min c1 8 + 1) (M.length - 1)) []).length (up (M.getD (min c1 8) [])).length) := by
    rw [length_up, hlen1, hlen2]; omega
  rw [getD_lin3 w _ _ _ _ hi2, getD_up _ _ 0 (by rw [hlen1]; omega), hM.1, hlen1]
  have hm1 : min (min c1 8 + 1) (9 - 1) = min (c1 + 1) 8 := by omega
  have hm2 : min (min c2 8 + 1) (9 - 1) = min (c2 + 1) 8 := by omega
  rw [hm1, hm2, op2_def, mfun8, mfun8, mfun8]
  push_cast; ring

theorem mfun8_iter_step2 (w : ℕ) {M : List (List ℕ)} (hM : Sq 9 M) :
    ∀ (n c1 c2 : ℕ), mfun8 (iter (step2 w) n M) c1 c2 = (op2 (w : ℚ))^[n] (mfun8 M) c1 c2
  | 0, _, _ => rfl
  | n + 1, c1, c2 => by
    have hsq : Sq 9 (iter (step2 w) n M) := by
      clear c1 c2
      induction n generalizing M with
      | zero => exact hM
      | succ k ih => exact ih (Sq_step2 w hM)
    have hcomm : iter (step2 w) (n + 1) M = step2 w (iter (step2 w) n M) := by
      clear c1 c2 hsq
      induction n generalizing M with
      | zero => rfl
      | succ k ih => exact ih (Sq_step2 w hM)
    rw [hcomm, mfun8_step2 w hsq c1 c2, Function.iterate_succ_apply', op2_def, op2_def]
    rw [mfun8_iter_step2 w hM n c1 c2, mfun8_iter_step2 w hM n (c1 + 1) c2,
      mfun8_iter_step2 w hM n c1 (c2 + 1)]

theorem length_addRow3 : ∀ a b : List ℕ, (addRow3 a b).length = min a.length b.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by
    simp only [addRow3, List.length_cons, length_addRow3 as bs]; omega

theorem getD_addRow3 : ∀ (a b : List ℕ) (i : ℕ), i < min a.length b.length →
    (addRow3 a b).getD i 0 = a.getD i 0 + 3 * b.getD i 0
  | [], _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, i + 1, h => by
    simp only [addRow3, List.getD_cons_succ]
    apply getD_addRow3
    simp only [List.length_cons] at h
    omega

theorem length_addMat3 : ∀ a b : List (List ℕ), (addMat3 a b).length = min a.length b.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by
    simp only [addMat3, List.length_cons, length_addMat3 as bs]; omega

theorem getD_addMat3 : ∀ (a b : List (List ℕ)) (i : ℕ), i < min a.length b.length →
    (addMat3 a b).getD i [] = addRow3 (a.getD i []) (b.getD i [])
  | [], _, _, h => absurd h (by simp)
  | _ :: _, [], _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, i + 1, h => by
    simp only [addMat3, List.getD_cons_succ]
    apply getD_addMat3
    simp only [List.length_cons] at h
    omega

theorem Sq_addMat3 {A B : List (List ℕ)} (hA : Sq 9 A) (hB : Sq 9 B) : Sq 9 (addMat3 A B) := by
  refine ⟨by rw [length_addMat3, hA.1, hB.1]; omega, fun row hrow => ?_⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hrow
  have hi9 : i < 9 := by rw [length_addMat3, hA.1, hB.1] at hi; omega
  rw [← hget, ← getD_eq_getElem' (addMat3 A B) [] hi,
    getD_addMat3 A B i (by rw [hA.1, hB.1]; omega)]
  rw [length_addRow3, hA.row_len hi9, hB.row_len hi9]; omega

theorem mfun8_addMat3 {A B : List (List ℕ)} (hA : Sq 9 A) (hB : Sq 9 B) (c1 c2 : ℕ) :
    mfun8 (addMat3 A B) c1 c2 = mfun8 A c1 c2 + 3 * mfun8 B c1 c2 := by
  have hi1 : min c1 8 < min A.length B.length := by rw [hA.1, hB.1]; omega
  rw [mfun8, getD_addMat3 A B _ hi1]
  have hi2 : min c2 8 < min (A.getD (min c1 8) []).length (B.getD (min c1 8) []).length := by
    rw [hA.row_len (by omega), hB.row_len (by omega)]; omega
  rw [getD_addRow3 _ _ _ hi2, mfun8, mfun8]
  push_cast; ring

/-! ### `iter`, `wins`, `scanRemTd` -/

theorem iter_eq_iterate {α : Type} (f : α → α) : ∀ (n : ℕ) (x : α), iter f n x = f^[n] x
  | 0, _ => rfl
  | n + 1, x => by simp only [iter, iter_eq_iterate f n (f x), Function.iterate_succ_apply]

theorem iter_add {α : Type} (f : α → α) (a b : ℕ) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  simp only [iter_eq_iterate, Function.iterate_add_apply]

theorem getD_scanRev {α : Type} (f : α → α) (d : α) :
    ∀ (n : ℕ) (x : α) (acc : List α) (j : ℕ),
      (scanRev f n x acc).getD j d =
        if j ≤ n then iter f (n - j) x else acc.getD (j - n - 1) d
  | 0, x, acc, 0 => by simp [scanRev, iter]
  | 0, x, acc, j + 1 => by simp [scanRev]
  | n + 1, x, acc, j => by
    simp only [scanRev]
    rw [getD_scanRev f d n (f x) (x :: acc) j]
    by_cases hj : j ≤ n
    · rw [if_pos hj, if_pos (by omega)]
      rw [iter_eq_iterate, iter_eq_iterate, show n + 1 - j = (n - j) + 1 by omega,
        Function.iterate_succ_apply]
    · rw [if_neg hj]
      by_cases hj1 : j = n + 1
      · subst hj1; simp [iter]
      · rw [if_neg (by omega)]
        rw [show j - n - 1 = (j - (n + 1) - 1) + 1 by omega, List.getD_cons_succ]

theorem length_scanRev {α : Type} (f : α → α) : ∀ (n : ℕ) (x : α) (acc : List α),
    (scanRev f n x acc).length = n + 1 + acc.length
  | 0, _, _ => by simp [scanRev]; omega
  | n + 1, x, acc => by
    simp only [scanRev]; rw [length_scanRev f n (f x) (x :: acc)]; simp; omega

theorem length_wins {α : Type} (f : α → α) (q k : ℕ) (V : α) :
    (wins f q k V).length = min q k + 1 := by
  unfold wins; rw [length_scanRev]; simp

theorem getD_wins {α : Type} (f : α → α) (d : α) (q k : ℕ) (V : α) (n : ℕ) (hn : n ≤ min q k) :
    (wins f q k V).getD n d = iter f (q - n) V := by
  unfold wins
  rw [getD_scanRev, if_pos (by omega), ← iter_add]
  congr 1; omega

/-! ### `scanRemTd` -/

def tdPrefix (V : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => V
  | r + 1 => if r < 12 then step2 30 (tdPrefix V r) else step2 122 (tdPrefix V r)

theorem Sq_tdPrefix {V : List (List ℕ)} (hV : Sq 9 V) : ∀ r : ℕ, Sq 9 (tdPrefix V r)
  | 0 => hV
  | r + 1 => by
    simp only [tdPrefix]
    split_ifs
    · exact Sq_step2 30 (Sq_tdPrefix hV r)
    · exact Sq_step2 122 (Sq_tdPrefix hV r)

theorem mfun8_tdPrefix {V : List (List ℕ)} (hV : Sq 9 V) :
    ∀ (r c1 c2 : ℕ),
      mfun8 (tdPrefix V r) c1 c2 =
        ((op2 (122 : ℚ))^[r - min r 12] ((op2 (30 : ℚ))^[min r 12] (mfun8 V))) c1 c2
  | 0, c1, c2 => by simp [tdPrefix]
  | r + 1, c1, c2 => by
    simp only [tdPrefix]
    split_ifs with hr
    · rw [mfun8_step2 30 (Sq_tdPrefix hV r)]
      have hsub : r + 1 - min (r + 1) 12 = 0 := by omega
      have hmin : min (r + 1) 12 = min r 12 + 1 := by omega
      have hsub0 : r - min r 12 = 0 := by omega
      rw [hsub, hmin, Function.iterate_zero_apply, Function.iterate_succ_apply']
      simp only [op2_def]
      have a0 := mfun8_tdPrefix hV r c1 c2
      have a1 := mfun8_tdPrefix hV r (c1 + 1) c2
      have a2 := mfun8_tdPrefix hV r c1 (c2 + 1)
      rw [hsub0, Function.iterate_zero_apply] at a0 a1 a2
      rw [a0, a1, a2]
      push_cast; rfl
    · rw [mfun8_step2 122 (Sq_tdPrefix hV r)]
      have hsub : r + 1 - min (r + 1) 12 = (r - min r 12) + 1 := by omega
      have hmin : min (r + 1) 12 = 12 := by omega
      have hmin0 : min r 12 = 12 := by omega
      rw [hsub, hmin, Function.iterate_succ_apply']
      simp only [op2_def]
      have a0 := mfun8_tdPrefix hV r c1 c2
      have a1 := mfun8_tdPrefix hV r (c1 + 1) c2
      have a2 := mfun8_tdPrefix hV r c1 (c2 + 1)
      rw [hmin0] at a0 a1 a2
      rw [a0, a1, a2, hmin0]
      push_cast; rfl

theorem length_scanRemTd_go (V : List (List ℕ)) (k : ℕ) :
    ∀ (step rem : ℕ) (acc : List (List (List ℕ))),
      (scanRemTd.go k step rem (tdPrefix V rem) acc).length = min step k + 1 + acc.length
  | 0, rem, acc => by simp [scanRemTd.go]; omega
  | step + 1, rem, acc => by
    simp only [scanRemTd.go]
    have hnxt : (if rem < 12 then step2 30 (tdPrefix V rem) else step2 122 (tdPrefix V rem)) =
        tdPrefix V (rem + 1) := rfl
    rw [hnxt]
    rw [length_scanRemTd_go V k step (rem + 1) _]
    split_ifs <;> simp <;> omega

theorem getD_scanRemTd_go (V : List (List ℕ)) (k : ℕ) :
    ∀ (step rem : ℕ) (acc : List (List (List ℕ))) (j : ℕ),
      (scanRemTd.go k step rem (tdPrefix V rem) acc).getD j [] =
        if j ≤ min step k then tdPrefix V (rem + (step - j))
        else acc.getD (j - min step k - 1) []
  | 0, rem, acc, 0 => by simp [scanRemTd.go]
  | 0, rem, acc, j + 1 => by simp [scanRemTd.go]
  | step + 1, rem, acc, j => by
    simp only [scanRemTd.go]
    have hnxt : (if rem < 12 then step2 30 (tdPrefix V rem) else step2 122 (tdPrefix V rem)) =
        tdPrefix V (rem + 1) := rfl
    rw [hnxt, getD_scanRemTd_go V k step (rem + 1) _ j]
    by_cases hsk : step + 1 ≤ k
    · rw [if_pos hsk]
      by_cases hj : j ≤ min step k
      · rw [if_pos hj, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg hj]
        by_cases hj1 : j = min step k + 1
        · subst hj1
          have h1 : min step k + 1 ≤ min (step + 1) k := by omega
          have h2 : min step k + 1 - min step k - 1 = 0 := by omega
          have h3 : step + 1 - (min step k + 1) = 0 := by omega
          rw [if_pos h1, h2, h3, List.getD_cons_zero, Nat.add_zero]
        · have h1 : ¬ j ≤ min (step + 1) k := by omega
          have h2 : j - min step k - 1 = (j - min (step + 1) k - 1) + 1 := by omega
          rw [if_neg h1, h2, List.getD_cons_succ]
    · rw [if_neg hsk]
      have hmin : min (step + 1) k = min step k := by omega
      rw [hmin]
      by_cases hj : j ≤ min step k
      · rw [if_pos hj, if_pos hj]
        congr 1; omega
      · rw [if_neg hj, if_neg hj]

theorem length_scanRemTd (q k : ℕ) (V : List (List ℕ)) :
    (scanRemTd q k V).length = min q k + 1 := by
  unfold scanRemTd
  change (scanRemTd.go k q 0 (tdPrefix V 0) []).length = min q k + 1
  rw [length_scanRemTd_go]; simp

theorem mfun8_getD_scanRemTd (q k : ℕ) {V : List (List ℕ)} (hV : Sq 9 V)
    {n : ℕ} (hn : n ≤ min q k) (c1 c2 : ℕ) :
    mfun8 ((scanRemTd q k V).getD n []) c1 c2 =
      ((op2 (30 : ℚ))^[min (q - n) 12] ((op2 (122 : ℚ))^[q - n - min (q - n) 12] (mfun8 V))) c1 c2 := by
  unfold scanRemTd
  change mfun8 ((scanRemTd.go k q 0 (tdPrefix V 0) []).getD n []) c1 c2 = _
  rw [getD_scanRemTd_go V k q 0 [] n, if_pos hn, Nat.zero_add, mfun8_tdPrefix hV]
  exact opB_iter_iter_comm 122 1 1 30 1 1 (mfun8 V) (q - n - min (q - n) 12) (min (q - n) 12) c1 c2

/-! ### Generic `getD` and `dot` / `dot2` / `dot2_11` / `dot2_10` / `dotS1Td` facts -/

theorem getD_append_lt {α : Type} (l l' : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} (l l' : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_drop {α : Type} (l : List α) (j i : ℕ) (d : α) :
    (l.drop j).getD i d = l.getD (j + i) d := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_tail {α : Type} (l : List α) (i : ℕ) (d : α) :
    l.tail.getD i d = l.getD (i + 1) d := by
  cases l <;> simp

theorem dot_eq : ∀ a b : List ℕ, dot a b = ∑ i ∈ range (min a.length b.length), a.getD i 0 * b.getD i 0
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: as, y :: bs => by
    simp only [dot, List.length_cons]
    rw [dot_eq as bs, show min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 by omega,
      Finset.sum_range_succ']
    simp [add_comm]

theorem dot2_eq : ∀ A B : List (List ℕ),
    dot2 A B = ∑ i ∈ range (min A.length B.length), dot (A.getD i []) (B.getD i [])
  | [], _ => by simp [dot2]
  | _ :: _, [] => by simp [dot2]
  | x :: as, y :: bs => by
    simp only [dot2, List.length_cons]
    rw [dot2_eq as bs, show min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 by omega,
      Finset.sum_range_succ']
    simp [add_comm]

theorem dot_eq_range (a b : List ℕ) (N : ℕ) (hb : N ≤ b.length) (ha : a.length ≤ N) :
    dot a b = ∑ i ∈ range N, a.getD i 0 * b.getD i 0 := by
  rw [dot_eq, show min a.length b.length = a.length by omega]
  apply Finset.sum_subset (Finset.range_subset_range.mpr ha)
  intro i hi hni
  have hi' := Finset.mem_range.mp hi
  have hge : a.length ≤ i := by by_contra h; exact hni (Finset.mem_range.mpr (by omega))
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

theorem dot2_11_goRows_eq : ∀ (k w : List (List ℕ)),
    dot2_11.goRows k w = ∑ i ∈ range (min k.length w.length), dot (k.getD i []) ((w.getD i []).drop 1)
  | [], _ => by simp [dot2_11.goRows]
  | _ :: _, [] => by simp [dot2_11.goRows]
  | _ :: ks, _ :: ws => by
    simp only [dot2_11.goRows, List.length_cons]
    rw [dot2_11_goRows_eq ks ws,
      show min (ks.length + 1) (ws.length + 1) = min ks.length ws.length + 1 by omega,
      Finset.sum_range_succ']
    simp [add_comm]

theorem dot2_11_eq (k w : List (List ℕ)) (N1 N2 : ℕ)
    (hk : k.length = N1) (hkr : ∀ p, p < N1 → (k.getD p []).length = N2)
    (hw : Sq 9 w) (hN1 : N1 ≤ 8) (hN2 : N2 ≤ 8) :
    dot2_11 k w = ∑ p ∈ range N1, ∑ r ∈ range N2,
      (k.getD p []).getD r 0 * (w.getD (p + 1) []).getD (r + 1) 0 := by
  unfold dot2_11
  rw [dot2_11_goRows_eq, List.length_drop, hw.1, hk, show min N1 (9 - 1) = N1 by omega]
  apply Finset.sum_congr rfl; intro p hp
  have hp' : p < N1 := Finset.mem_range.mp hp
  rw [getD_drop, Nat.add_comm 1 p]
  have hrowlen : ((w.getD (p + 1) []).drop 1).length = 8 := by
    rw [List.length_drop, hw.row_len (by omega)]
  rw [dot_eq_range _ _ N2 (by omega) (le_of_eq (hkr p hp'))]
  apply Finset.sum_congr rfl; intro r _
  rw [getD_drop, Nat.add_comm 1 r]

theorem dot2_10_eq (k w : List (List ℕ)) (N1 N2 : ℕ)
    (hk : k.length = N1) (hkr : ∀ p, p < N1 → (k.getD p []).length = N2)
    (hw : Sq 9 w) (hN1 : N1 ≤ 8) (hN2 : N2 ≤ 9) :
    dot2_10 k w = ∑ p ∈ range N1, ∑ r ∈ range N2,
      (k.getD p []).getD r 0 * (w.getD (p + 1) []).getD r 0 := by
  unfold dot2_10
  rw [dot2_eq, List.length_drop, hw.1, hk, show min N1 (9 - 1) = N1 by omega]
  apply Finset.sum_congr rfl; intro p hp
  have hp' : p < N1 := Finset.mem_range.mp hp
  rw [getD_drop, Nat.add_comm 1 p]
  exact dot_eq_range _ _ N2 (by rw [hw.row_len (by omega)]; exact hN2) (le_of_eq (hkr p hp'))

theorem dotS1Td_go_eq : ∀ (s1 : List ℕ) (wts wtd : List (List ℕ)),
    dotS1Td.go s1 wts wtd =
      ∑ j ∈ range (min s1.length (min wts.length wtd.length)),
        s1.getD j 0 * ((wts.getD j []).headD 0 + 3 * (wtd.getD j []).headD 0)
  | [], _, _ => by simp [dotS1Td.go]
  | _ :: _, [], _ => by simp [dotS1Td.go]
  | _ :: _, _ :: _, [] => by simp [dotS1Td.go]
  | _ :: ss, _ :: rts, _ :: rds => by
    simp only [dotS1Td.go, List.length_cons]
    rw [dotS1Td_go_eq ss rts rds,
      show min (ss.length + 1) (min (rts.length + 1) (rds.length + 1)) =
        min ss.length (min rts.length rds.length) + 1 by omega,
      Finset.sum_range_succ']
    simp [add_comm]

theorem dotS1Td_eq (s1 : List ℕ) (wts wtd : List (List ℕ)) (N : ℕ)
    (hs1 : s1.length = N) (hwts : wts.length = 9) (hwtd : wtd.length = 9) (hN : N ≤ 8) :
    dotS1Td s1 wts wtd =
      ∑ j ∈ range N, s1.getD j 0 * ((wts.getD (j + 1) []).getD 0 0 + 3 * (wtd.getD (j + 1) []).getD 0 0) := by
  unfold dotS1Td
  rw [dotS1Td_go_eq, List.length_drop, List.length_drop, hs1, hwts, hwtd,
    show min N (min (9 - 1) (9 - 1)) = N by omega]
  apply Finset.sum_congr rfl; intro j _
  rw [getD_drop, getD_drop, Nat.add_comm 1 j, headD_eq_getD0, headD_eq_getD0]

/-! ### `mkSym9` specification -/

private theorem getD_append_single {α : Type} (l : List α) (x : α) (i : ℕ) (d : α) (h : i = l.length) :
    (l ++ [x]).getD i d = x := by
  rw [getD_append_ge _ _ _ _ (le_of_eq h.symm), h, Nat.sub_self, List.getD_cons_zero]

private theorem mkSym9_row_len (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hb8 : b8.length = 7)
    (hrow : ∀ i < 7, (rows7.getD i []).length = 7 - i) (i : Fin 9) :
    ((mkSym9 rows7 b8 v88).getD i.val []).length = 9 := by
  fin_cases i
  · simp [mkSym9]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 0 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 1 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 2 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 3 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 4 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 5 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hrow 6 (by omega)]
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero,
      List.length_append, List.length_cons, List.length_nil, hb8]

theorem Sq_mkSym9 (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hb8 : b8.length = 7)
    (hrow : ∀ i < 7, (rows7.getD i []).length = 7 - i) :
    Sq 9 (mkSym9 rows7 b8 v88) := by
  refine ⟨by simp [mkSym9], fun r hr => ?_⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hr
  have hi9 : i < 9 := by simpa [mkSym9] using hi
  rw [← hget, ← getD_eq_getElem' (mkSym9 rows7 b8 v88) [] hi]
  exact mkSym9_row_len rows7 b8 v88 hb8 hrow ⟨i, hi9⟩

theorem getD_mkSym9_zero_left (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ) (j : ℕ) :
    ((mkSym9 rows7 b8 v88).getD 0 []).getD j 0 = 0 := by
  simp only [mkSym9, List.getD_cons_zero]
  rcases Nat.lt_or_ge j 9 with hj | hj
  · interval_cases j <;> rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]; rfl

theorem getD_mkSym9_zero_right (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ) (i : Fin 9) :
    ((mkSym9 rows7 b8 v88).getD i.val []).getD 0 0 = 0 := by
  fin_cases i <;> simp [mkSym9]

theorem getD_mkSym9_b8_right (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hrow : ∀ i < 7, (rows7.getD i []).length = 7 - i) (i : Fin 7) :
    ((mkSym9 rows7 b8 v88).getD (i.val + 1) []).getD 8 0 = b8.getD i.val 0 := by
  fin_cases i
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by rw [List.length_cons, hrow 0 (by omega)])
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 1 (by omega)])
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 2 (by omega)])
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 3 (by omega)])
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 4 (by omega)])
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 5 (by omega)])
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_append_single _ _ 8 0 (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 6 (by omega)])

theorem getD_mkSym9_b8_left (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hb8 : b8.length = 7) (j : Fin 7) :
    ((mkSym9 rows7 b8 v88).getD 8 []).getD (j.val + 1) 0 = b8.getD j.val 0 := by
  simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
  rw [getD_append_lt _ _ _ _ (by rw [List.length_cons, hb8]; omega)]
  rfl

theorem getD_mkSym9_88 (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ) (hb8 : b8.length = 7) :
    ((mkSym9 rows7 b8 v88).getD 8 []).getD 8 0 = v88 := by
  simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
  exact getD_append_single _ _ 8 0 (by rw [List.length_cons, hb8])

theorem getD_mkSym9_tri (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hrow : ∀ i < 7, (rows7.getD i []).length = 7 - i)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 ≤ n2) (h2 : n2 ≤ 7) :
    ((mkSym9 rows7 b8 v88).getD n1 []).getD n2 0 = (rows7.getD (n1 - 1) []).getD (n2 - n1) 0 := by
  rcases (by omega : n1 = 1 ∨ n1 = 2 ∨ n1 = 3 ∨ n1 = 4 ∨ n1 = 5 ∨ n1 = 6 ∨ n1 = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_cons, hrow 0 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
    rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 1 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 2 := ⟨n2 - 2, by omega⟩
    rw [getD_append_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 2 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 3 := ⟨n2 - 3, by omega⟩
    rw [getD_append_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 3 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 4 := ⟨n2 - 4, by omega⟩
    rw [getD_append_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 4 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 5 := ⟨n2 - 5, by omega⟩
    rw [getD_append_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 5 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 6 := ⟨n2 - 6, by omega⟩
    rw [getD_append_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hrow 6 (by omega)]; omega)]
    obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 7 := ⟨n2 - 7, by omega⟩
    rw [getD_append_ge _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rfl

private theorem getD_mkSym9_lt (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hrow : ∀ i < 7, (rows7.getD i []).length = 7 - i)
    {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h12 : n1 < n2) (h2 : n2 ≤ 7) :
    ((mkSym9 rows7 b8 v88).getD n2 []).getD n1 0 = (rows7.getD (n1 - 1) []).getD (n2 - n1) 0 := by
  rcases (by omega : n2 = 2 ∨ n2 = 3 ∨ n2 = 4 ∨ n2 = 5 ∨ n2 = 6 ∨ n2 = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_append, hrow 1 (by omega)]; simp; omega)]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (by omega : n1 = 1) with rfl; rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_append, hrow 2 (by omega)]; simp; omega)]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (by omega : n1 = 1 ∨ n1 = 2) with rfl | rfl <;> rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_append, hrow 3 (by omega)]; simp; omega)]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (by omega : n1 = 1 ∨ n1 = 2 ∨ n1 = 3) with rfl | rfl | rfl <;> rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_append, hrow 4 (by omega)]; simp; omega)]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (by omega : n1 = 1 ∨ n1 = 2 ∨ n1 = 3 ∨ n1 = 4) with rfl | rfl | rfl | rfl <;> rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_append, hrow 5 (by omega)]; simp; omega)]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (by omega : n1 = 1 ∨ n1 = 2 ∨ n1 = 3 ∨ n1 = 4 ∨ n1 = 5) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [mkSym9, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_lt _ _ _ _ (by rw [List.length_append, hrow 6 (by omega)]; simp; omega)]
    rw [getD_append_lt _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases (by omega : n1 = 1 ∨ n1 = 2 ∨ n1 = 3 ∨ n1 = 4 ∨ n1 = 5 ∨ n1 = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mfun8_mkSym9_symm (rows7 : List (List ℕ)) (b8 : List ℕ) (v88 : ℕ)
    (hb8 : b8.length = 7) (hrow : ∀ i < 7, (rows7.getD i []).length = 7 - i) :
    Symm2 (mfun8 (mkSym9 rows7 b8 v88)) := by
  intro c1 c2
  suffices h : ∀ a b : ℕ, a ≤ 8 → b ≤ 8 →
      ((mkSym9 rows7 b8 v88).getD a []).getD b 0 =
        ((mkSym9 rows7 b8 v88).getD b []).getD a 0 by
    simp only [mfun8]
    exact_mod_cast h (min c1 8) (min c2 8) (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  intro a b ha hb
  by_cases ha0 : a = 0
  · subst ha0
    rw [getD_mkSym9_zero_left, getD_mkSym9_zero_right rows7 b8 v88 ⟨b, by omega⟩]
  · by_cases hb0 : b = 0
    · subst hb0
      rw [getD_mkSym9_zero_right rows7 b8 v88 ⟨a, by omega⟩, getD_mkSym9_zero_left]
    · by_cases ha8 : a = 8
      · subst ha8
        by_cases hb8' : b = 8
        · subst hb8'; rfl
        · obtain ⟨k, hk⟩ : ∃ k, b = k + 1 ∧ k < 7 := ⟨b - 1, by omega, by omega⟩
          rw [hk.1, getD_mkSym9_b8_left rows7 b8 v88 hb8 ⟨k, hk.2⟩,
            getD_mkSym9_b8_right rows7 b8 v88 hrow ⟨k, hk.2⟩]
      · by_cases hb8' : b = 8
        · subst hb8'
          obtain ⟨k, hk⟩ : ∃ k, a = k + 1 ∧ k < 7 := ⟨a - 1, by omega, by omega⟩
          rw [hk.1, getD_mkSym9_b8_right rows7 b8 v88 hrow ⟨k, hk.2⟩,
            getD_mkSym9_b8_left rows7 b8 v88 hb8 ⟨k, hk.2⟩]
        · rcases lt_trichotomy a b with hab | hab | hab
          · rw [getD_mkSym9_tri rows7 b8 v88 hrow (by omega) hab.le (by omega),
              getD_mkSym9_lt rows7 b8 v88 hrow (by omega) hab (by omega)]
          · subst hab; rfl
          · rw [getD_mkSym9_lt rows7 b8 v88 hrow (by omega) hab (by omega),
              getD_mkSym9_tri rows7 b8 v88 hrow (by omega) hab.le (by omega)]

end ShrincsGolfCandidate.RhoB2
