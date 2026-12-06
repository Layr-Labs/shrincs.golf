import ShrincsGolfCandidate.RhoB2.PairOps
import ShrincsGolfCandidate.Fable.T1.PairDP

/-!
# RHO-B2 · entrywise specification of the PairDP list program

`getD` characterisations of `up`, `step1`, `step2`, `iter`, `wins`, `dot`, `dot2` and of the row
builders used by `PairDP.layer` (`sameRow`, `pairRow`, `oneSided`, `satRow`, `pairRows`).
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

/-! ### `iter`, `up` -/

theorem iter_eq_iterate {α : Type} (f : α → α) : ∀ (n : ℕ) (x : α), iter f n x = f^[n] x
  | 0, _ => rfl
  | n + 1, x => iter_eq_iterate f n (f x)

theorem iter_add {α : Type} (f : α → α) (a b : ℕ) (x : α) : iter f a (iter f b x) = iter f (b + a) x := by
  rw [iter_eq_iterate, iter_eq_iterate, iter_eq_iterate, ← Function.iterate_add_apply, add_comm]

theorem length_up {α : Type} : ∀ l : List α, (up l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
    simp only [up, List.length_cons]
    rw [length_up (y :: ys)]; simp

theorem getD_up {α : Type} (d : α) : ∀ (l : List α) (i : ℕ), i < l.length →
    (up l).getD i d = l.getD (min (i + 1) (l.length - 1)) d
  | [], i, h => absurd h (by simp)
  | [x], i, h => by
    cases i with
    | zero => simp [up]
    | succ i => simp at h
  | x :: y :: ys, 0, _ => by simp [up]
  | x :: y :: ys, i + 1, h => by
    simp only [up, List.getD_cons_succ]
    have h' : i < (y :: ys).length := by simp at h ⊢; omega
    rw [getD_up d (y :: ys) i h']
    have e : min (i + 1 + 1) ((x :: y :: ys).length - 1) = min (i + 1) ((y :: ys).length - 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [e, List.getD_cons_succ]

/-! ### `lin2`, `step1` and its iterates -/

theorem length_lin2 (w : ℕ) : ∀ a b : List ℕ, (lin2 w a b).length = min a.length b.length
  | [], _ => by simp [lin2]
  | _ :: _, [] => by simp [lin2]
  | _ :: as, _ :: bs => by
    simp only [lin2, List.length_cons]; rw [length_lin2 w as bs]; omega

theorem getD_lin2 (w : ℕ) : ∀ (a b : List ℕ) (i : ℕ), i < a.length → i < b.length →
    (lin2 w a b).getD i 0 = w * a.getD i 0 + b.getD i 0
  | [], _, i, h, _ => absurd h (by simp)
  | _ :: _, [], i, _, h => absurd h (by simp)
  | x :: as, y :: bs, 0, _, _ => by simp [lin2]
  | x :: as, y :: bs, i + 1, h1, h2 => by
    simp only [lin2, List.getD_cons_succ]
    exact getD_lin2 w as bs i (by simpa using h1) (by simpa using h2)

theorem length_step1 (w : ℕ) (V : List ℕ) : (step1 w V).length = V.length := by
  unfold step1; rw [length_lin2, length_up]; simp

theorem getD_step1 (w : ℕ) (V : List ℕ) (i : ℕ) (hi : i < V.length) :
    (step1 w V).getD i 0 = w * V.getD i 0 + V.getD (min (i + 1) (V.length - 1)) 0 := by
  unfold step1
  rw [getD_lin2 w V (up V) i hi (by rw [length_up]; exact hi), getD_up 0 V i hi]

/-- The clamped function view of a list. -/
def vfun (V : List ℕ) : ℕ → ℚ := fun c => (V.getD (min c (V.length - 1)) 0 : ℚ)

theorem iter_step1_spec (w : ℕ) : ∀ (m : ℕ) (V : List ℕ), V ≠ [] →
    (iter (step1 w) m V).length = V.length ∧
      ∀ i, i < V.length → ((iter (step1 w) m V).getD i 0 : ℚ) = (op1 (w : ℚ))^[m] (vfun V) i
  | 0, V, _ => by
    refine ⟨rfl, fun i hi => ?_⟩
    simp only [iter, Function.iterate_zero, id, vfun]
    rw [min_eq_left (by omega)]
  | m + 1, V, hV => by
    have hlen := length_step1 w V
    have hV' : step1 w V ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; exact hV (List.length_eq_zero_iff.mp hlen.symm)
    obtain ⟨ih1, ih2⟩ := iter_step1_spec w m (step1 w V) hV'
    refine ⟨by simp only [iter]; rw [ih1, hlen], fun i hi => ?_⟩
    simp only [iter]
    rw [ih2 i (by rw [hlen]; exact hi), Function.iterate_succ_apply]
    have hfun : vfun (step1 w V) = op1 (w : ℚ) (vfun V) := by
      funext c
      simp only [vfun, op1, opA, hlen]
      have hpos : 0 < V.length := List.length_pos_iff.mpr hV
      rw [getD_step1 w V (min c (V.length - 1)) (by omega)]
      have e : min (min c (V.length - 1) + 1) (V.length - 1) = min (c + 1) (V.length - 1) := by omega
      rw [e]; push_cast; ring
    rw [hfun]

/-! ### `lin3`, `rows2`, `step2` and its iterates (square matrices) -/

theorem length_lin3 (w : ℕ) : ∀ a b c : List ℕ, (lin3 w a b c).length = min a.length (min b.length c.length)
  | [], _, _ => by simp [lin3]
  | _ :: _, [], _ => by simp [lin3]
  | _ :: _, _ :: _, [] => by simp [lin3]
  | _ :: as, _ :: bs, _ :: cs => by
    simp only [lin3, List.length_cons]; rw [length_lin3 w as bs cs]; omega

theorem getD_lin3 (w : ℕ) : ∀ (a b c : List ℕ) (i : ℕ), i < a.length → i < b.length → i < c.length →
    (lin3 w a b c).getD i 0 = w * a.getD i 0 + b.getD i 0 + c.getD i 0
  | [], _, _, i, h, _, _ => absurd h (by simp)
  | _ :: _, [], _, i, _, h, _ => absurd h (by simp)
  | _ :: _, _ :: _, [], i, _, _, h => absurd h (by simp)
  | x :: as, y :: bs, z :: cs, 0, _, _, _ => by simp [lin3]
  | x :: as, y :: bs, z :: cs, i + 1, h1, h2, h3 => by
    simp only [lin3, List.getD_cons_succ]
    exact getD_lin3 w as bs cs i (by simpa using h1) (by simpa using h2) (by simpa using h3)

theorem length_rows2 (w : ℕ) : ∀ M M' : List (List ℕ), (rows2 w M M').length = min M.length M'.length
  | [], _ => by simp [rows2]
  | _ :: _, [] => by simp [rows2]
  | _ :: rs, _ :: rs' => by
    simp only [rows2, List.length_cons]; rw [length_rows2 w rs rs']; omega

theorem getD_rows2 (w : ℕ) : ∀ (M M' : List (List ℕ)) (i : ℕ), i < M.length → i < M'.length →
    (rows2 w M M').getD i [] = lin3 w (M.getD i []) (M'.getD i []) (up (M.getD i []))
  | [], _, i, h, _ => absurd h (by simp)
  | _ :: _, [], i, _, h => absurd h (by simp)
  | r :: rs, r' :: rs', 0, _, _ => by simp [rows2]
  | r :: rs, r' :: rs', i + 1, h1, h2 => by
    simp only [rows2, List.getD_cons_succ]
    exact getD_rows2 w rs rs' i (by simpa using h1) (by simpa using h2)

/-- `M` is a square `(L+1) × (L+1)` matrix. -/
def Sq (L : ℕ) (M : List (List ℕ)) : Prop := M.length = L + 1 ∧ ∀ i, i ≤ L → (M.getD i []).length = L + 1

/-- Clamped function view of a square matrix. -/
def mfun (L : ℕ) (M : List (List ℕ)) : ℕ → ℕ → ℚ :=
  fun c1 c2 => (((M.getD (min c1 L) []).getD (min c2 L) 0 : ℕ) : ℚ)

theorem step2_spec (w L : ℕ) (M : List (List ℕ)) (hM : Sq L M) :
    Sq L (step2 w M) ∧ ∀ i j, i ≤ L → j ≤ L →
      ((step2 w M).getD i []).getD j 0 =
        w * (M.getD i []).getD j 0 + (M.getD (min (i + 1) L) []).getD j 0 + (M.getD i []).getD (min (j + 1) L) 0 := by
  obtain ⟨hl, hr⟩ := hM
  have hlen : (step2 w M).length = L + 1 := by
    unfold step2; rw [length_rows2, length_up, hl]; simp
  have hrow : ∀ i, i ≤ L → (step2 w M).getD i [] =
      lin3 w (M.getD i []) (M.getD (min (i + 1) L) []) (up (M.getD i [])) := by
    intro i hi
    unfold step2
    rw [getD_rows2 w M (up M) i (by omega) (by rw [length_up]; omega), getD_up [] M i (by omega), hl]
    simp
  refine ⟨⟨hlen, fun i hi => ?_⟩, fun i j hi hj => ?_⟩
  · rw [hrow i hi, length_lin3, length_up, hr i hi, hr (min (i + 1) L) (by omega)]; simp
  · rw [hrow i hi, getD_lin3 w _ _ _ j (by rw [hr i hi]; omega) (by rw [hr _ (by omega)]; omega)
      (by rw [length_up, hr i hi]; omega), getD_up 0 _ j (by rw [hr i hi]; omega), hr i hi]
    simp

theorem iter_step2_spec (w L : ℕ) : ∀ (m : ℕ) (M : List (List ℕ)), Sq L M →
    Sq L (iter (step2 w) m M) ∧
      ∀ i j, i ≤ L → j ≤ L → ((((iter (step2 w) m M).getD i []).getD j 0 : ℕ) : ℚ) =
        (op2 (w : ℚ))^[m] (mfun L M) i j
  | 0, M, hM => by
    refine ⟨hM, fun i j hi hj => ?_⟩
    simp only [iter, Function.iterate_zero, id, mfun]
    rw [min_eq_left hi, min_eq_left hj]
  | m + 1, M, hM => by
    obtain ⟨hS, hspec⟩ := step2_spec w L M hM
    obtain ⟨ih1, ih2⟩ := iter_step2_spec w L m (step2 w M) hS
    refine ⟨by simpa only [iter] using ih1, fun i j hi hj => ?_⟩
    simp only [iter]
    rw [ih2 i j hi hj, Function.iterate_succ_apply]
    have hfun : mfun L (step2 w M) = op2 (w : ℚ) (mfun L M) := by
      funext c1 c2
      simp only [mfun, op2, opB]
      rw [hspec (min c1 L) (min c2 L) (by omega) (by omega)]
      have e1 : min (min c1 L + 1) L = min (c1 + 1) L := by omega
      have e2 : min (min c2 L + 1) L = min (c2 + 1) L := by omega
      rw [e1, e2]; push_cast; ring
    rw [hfun]

/-! ### `scanRev`, `wins` -/

theorem getD_scanRev {α : Type} (f : α → α) (d : α) : ∀ (n : ℕ) (x : α) (acc : List α) (j : ℕ),
    (scanRev f n x acc).getD j d = if j ≤ n then iter f (n - j) x else acc.getD (j - n - 1) d
  | 0, x, acc, j => by
    cases j with
    | zero => simp [scanRev, iter]
    | succ j => simp [scanRev]
  | n + 1, x, acc, j => by
    simp only [scanRev]
    rw [getD_scanRev f d n (f x) (x :: acc) j]
    by_cases hj : j ≤ n
    · rw [if_pos hj, if_pos (by omega)]
      rw [show n + 1 - j = (n - j) + 1 by omega]
      rfl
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

theorem length_wins {α : Type} (f : α → α) (q k : ℕ) (V : α) : (wins f q k V).length = min q k + 1 := by
  unfold wins; rw [length_scanRev]; simp; omega

theorem getD_wins {α : Type} (f : α → α) (d : α) (q k : ℕ) (V : α) (n : ℕ) (hn : n ≤ min q k) :
    (wins f q k V).getD n d = iter f (q - n) V := by
  unfold wins
  rw [getD_scanRev, if_pos (by omega), iter_add]
  congr 1; omega

/-! ### `dot`, `dot2` -/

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

/-! ### Row builders -/

theorem sameRow_spec (B : ℕ) : ∀ (ss : List (List ℕ)) (js : List (List (List ℕ))) (as : List (List ℕ))
    (ws : List (List (List ℕ))) (j : ℕ), j < ss.length → j < js.length →
    (sameRow B ss js as ws).getD j 0 =
      if j < as.length ∧ j < ws.length then
        63 * B * (dot (ss.getD j []) (as.getD j []) + dot2 (js.getD j []) (ws.getD j []))
      else 0
  | [], _, _, _, j, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, j, _, h => absurd h (by simp)
  | s :: ss, jj :: js, [], _, 0, _, _ => by simp [sameRow]
  | s :: ss, jj :: js, _ :: _, [], 0, _, _ => by simp [sameRow]
  | s :: ss, jj :: js, a :: as, w :: ws, 0, _, _ => by simp [sameRow]
  | s :: ss, jj :: js, [], ws, j + 1, h1, h2 => by
    have e : sameRow B (s :: ss) (jj :: js) [] ws = 0 :: sameRow B ss js [] [] := by
      cases ws <;> rfl
    rw [e, List.getD_cons_succ, sameRow_spec B ss js [] [] j (by simpa using h1) (by simpa using h2)]
    simp
  | s :: ss, jj :: js, a :: as, [], j + 1, h1, h2 => by
    have e : sameRow B (s :: ss) (jj :: js) (a :: as) [] = 0 :: sameRow B ss js [] [] := rfl
    rw [e, List.getD_cons_succ, sameRow_spec B ss js [] [] j (by simpa using h1) (by simpa using h2)]
    simp
  | s :: ss, jj :: js, a :: as, w :: ws, j + 1, h1, h2 => by
    simp only [sameRow, List.getD_cons_succ, List.length_cons]
    rw [sameRow_spec B ss js as ws j (by simpa using h1) (by simpa using h2)]
    simp only [Nat.add_lt_add_iff_right]

theorem length_sameRow (B : ℕ) : ∀ (ss : List (List ℕ)) (js : List (List (List ℕ))) (as : List (List ℕ))
    (ws : List (List (List ℕ))), (sameRow B ss js as ws).length = min ss.length js.length
  | [], _, _, _ => by simp [sameRow]
  | _ :: _, [], _, _ => by simp [sameRow]
  | s :: ss, jj :: js, [], ws => by
    have e : sameRow B (s :: ss) (jj :: js) [] ws = 0 :: sameRow B ss js [] [] := by
      cases ws <;> rfl
    rw [e]; simp only [List.length_cons]; rw [length_sameRow B ss js [] []]; omega
  | s :: ss, jj :: js, a :: as, [] => by
    have e : sameRow B (s :: ss) (jj :: js) (a :: as) [] = 0 :: sameRow B ss js [] [] := rfl
    rw [e]; simp only [List.length_cons]; rw [length_sameRow B ss js [] []]; omega
  | s :: ss, jj :: js, a :: as, w :: ws => by
    simp only [sameRow, List.length_cons]; rw [length_sameRow B ss js as ws]; omega

/-! ### Generic `getD` facts -/

theorem getD_append_lt {α : Type} (l l' : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} (l l' : List α) (i : ℕ) (d : α) (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_replicate0 (n i : ℕ) : (List.replicate n (0 : ℕ)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem getD_drop {α : Type} (l : List α) (j i : ℕ) (d : α) : (l.drop j).getD i d = l.getD (j + i) d := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_tail {α : Type} (l : List α) (i : ℕ) (d : α) : l.tail.getD i d = l.getD (i + 1) d := by
  cases l <;> simp

theorem getD_nil {α : Type} (i : ℕ) (d : α) : ([] : List α).getD i d = d := by simp

/-! ### `dot` / `dot2` against a window of known size -/

theorem dot_eq_range (a b : List ℕ) (N : ℕ) (hb : b.length = N) :
    dot a b = ∑ i ∈ range N, a.getD i 0 * b.getD i 0 := by
  rw [dot_eq, hb]
  apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.min_le_right _ _))
  intro i hi hni
  have hi' := Finset.mem_range.mp hi
  have : a.length ≤ i := by
    by_contra h; exact hni (Finset.mem_range.mpr (by omega))
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

theorem dot2_eq_range (A Bm : List (List ℕ)) (N : ℕ) (hB : Bm.length = N)
    (hBr : ∀ p, p < N → (Bm.getD p []).length = N) :
    dot2 A Bm = ∑ p ∈ range N, ∑ r ∈ range N, (A.getD p []).getD r 0 * (Bm.getD p []).getD r 0 := by
  rw [dot2_eq, hB]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.min_le_right A.length N))]
  · apply Finset.sum_congr rfl; intro p hp
    have hp' : p < N := by have := Finset.mem_range.mp hp; omega
    exact dot_eq_range _ _ N (hBr p hp')
  · intro p hp hnp
    have hp' := Finset.mem_range.mp hp
    have : A.length ≤ p := by
      by_contra h; exact hnp (Finset.mem_range.mpr (by omega))
    have hA : A.getD p [] = [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
    rw [hA]; simp

/-! ### Two-tree row builders -/

theorem pairRow_spec : ∀ (c : ℕ) (ms : List (List ℕ)) (xs : List (List (List ℕ))) (as : List (List ℕ))
    (ws : List (List (List ℕ))) (j : ℕ), j < c → j < ms.length → j < xs.length →
    (pairRow c ms xs as ws).getD j 0 =
      if j < as.length ∧ j < ws.length then
        63 * (dot (ms.getD j []) (as.getD j []) + dot2 (xs.getD j []) (ws.getD j []))
      else 0
  | 0, _, _, _, _, j, h, _, _ => absurd h (by omega)
  | _ + 1, [], _, _, _, j, _, h, _ => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _, j, _, _, h => absurd h (by simp)
  | c + 1, m :: ms, x :: xs, [], ws, 0, _, _, _ => by
    have e : pairRow (c + 1) (m :: ms) (x :: xs) [] ws = 0 :: pairRow c ms xs [] [] := by
      cases ws <;> rfl
    rw [e]; simp
  | c + 1, m :: ms, x :: xs, a :: as, [], 0, _, _, _ => by
    have e : pairRow (c + 1) (m :: ms) (x :: xs) (a :: as) [] = 0 :: pairRow c ms xs [] [] := rfl
    rw [e]; simp
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws, 0, _, _, _ => by simp [pairRow]
  | c + 1, m :: ms, x :: xs, [], ws, j + 1, h0, h1, h2 => by
    have e : pairRow (c + 1) (m :: ms) (x :: xs) [] ws = 0 :: pairRow c ms xs [] [] := by
      cases ws <;> rfl
    rw [e, List.getD_cons_succ,
      pairRow_spec c ms xs [] [] j (by omega) (by simpa using h1) (by simpa using h2)]
    simp
  | c + 1, m :: ms, x :: xs, a :: as, [], j + 1, h0, h1, h2 => by
    have e : pairRow (c + 1) (m :: ms) (x :: xs) (a :: as) [] = 0 :: pairRow c ms xs [] [] := rfl
    rw [e, List.getD_cons_succ,
      pairRow_spec c ms xs [] [] j (by omega) (by simpa using h1) (by simpa using h2)]
    simp
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws, j + 1, h0, h1, h2 => by
    simp only [pairRow, List.getD_cons_succ, List.length_cons]
    rw [pairRow_spec c ms xs as ws j (by omega) (by simpa using h1) (by simpa using h2)]
    simp only [Nat.add_lt_add_iff_right]

theorem length_pairRow : ∀ (c : ℕ) (ms : List (List ℕ)) (xs : List (List (List ℕ))) (as : List (List ℕ))
    (ws : List (List (List ℕ))), c ≤ ms.length → c ≤ xs.length → (pairRow c ms xs as ws).length = c
  | 0, _, _, _, _, _, _ => by simp [pairRow]
  | _ + 1, [], _, _, _, h, _ => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _, _, h => absurd h (by simp)
  | c + 1, m :: ms, x :: xs, [], ws, h1, h2 => by
    have e : pairRow (c + 1) (m :: ms) (x :: xs) [] ws = 0 :: pairRow c ms xs [] [] := by
      cases ws <;> rfl
    rw [e]; simp only [List.length_cons]
    rw [length_pairRow c ms xs [] [] (by simpa using h1) (by simpa using h2)]
  | c + 1, m :: ms, x :: xs, a :: as, [], h1, h2 => by
    have e : pairRow (c + 1) (m :: ms) (x :: xs) (a :: as) [] = 0 :: pairRow c ms xs [] [] := rfl
    rw [e]; simp only [List.length_cons]
    rw [length_pairRow c ms xs [] [] (by simpa using h1) (by simpa using h2)]
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws, h1, h2 => by
    simp only [pairRow, List.length_cons]
    rw [length_pairRow c ms xs as ws (by simpa using h1) (by simpa using h2)]

theorem satRow_spec (B : ℕ) : ∀ (c : ℕ) (ss : List (List ℕ)) (xs : List (List (List ℕ))) (as : List (List ℕ))
    (ws : List (List (List ℕ))) (j : ℕ), j < c → j < ss.length → j < xs.length →
    (satRow B c ss xs as ws).getD j 0 =
      if j < as.length ∧ j < ws.length then
        63 * B * (dot (ss.getD j []) (as.getD j []) + dot2 (xs.getD j []) (ws.getD j []))
      else 0
  | 0, _, _, _, _, j, h, _, _ => absurd h (by omega)
  | _ + 1, [], _, _, _, j, _, h, _ => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _, j, _, _, h => absurd h (by simp)
  | c + 1, m :: ms, x :: xs, [], ws, 0, _, _, _ => by
    have e : satRow B (c + 1) (m :: ms) (x :: xs) [] ws = 0 :: satRow B c ms xs [] [] := by
      cases ws <;> rfl
    rw [e]; simp
  | c + 1, m :: ms, x :: xs, a :: as, [], 0, _, _, _ => by
    have e : satRow B (c + 1) (m :: ms) (x :: xs) (a :: as) [] = 0 :: satRow B c ms xs [] [] := rfl
    rw [e]; simp
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws, 0, _, _, _ => by simp [satRow]
  | c + 1, m :: ms, x :: xs, [], ws, j + 1, h0, h1, h2 => by
    have e : satRow B (c + 1) (m :: ms) (x :: xs) [] ws = 0 :: satRow B c ms xs [] [] := by
      cases ws <;> rfl
    rw [e, List.getD_cons_succ,
      satRow_spec B c ms xs [] [] j (by omega) (by simpa using h1) (by simpa using h2)]
    simp
  | c + 1, m :: ms, x :: xs, a :: as, [], j + 1, h0, h1, h2 => by
    have e : satRow B (c + 1) (m :: ms) (x :: xs) (a :: as) [] = 0 :: satRow B c ms xs [] [] := rfl
    rw [e, List.getD_cons_succ,
      satRow_spec B c ms xs [] [] j (by omega) (by simpa using h1) (by simpa using h2)]
    simp
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws, j + 1, h0, h1, h2 => by
    simp only [satRow, List.getD_cons_succ, List.length_cons]
    rw [satRow_spec B c ms xs as ws j (by omega) (by simpa using h1) (by simpa using h2)]
    simp only [Nat.add_lt_add_iff_right]

theorem length_satRow (B : ℕ) : ∀ (c : ℕ) (ss : List (List ℕ)) (xs : List (List (List ℕ))) (as : List (List ℕ))
    (ws : List (List (List ℕ))), c ≤ ss.length → c ≤ xs.length → (satRow B c ss xs as ws).length = c
  | 0, _, _, _, _, _, _ => by simp [satRow]
  | _ + 1, [], _, _, _, h, _ => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _, _, h => absurd h (by simp)
  | c + 1, m :: ms, x :: xs, [], ws, h1, h2 => by
    have e : satRow B (c + 1) (m :: ms) (x :: xs) [] ws = 0 :: satRow B c ms xs [] [] := by
      cases ws <;> rfl
    rw [e]; simp only [List.length_cons]
    rw [length_satRow B c ms xs [] [] (by simpa using h1) (by simpa using h2)]
  | c + 1, m :: ms, x :: xs, a :: as, [], h1, h2 => by
    have e : satRow B (c + 1) (m :: ms) (x :: xs) (a :: as) [] = 0 :: satRow B c ms xs [] [] := rfl
    rw [e]; simp only [List.length_cons]
    rw [length_satRow B c ms xs [] [] (by simpa using h1) (by simpa using h2)]
  | c + 1, m :: ms, x :: xs, a :: as, w :: ws, h1, h2 => by
    simp only [satRow, List.length_cons]
    rw [length_satRow B c ms xs as ws (by simpa using h1) (by simpa using h2)]

theorem oneSided_spec (B : ℕ) (s : List ℕ) (xa : List (List ℕ)) (as : List (List ℕ))
    (ws : List (List (List ℕ))) :
    oneSided B s xa as ws =
      if 0 < as.length ∧ 0 < ws.length then 63 * B * (dot s (as.getD 0 []) + dot2 xa (ws.getD 0 [])) else 0 := by
  cases as with
  | nil => simp [oneSided]
  | cons a as => cases ws with
    | nil => simp [oneSided]
    | cons w ws => simp [oneSided]

theorem pairRows_spec (B cap : ℕ) : ∀ (c : ℕ) (ms : List (List (List ℕ))) (xs : List (List (List (List ℕ))))
    (ss : List (List ℕ)) (xas : List (List (List ℕ))) (w1 : List (List ℕ)) (w2 : List (List (List ℕ))) (j : ℕ),
    j < c → j < ms.length → j < xs.length → j < ss.length → j < xas.length →
    (pairRows B cap c ms xs ss xas w1 w2).getD j [] =
      0 :: (pairRow cap (ms.getD j []).tail (xs.getD j []).tail (w1.drop (j + 1)) (w2.drop (j + 1)) ++
        [oneSided B (ss.getD j []) (xas.getD j []) (w1.drop j) (w2.drop j)])
  | 0, _, _, _, _, _, _, j, h, _, _, _, _ => absurd h (by omega)
  | _ + 1, [], _, _, _, _, _, j, _, h, _, _, _ => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _, _, _, j, _, _, h, _, _ => absurd h (by simp)
  | _ + 1, _ :: _, _ :: _, [], _, _, _, j, _, _, _, h, _ => absurd h (by simp)
  | _ + 1, _ :: _, _ :: _, _ :: _, [], _, _, j, _, _, _, _, h => absurd h (by simp)
  | c + 1, m :: ms, x :: xs, s :: ss, xa :: xas, w1, w2, 0, _, _, _, _, _ => by
    simp [pairRows]
  | c + 1, m :: ms, x :: xs, s :: ss, xa :: xas, w1, w2, j + 1, h0, h1, h2, h3, h4 => by
    simp only [pairRows, List.getD_cons_succ]
    rw [pairRows_spec B cap c ms xs ss xas w1.tail w2.tail j (by omega) (by simpa using h1)
      (by simpa using h2) (by simpa using h3) (by simpa using h4)]
    simp [List.drop_drop, List.tail_drop, ← List.drop_one]
    constructor <;> (try constructor) <;> (try ring_nf) <;> rfl

theorem length_pairRows (B cap : ℕ) : ∀ (c : ℕ) (ms : List (List (List ℕ))) (xs : List (List (List (List ℕ))))
    (ss : List (List ℕ)) (xas : List (List (List ℕ))) (w1 : List (List ℕ)) (w2 : List (List (List ℕ))),
    c ≤ ms.length → c ≤ xs.length → c ≤ ss.length → c ≤ xas.length →
    (pairRows B cap c ms xs ss xas w1 w2).length = c
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [pairRows]
  | _ + 1, [], _, _, _, _, _, h, _, _, _ => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _, _, _, _, h, _, _ => absurd h (by simp)
  | _ + 1, _ :: _, _ :: _, [], _, _, _, _, _, h, _ => absurd h (by simp)
  | _ + 1, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h => absurd h (by simp)
  | c + 1, m :: ms, x :: xs, s :: ss, xa :: xas, w1, w2, h1, h2, h3, h4 => by
    simp only [pairRows, List.length_cons]
    rw [length_pairRows B cap c ms xs ss xas w1.tail w2.tail (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (by simpa using h4)]

end ShrincsGolfCandidate.RhoB2
