-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Compute up to 444 counts before trimming rows to their live prefixes.
import ShrincsGolfCandidate.Match.Machine.WotsDpMath
set_option debug.skipKernelTC true

/-! Sliding windows for the embedded, variable-width WOTS tables. -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolfCandidate.S2795 (cntW)
open Survive

/-- A new coefficient enters the window and the one a full digit width behind leaves. -/
theorem count_step (w plain k s : Nat) :
    count w plain (k+1) (s+1) + dc w plain k (s+1) (widthAt w plain k) =
    count w plain (k+1) s + count w plain k (s+1) := by
  have h := Finset.sum_range_succ (dc w plain k (s+1)) (widthAt w plain k)
  rw [Finset.sum_range_succ'] at h
  simp only [dc, Nat.add_le_add_iff_right, Nat.add_sub_add_right, Nat.zero_le, if_true, Nat.sub_zero] at h
  rw [count_succ, count_succ]
  exact h.symm

theorem count_zero (w plain k : Nat) (hw : 1 < w) :
    count w plain (k+1) 0 = count w plain k 0 := by
  have hp : 0 < widthAt w plain k := by unfold widthAt; split <;> omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [count_succ, hn, Finset.sum_range_succ']
  unfold dc
  rw [Finset.sum_eq_zero fun d _ => if_neg (by omega)]
  simp

def RowOK (w plain k : Nat) (row : List Nat) : Prop :=
  row.length = 444 ∧ ∀ x, (hx : x < row.length) → row[x] = count w plain k x

theorem next_row {w plain k : Nat} {row : List Nat} (h : RowOK w plain k row) (hw : 1 < w) :
    RowOK w plain (k+1) (dpRow (widthAt w plain k) row) := by
  refine ⟨dpRow_length .., ?_⟩
  have get (i : Nat) (hi : i < 444) : row.toArray[i]! = count w plain k i := by
    rw [getElem!_pos _ _ (by simp [h.1, hi]), List.getElem_toArray]
    exact h.2 _ _
  intro x hx
  have hx' : x < 444 := by rwa [dpRow_length] at hx
  simp only [dpRow, List.getElem_tail]
  induction x with
  | zero =>
    rw [List.getElem_succ_scanl, List.getElem_scanl_zero, List.getElem_range,
      get 0 (by decide), if_pos (by unfold widthAt; split <;> omega), count_zero w plain k hw]
    simp
  | succ x ih =>
    rw [List.getElem_succ_scanl, List.getElem_range, ih (by omega) (by omega), get _ hx']
    have step := count_step w plain k x
    unfold dc at step
    split_ifs with hlt
    · rw [if_neg (by omega)] at step
      omega
    · rw [if_pos (by omega)] at step
      rw [get _ (by omega)]
      omega

/-- The suffix of length n has at most plain unshortened positions. -/
def widths (w plain n : Nat) : List Nat :=
  List.replicate (n - plain) (w - 1) ++ List.replicate (min n plain) w

theorem widths_length (w plain n : Nat) : (widths w plain n).length = n := by
  simp only [widths, List.length_append, List.length_replicate]; omega

theorem widths_succ (w plain n : Nat) :
    widths w plain (n+1) = widthAt w plain n :: widths w plain n := by
  unfold widths widthAt
  split_ifs with h
  · rw [show n+1-plain = 0 by omega, show n-plain = 0 by omega,
      min_eq_left (by omega), min_eq_left (by omega), List.replicate_succ]
    rfl
  · rw [show n+1-plain = n-plain+1 by omega, min_eq_right (by omega),
      min_eq_right (by omega), List.replicate_succ, List.cons_append]

theorem last_row {w : Nat} (hw : 1 < w) (plain n : Nat) :
    RowOK w plain n ((dpRows (widths w plain n)).getLastD []) := by
  induction n with
  | zero =>
    rw [show widths w plain 0 = [] by simp [widths]]
    change RowOK w plain 0 (1 :: List.replicate 443 0)
    refine ⟨by rw [List.length_cons, List.length_replicate], ?_⟩
    rintro (_|x) hx
    · rw [List.getElem_cons_zero, count, Nat.zero_sub, cntCut, cntW, if_pos rfl]
    · rw [List.getElem_cons_succ, List.getElem_replicate, count, Nat.zero_sub, cntCut, cntW, if_neg (by omega)]
  | succ n ih =>
    rw [widths_succ, dpRows]
    rw [List.getLastD_concat]
    exact next_row ih hw

end ShrincsGolfCandidate.S2769.Machine.WDp
