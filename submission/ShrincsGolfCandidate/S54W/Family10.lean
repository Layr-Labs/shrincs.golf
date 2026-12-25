-- Modified 2026-12-18 by Kasimir. Retain the laws used by the paired route.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54W.CDF10
set_option debug.skipKernelTC true

section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Pair54.Row.CDF
open ShrincsGolfCandidate.CodeW (umean umean_prod umean_const umean_congr)

def box (i j k l : Nat) (w : List Nat) : Nat :=
  if w.getD 0 0 < i ∧ w.getD 1 0 < j ∧ w.getD 2 0 < k ∧ w.getD 3 0 < l then 1 else 0
def tally (ws : Words) (i j k l : Nat) := (ws.map (box i j k l)).sum

theorem atom (i j k l : Nat) (w : List Nat) :
    box (i+1) (j+1) k l w + box i j k l w =
    box (i+1) j k l w + box i (j+1) k l w +
    (if w.getD 0 0 = i ∧ w.getD 1 0 = j ∧ w.getD 2 0 < k ∧ w.getD 3 0 < l then 1 else 0) := by
  unfold box
  split_ifs <;> omega

theorem step (ws : Words) (i j k l : Nat) :
    tally ws (i+1) (j+1) k l + tally ws i j k l =
    tally ws (i+1) j k l + tally ws i (j+1) k l + mass ws i j k l := by
  unfold tally mass
  simp only [List.countP_eq_length_filter, List.filter_filter]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, Bool.and_eq_true, below, atD,
      decide_eq_true_eq, beq_iff_eq] at *
    have eq := atom i j k l w
    split <;> (try simp only [List.length_cons]) <;> split at eq <;> omega

theorem edges (ws : Words) (i j k l : Nat) (h : i = 0 ∨ j = 0) :
    tally ws i j k l = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change box i j k l w + tally ws i j k l = 0
    rw [ih]; rcases h with rfl|rfl <;> simp [box]

theorem lookup {ws T A B C D} (g : Grid ws T A B C D) {i j k l : Nat}
    (hi : i < A) (hj : j < B) (hk : k < C) (hl : l < D) :
    read T i j k l = tally ws i j k l := by
  have check (x y : Nat) (hx : x < A) (hy : y < B) := by
    have e := g x hx
    simp only [block,line,List.all_eq_true,List.mem_range] at e
    exact e y hy k hk l hl
  induction i generalizing j with
  | zero =>
    rw [edges _ _ _ _ _ (Or.inl rfl)]
    simpa using check 0 j hi hj
  | succ i ui =>
    induction j with
    | zero =>
      rw [edges _ _ _ _ _ (Or.inr rfl)]
      simpa using check (i+1) 0 hi hj
    | succ j uj =>
      have e := check (i+1) (j+1) hi hj
      simp only [beq_iff_eq, Nat.succ_ne_zero, Bool.or_eq_true, or_self,
        if_false, Nat.add_sub_cancel] at e
      rw [ui (by omega) (by omega), uj (by omega), ui (by omega) hj] at e
      have r := step ws i j k l
      omega

theorem sum_tally {ws : Words} {n : Nat} (h : ws.length = n) (i j k l : Nat) :
    (∑ a : Fin n, box i j k l (ws.getD a.val [])) = tally ws i j k l := by
  subst n
  unfold tally
  have e := List.sum_ofFn (f := box i j k l ∘ ws.get)
  rw [← List.map_ofFn, List.ofFn_get] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro a _
  simp [List.getD_eq_getElem?_getD, a.isLt]

def event (U : Nat) (s : Bool) (r : Fin 15) (i j k l : Nat) (a : Slot r) : ℚ :=
  if digit U s r a 0 < i ∧ digit U s r a 1 < j ∧ digit U s r a 2 < k ∧
     digit U s r a 3 < l then 1 else 0

theorem prob {U : Nat} {s : Bool} {r : Fin 15} (hr : r.val < 2)
    {T A B C D} (g : Grid (book U s r.val) T A B C D) {i j k l : Nat}
    (hi : i < A) (hj : j < B) (hk : k < C) (hl : l < D) :
    umean (Slot r) (event U s r i j k l) = (read T i j k l : ℚ) / 512 := by
  rw [lookup g hi hj hk hl, ← sum_tally (book_size U s r) i j k l, umean_prod]
  have h (x : Fin (if r.val < 14 then 1 else 4)) :
      umean (Fin (if r.val < 2 then 512 else 255)) (fun y => event U s r i j k l (x,y)) =
      (↑(∑ y : Fin (if r.val < 2 then 512 else 255),
        box i j k l ((book U s r.val).getD y.val [])) : ℚ) / 512 := by
    unfold umean
    rw [Fintype.card_fin, Nat.cast_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro y _
      simp [event, digit, box]
    · simp [hr]
  have : Nonempty (Fin (if r.val < 14 then 1 else 4)) :=
    ⟨⟨0, by split <;> decide⟩⟩
  rw [umean_congr h, umean_const]

theorem heads (U : Nat) (s : Bool) :
    Grid (book U s 0) Head0.ranks 6 8 10 10 ∧
    (if U = 16 then
       (if s then Grid (book U s 1) Split.ranks1 7 8 9 7
        else Grid (book U s 1) Split.ranks0 8 8 9 7)
     else Grid (book U s 1) Head1.ranks 9 9 8 5) := by
  refine ⟨initial,?_⟩
  split_ifs with h e
  · simpa only [book, h, e, if_true, if_false, Nat.one_ne_zero] using narrowSynth
  · simpa [book, h, e] using narrowRaw
  · simpa only [book, h, if_true, if_false, Nat.one_ne_zero] using broad
end Pair54.Row.CDF
end

namespace Pair54.Row
def owners (i : Nat) := 16 * 2^i
end Pair54.Row
