import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ShrincsGolfCandidate.Wct5.CounterGrid

/-- The most significant gap comes first. The largest bar follows all the smaller gaps. -/
def rank : List Nat → Nat
  | [] => 0
  | x :: xs => (x + xs.sum + xs.length).choose (xs.length+1) + rank xs

def bar (k bound r : Nat) : Nat := Nat.findGreatest (fun b => b.choose (k+1) ≤ r) (bound+k)

/-- Remove the largest bar, and repeat within the remaining prefix. -/
def unrank : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, bound, r =>
    let b := bar k bound r
    let xs := unrank k (b-k) (r-b.choose (k+1))
    (b-k-xs.sum) :: xs

theorem rank_lt (xs : List Nat) : rank xs < (xs.sum+xs.length).choose xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [rank, List.sum_cons, List.length_cons]
    rw [show x + xs.sum + (xs.length+1) = (x + xs.sum + xs.length)+1 by omega, Nat.choose_succ_succ']
    have hk := Nat.choose_le_choose xs.length (show xs.sum+xs.length ≤ x+xs.sum+xs.length by omega)
    omega

private theorem bar_of_rank (x bound : Nat) (xs : List Nat) (fit : x + xs.sum ≤ bound) :
    bar xs.length bound (rank (x::xs)) = x+xs.sum+xs.length := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by omega, fun _ => by simp [rank], ?_⟩
  intro n hlt _ hn
  have hmono := Nat.choose_le_choose (xs.length+1) (show (x+xs.sum+xs.length)+1 ≤ n by omega)
  rw [Nat.choose_succ_succ'] at hmono
  have hsum := Nat.choose_le_choose xs.length (show xs.sum+xs.length ≤ x+xs.sum+xs.length by omega)
  have htail := rank_lt xs
  change n.choose (xs.length+1) ≤ (x+xs.sum+xs.length).choose (xs.length+1) + rank xs at hn
  omega

theorem unrank_rank (xs : List Nat) (bound : Nat) (fit : xs.sum ≤ bound) :
    unrank xs.length bound (rank xs) = xs := by
  induction xs generalizing bound with
  | nil => rfl
  | cons x xs ih =>
    change x + xs.sum ≤ bound at fit
    rw [List.length_cons, unrank, bar_of_rank x bound xs fit]
    simp only [rank, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    rw [ih (x+xs.sum) (by omega)]
    simp

theorem bar_bounds (k bound r : Nat) (hr : r < (bound+(k+1)).choose (k+1)) :
    k ≤ bar k bound r ∧ bar k bound r ≤ bound+k ∧
    (bar k bound r).choose (k+1) ≤ r ∧ r - (bar k bound r).choose (k+1) < (bar k bound r).choose k := by
  have start : k.choose (k+1) ≤ r := by simp
  have cap : k ≤ bound+k := by omega
  have hmin := Nat.le_findGreatest (P := fun b => b.choose (k+1) ≤ r) cap start
  have hmax := Nat.findGreatest_le (P := fun b => b.choose (k+1) ≤ r) (bound+k)
  have hspec := Nat.findGreatest_spec (P := fun b => b.choose (k+1) ≤ r) cap start
  have hn : r < (bar k bound r+1).choose (k+1) := by
    by_cases h : bar k bound r < bound+k
    · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun b => b.choose (k+1) ≤ r)
        (Nat.lt_succ_self (bar k bound r)) (by omega : bar k bound r + 1 ≤ bound+k))
    · have eq : bar k bound r = bound+k := Nat.le_antisymm hmax (Nat.le_of_not_gt h)
      simpa only [eq,Nat.add_assoc] using hr
  rw [Nat.choose_succ_succ'] at hn
  change (bar k bound r).choose (k+1) ≤ r at hspec
  exact ⟨hmin,hmax,hspec,by omega⟩

theorem unrank_sum_le (k bound r : Nat) : (unrank k bound r).sum ≤ bound := by
  induction k generalizing bound r with
  | zero => simp [unrank]
  | succ k ih =>
    let b := bar k bound r
    let xs := unrank k (b-k) (r-b.choose (k+1))
    have hs : xs.sum ≤ b-k := ih _ _
    have hb : b ≤ bound+k := Nat.findGreatest_le _
    change ((b-k-xs.sum)::xs).sum ≤ bound
    simp only [List.sum_cons]; omega

theorem unrank_spec (k bound r : Nat) (hr : r < (bound+k).choose k) :
    (unrank k bound r).length = k ∧ (unrank k bound r).sum ≤ bound ∧ rank (unrank k bound r) = r := by
  induction k generalizing bound r with
  | zero => simp at hr; simp [unrank,rank,hr]
  | succ k ih =>
    let b := bar k bound r
    obtain ⟨hmin,hmax,hlo,hrem⟩ := bar_bounds k bound r hr
    change k ≤ b at hmin
    change b ≤ bound+k at hmax
    change b.choose (k+1) ≤ r at hlo
    change r - b.choose (k+1) < b.choose k at hrem
    have eq : b-k+k = b := by omega
    have h := ih (b-k) (r-b.choose (k+1)) (by rwa [eq])
    let xs := unrank k (b-k) (r-b.choose (k+1))
    change xs.length = k ∧ xs.sum ≤ b-k ∧ rank xs = r-b.choose (k+1) at h
    change ((b-k-xs.sum)::xs).length = k+1 ∧ ((b-k-xs.sum)::xs).sum ≤ bound ∧ rank ((b-k-xs.sum)::xs) = r
    obtain ⟨hxlen, hxsum, hxrank⟩ := h
    refine ⟨by simp [hxlen], ?_, ?_⟩
    · simp only [List.sum_cons]; omega
    · rw [rank, hxlen, hxrank, show b-k-xs.sum+xs.sum+k = b by omega]
      omega

end ShrincsGolfCandidate.Wct5.CounterGrid
