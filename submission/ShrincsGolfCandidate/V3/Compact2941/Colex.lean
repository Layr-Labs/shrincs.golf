/- The generic rank/bar decoder and its proofs below are reused from the 3,423-byte
   SHRINCS submission's BipCombinadic. The four-site, 54-block specialization follows unrank_spec. -/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ShrincsGolfCandidate.V3.Compact2941.Colex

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

/-- Four high portions from HT0 through HT3. `bars` orders them in the decoder’s
    internal order, starting at the most significant bar. -/
structure Highs where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  deriving DecidableEq, Repr

def bars (h : Highs) := [h.h3,h.h2,h.h1,h.h0]
def Fits (h : Highs) : Prop := (bars h).sum ≤ 54
instance (h : Highs) : Decidable (Fits h) := by unfold Fits; infer_instance

/-- Same colex formula as `counter_grid.py`, with the four original high coordinates. -/
theorem rank_formula (h : Highs) : rank (bars h) =
    h.h0 + (h.h0+h.h1+1).choose 2 + (h.h0+h.h1+h.h2+2).choose 3 +
      (h.h0+h.h1+h.h2+h.h3+3).choose 4 := by
  simp [bars,rank, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]


def limit := 424270

theorem shape : Nat.choose 58 4 = limit := by decide +kernel

theorem bounded (h : Highs) (hf : Fits h) : rank (bars h) < limit := by
  apply (rank_lt (bars h)).trans_le
  change ((bars h).sum+4).choose 4 ≤ limit
  exact (Nat.choose_le_choose 4 (Nat.add_le_add_right hf 4)).trans_eq shape

def decode (r : Nat) : Highs :=
  let xs := unrank 4 54 r
  ⟨xs.getD 3 0,xs.getD 2 0,xs.getD 1 0,xs.getD 0 0⟩

theorem decode_rank (h : Highs) (hf : Fits h) : decode (rank (bars h)) = h := by
  have t := unrank_rank (bars h) 54 hf
  change unrank 4 54 (rank (bars h)) = bars h at t
  rw [decode,t]
  rfl

theorem decode_spec (r : Nat) (hr : r<limit) : Fits (decode r) ∧ rank (bars (decode r))=r := by
  obtain ⟨len,fit,eq⟩ := unrank_spec 4 54 r (hr.trans_eq shape.symm)
  obtain ⟨d,c,b,a,values⟩ := List.length_eq_four.mp len
  rw [values] at fit eq
  simp only [decode,values]
  exact ⟨fit,eq⟩

end ShrincsGolfCandidate.V3.Compact2941.Colex
