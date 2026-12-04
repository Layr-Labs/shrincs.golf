import ShrincsGolfCandidate.Sparse2928.Proof.SparseKernel
import ShrincsGolfCandidate.Sparse2928.Proof.NumericDP

/-! Interpretation and precision of the integer ceiling operations in the 224-bit evaluator. -/
namespace ShrincsGolfCandidate.Sparse2928.RationalUnits
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf divCeil_spec)
open scoped BigOperators
open Numeric

def interp (n : Nat) : ℚ := n / (unit : ℚ)

theorem unit_pos : (0:ℚ) < unit := by norm_num [unit]
@[simp] theorem interp_nonneg (n : Nat) : 0≤ interp n := by unfold interp;positivity

theorem interp_round (n : Nat) : (n:ℚ)/(unit:ℚ)/(unit:ℚ) ≤ interp (round n) :=
    div_le_div_of_nonneg_right (divCeil_spec n unit (by decide)) unit_pos.le

theorem interp_round2 (n : Nat) : (n:ℚ)/((unit:ℚ)*(unit:ℚ))/(unit:ℚ) ≤ interp (round2 n) := by
  have h:=div_le_div_of_nonneg_right (divCeil_spec n (unit*unit) (by decide)) unit_pos.le
  unfold interp round2
  change (n:ℚ)/((unit:ℚ)*(unit:ℚ))/(unit:ℚ) ≤ _
  exact_mod_cast (by simpa only [Nat.cast_mul] using h : (n:ℚ)/((unit:ℚ)*(unit:ℚ))/(unit:ℚ) ≤ (Bgs4.Security.BgsOccupancy.divCeil n (unit*unit):ℚ)/(unit:ℚ))

theorem chooseFast_eq (n k : Nat) : chooseFast n k=n.choose k := by
  induction k with
  | zero => simp [chooseFast]
  | succ k ih => simp [chooseFast,ih,←Nat.choose_succ_right_eq]

theorem bin_spec (d n k : Nat) (hd : 1≤d) (hk : k≤n) : binomPmf (1/(d:ℚ)) n k ≤ interp (bin d n k) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  rw [binomPmf_inv_eq d n k hk]
  unfold bin interp
  simp only [Nat.not_lt.mpr hk,↓reduceIte,chooseFast_eq,Nat.add_sub_cancel]
  rw [le_div_iff₀ unit_pos]
  have h:=divCeil_spec (unit*n.choose k*d^(n-k)) ((d+1)^n) (by positivity)
  push_cast at h ⊢
  change _ ≤ (Bgs4.Security.BgsOccupancy.divCeil (unit*n.choose k*d^(n-k)) ((d+1)^n):ℚ)
  exact le_trans (le_of_eq (by ring)) h

theorem tab_get {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (hi : i<n) (a : α) :
    (tab n f).getD i a=f i := by simp [tab,Array.getD,hi]

theorem read_bins (d q n k : Nat) (hn : n≤q) (hk : k≤n) : read (bins d q) n k=bin d n k := by
  simp only [Numeric.read,bins,tab_get _ _ _ (Nat.lt_succ_of_le hn),tab_get _ _ _ (Nat.lt_succ_of_le hk)]

theorem sum_eq (n : Nat) (f : Nat → Nat) : Numeric.sum n f=∑i∈Finset.range n,f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Numeric.sum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Finset.sum_range_succ] at ih ⊢;rw [ih]

theorem sum_mul_round {n : Nat} {x y : Nat → Nat} {f g : Nat → ℚ}
    (_hf : ∀ i<n, 0≤f i) (hg : ∀ i<n, 0≤g i)
    (hx : ∀ i<n, f i≤ interp (x i)) (hy : ∀ i<n, g i≤ interp (y i)) :
    (∑i∈Finset.range n, f i*g i) ≤ interp (round (Numeric.sum n (fun i=>x i*y i))) := by
  calc
    _ ≤ ∑i∈Finset.range n,interp (x i)*interp (y i) := by
      apply Finset.sum_le_sum;intro i hi;have hi:=Finset.mem_range.mp hi
      exact mul_le_mul (hx i hi) (hy i hi) (hg i hi) (interp_nonneg _)
    _ = _ := by
      unfold interp;rw [sum_eq,Nat.cast_sum,Finset.sum_div,Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _;push_cast;ring
    _ ≤ _ := interp_round _

end ShrincsGolfCandidate.Sparse2928.RationalUnits
