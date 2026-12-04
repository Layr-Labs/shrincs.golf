import ShrincsGolfCandidate.Sparse2928.Proof.SparseScalarStep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseHistory
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (average average_eq_sum_binom average_const)
open Numeric RationalUnits
open scoped BigOperators

noncomputable def score (q : Nat) : Nat → Nat → Nat → ℚ
  | 0,_,m=>terminalExact m
  | n+1,z,m=>kernel q z m (rowUpper false) (score q n)

theorem score_nonnegative (q n z m : Nat) : 0≤score q n z m := by
  induction n generalizing z m with
  | zero => unfold score terminalExact;apply Finset.sum_nonneg;intro v _;exact mul_nonneg (bin_nonneg 8 _ _ (by decide)) (upper_nonneg _ _ _)
  | succ n ih => exact kernel_nonneg q z m (rowUpper false) (score q n) (upper_nonneg false) ih

theorem iterate_push (q : Nat) (p : Mat) (k : Tensor) (n : Nat) (old : Mat) :
    iterate q p k (n+1) old=step q p k (iterate q p k n old) := by
  induction n generalizing old with
  | zero => rfl
  | succ n ih => exact ih (step q p k old)

theorem score_dominated (q n : Nat) : ∀ z m, m≤z → z≤q →
    score q n z m ≤ interp (Numeric.read (iterate q (bins 16 q) (kernels (bins 16 q) q) n (termRows (bins 8 q) q)) z m) := by
  induction n with
  | zero => intro z m hm hz;exact terminal_bound q z m hz hm
  | succ n ih =>
    intro z m hm hz;rw [iterate_push];exact one_step q _ (score q n) (score_nonnegative q n) ih z m hz hm

noncomputable def positionScore (q : Nat) : ℚ :=
  average (1/16) q (fun z=>average (1/4) z (score q 10 z))

theorem positionScore_le_inside (q : Nat) : positionScore q ≤ interp (inside q) := by
  let old:=iterate q (bins 16 q) (kernels (bins 16 q) q) 10 (termRows (bins 8 q) q)
  unfold positionScore inside initial
  rw [average_eq_sum_binom]
  apply sum_cube
  intro z hz
  rw [average_eq_sum_binom,Finset.mul_sum]
  rw [sum_eq,Nat.cast_sum,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum;intro m hm
  have h0:=Finset.mem_range.mp hm
  have h1:=bin_read_bound 16 q q z (by decide) le_rfl
  have h2:=bin_read_bound 4 q z m (by decide) (by omega)
  have h3:=score_dominated q 10 z m (by omega) (by omega)
  have h4:=mul_le_mul h1 (mul_le_mul h2 h3 (score_nonnegative q 10 z m) (interp_nonneg _))
    (mul_nonneg (bin_nonneg 4 z m (by decide)) (score_nonnegative q 10 z m)) (interp_nonneg _)
  calc
    _ ≤ _ := h4
    _ = _ := by unfold interp;push_cast;ring

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.positionScore_le_inside
