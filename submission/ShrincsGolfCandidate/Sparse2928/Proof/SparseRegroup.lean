import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnits
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf average average_eq_sum_binom)
open scoped BigOperators

private theorem pmf_oob (p : ℚ) {n k : Nat} (h : n<k) : binomPmf p n k=0 := by simp [binomPmf,Nat.choose_eq_zero_of_lt h]

/-- Replace a shift of a binomial law by its zero-extended parent coordinate.
The finite end points are explicit, including bins outside their true support. -/
theorem shift_pmf (p : ℚ) (v a z : Nat) (hv : v+a≤z) (f : Nat → ℚ) :
    (∑ i∈Finset.range (a+1),binomPmf p a i * f (v+i))=
      ∑ j∈Finset.range (z+1),if v≤j then binomPmf p a (j-v)*f j else 0 := by
  let J:=(Finset.range (z+1)).filter fun j=>v≤j ∧ j-v≤a
  calc
    _ = ∑ j∈J,binomPmf p a (j-v)*f j := by
      apply Finset.sum_nbij' (fun i=>v+i) (fun j=>j-v)
      · intro i hi
        simp only [J,Finset.mem_filter,Finset.mem_range] at *;omega
      · intro j hj
        simp only [J,Finset.mem_filter,Finset.mem_range] at *;omega
      · intro i _;omega
      · intro j hj;simp only [J,Finset.mem_filter,Finset.mem_range] at hj;omega
      · intro i _;simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl;intro j _
      by_cases hvj : v≤j <;> by_cases hja : j-v≤a <;> simp [hvj,hja]
      exact Or.inl (pmf_oob p (Nat.lt_of_not_ge hja))

noncomputable def midCoeff (z m j : Nat) (F : Nat → Nat → ℚ) : ℚ :=
  ∑ v∈Finset.range (m+1),if v≤j then binomPmf (1/16) m v * F m v * binomPmf (1/16) (z-m) (j-v) else 0

/-- Exact distributive regrouping corresponding to the evaluator's two matrix
multiplications. j is the count of hits amongst histories already matching the recent owner. -/
theorem kernel_regroup (q z m : Nat) (hm : m≤z) (F N : Nat → Nat → ℚ) :
    kernel q z m F N=∑ j∈Finset.range (z+1),midCoeff z m j F *
      average (1/16) (q-z) (fun b=>N (j+b) j) := by
  let R:=fun j=>average (1/16) (q-z) (fun b=>N (j+b) j)
  unfold kernel midCoeff
  change (∑ v∈Finset.range (m+1),_ * average (1/16) (z-m) (fun a=>R (v+a))) = _
  have shift (v : Nat) (hv : v∈Finset.range (m+1)) :
      average (1/16) (z-m) (fun a=>R (v+a))=∑ j∈Finset.range (z+1),
      if v≤j then binomPmf (1/16) (z-m) (j-v)*R j else 0 := by
    rw [average_eq_sum_binom];apply shift_pmf;have := Finset.mem_range.mp hv;omega
  calc
    _ = ∑ v∈Finset.range (m+1),∑ j∈Finset.range (z+1), (binomPmf (1/16) m v*F m v)*
        (if v≤j then binomPmf (1/16) (z-m) (j-v)*R j else 0) := by
      apply Finset.sum_congr rfl;intro v hv;rw [shift v hv,Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro v _
      by_cases h : v≤j <;> simp [h,R,mul_assoc]

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.kernel_regroup
