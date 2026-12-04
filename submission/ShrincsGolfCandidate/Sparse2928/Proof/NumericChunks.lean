import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
theorem concatenate {f : Nat→Bool} (a n m : Nat)
    (left : rangeCheck a n f=true) (right : rangeCheck (a+n) m f=true) :
    rangeCheck a (n+m) f=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi':=List.mem_range.mp hi
  by_cases h : i<n
  · apply checked_range left <;> omega
  · apply checked_range right <;> omega
end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
