import ShrincsGolfCandidate.Sparse2928.Proof.NumericEnds
import ShrincsGolfCandidate.Sparse2928.Proof.NumericChunks
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

theorem dot_congr (n : Nat) (w f g : Nat→Nat) (h : ∀i<n,f i=g i) : dot n w f=dot n w g := by
  rw [dot_numeric,dot_numeric]
  apply list_sum_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

def rootRowOK (z : Nat) (a s sums : Vec) :=
  decide (dot (z+1) (word (a.getD z 0)) (word (s.getD z 0))=sums.getD z 0)
def rootLast (q : Nat) (p sums : Vec) := round2 (dot (q+1) (word (p.getD q 0)) (sums.getD · 0))

theorem root_rows (q : Nat) (p a s sums : Vec)
    (h : ∀ z≤q, rootRowOK z a s sums=true) : rootRaw q p a s=rootLast q p sums := by
  unfold rootRaw rootLast
  congr 1
  apply dot_congr
  intro i hi
  exact of_decide_eq_true (h i (by omega))
end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
