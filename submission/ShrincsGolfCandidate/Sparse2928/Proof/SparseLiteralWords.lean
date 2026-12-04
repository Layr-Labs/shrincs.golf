import ShrincsGolfCandidate.Sparse2928.Proof.SparseSlices
namespace ShrincsGolfCandidate.Sparse2928

/-- Evaluating the fixed integer input to one chunk avoids keeping the whole
antidiagonal enumeration alive while reducing its 76 exact integer moments. -/
def literalBatch (s : GuardShape) (words : List (List Nat)) : Int :=
  (words.map fun w=>packTerm s (fun j=>w.getD j.val 0)).sum

def wordSlice (s : GuardShape) (start count : Nat) :=
  (((RankedWords.enumerate s.caps s.weight).drop start).take count).map List.ofFn

theorem part_literal (s : GuardShape) (start count : Nat) :
    part s start count=literalBatch s (wordSlice s start count) := by
  unfold part literalBatch wordSlice packBatch
  rw [List.map_map]
  apply congrArg List.sum;apply List.map_congr_left;intro e _
  apply congrArg (packTerm s);funext j
  change e j=(List.ofFn e).getD j.val 0
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,Option.getD_some]

end ShrincsGolfCandidate.Sparse2928
