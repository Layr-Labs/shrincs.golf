import ShrincsGolfCandidate.Sparse2928.Proof.SparseScalarInside
import ShrincsGolfCandidate.Sparse2928.Proof.SparseInitialBody
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open _root_.ShrincsGolfCandidate.Sparse2928 (rowUpper)
variable {I : Type*} [Fintype I]

/-- The variable-depth named owner semantics instantiated with two upward-rounded
local tables is dominated by the finite ten-step integer recurrence. -/
theorem named_dominated (a : LocalPrices I) (mid : a.mid=rowUpper false)
    (last : a.ending=rowUpper true) (pos : Position) :
    namedBody (I:=I) pos≤RationalUnits.interp (Numeric.inside (Fintype.card I)) := by
  apply (named_le a pos).trans
  apply le_trans _ (positionScore_le_inside (Fintype.card I))
  have eq (rows : List Rounds) (z m : Nat) :
      bound (Fintype.card I) (lastUpper a) (rows.map fun _=>middleModel a) z m =
        _root_.ShrincsGolfCandidate.Sparse2928.score (Fintype.card I) rows.length z m := by
    induction rows generalizing z m with
    | nil => simp only [List.map_nil,bound,List.length_nil,_root_.ShrincsGolfCandidate.Sparse2928.score,lastUpper,last,terminalExact]
    | cons x xs ih =>
      simp only [List.map_cons,List.length_cons,bound,_root_.ShrincsGolfCandidate.Sparse2928.score]
      rw [show (middleModel a).upper=rowUpper false from mid]
      congr 1;funext z m;exact ih z m
  unfold score positionScore
  let q:=Fintype.card I
  have hh : bound q (lastUpper a) (allMiddle.map fun _=>middleModel a) = _root_.ShrincsGolfCandidate.Sparse2928.score q 10 := by
    funext z m;exact eq allMiddle z m
  change _ ≤ _
  dsimp only
  rw [hh]

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.named_dominated
