import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerScope
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame UpperSecurity
theorem actual_width (q : Query) (f : UpperSecurity.Fields) (b : Bool)
    (field : UpperSecurity.extractHeader q=f) (value : fieldWide f=b) : wideOutput q=b :=
  (congrArg fieldWide field).trans value

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
