import ShrincsGolfCandidate.Bgs4.Machine.WidthHtRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
theorem actual : WidthVerifyInterface.HtRun := htRun WidthVerifyTree.subtree
theorem actualTight : HtTight 181263 454873 := htRunTight WidthVerifyTree.subtree
#print axioms actualTight
end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
