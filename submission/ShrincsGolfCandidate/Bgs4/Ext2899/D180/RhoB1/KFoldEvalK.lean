import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldTab
import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-!
# RHO-B1 · kernel evaluation of `kXT_ok` (`d = 0..4`, `n = 1..7`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

set_option maxRecDepth 200000 in
theorem kXT_ok :
    (List.range 5).all (fun d => (List.range' 1 7).all fun n => decide (kXL natOps litTab d n = kXF d n)) = true := by
  decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
