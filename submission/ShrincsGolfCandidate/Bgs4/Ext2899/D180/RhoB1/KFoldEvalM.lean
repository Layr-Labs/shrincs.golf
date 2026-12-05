import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldTab
import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-!
# RHO-B1 · kernel evaluation of `M_tri` and `P11_tri` (`n1 ≤ n2 ∈ 1..7`)
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

set_option maxRecDepth 200000 in
theorem eMtri : bMtri natOps litTab = tkD180_M_tri := by decide +kernel

set_option maxRecDepth 200000 in
theorem eP11tri : bP11tri natOps litTab = tkD180_P11_tri := by decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
