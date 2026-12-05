import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldTab
import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-!
# RHO-B1 · kernel evaluation of `S1_1`, `S1a_1`, `S2_4`, `SJts`, `SJtd`, `XAs`, `XAd`
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

set_option maxRecDepth 200000 in
theorem eS1_1 : bS1_1 natOps litTab = tkD180_S1_1 := by decide +kernel

set_option maxRecDepth 200000 in
theorem eS1a_1 : bS1a_1 natOps litTab = tkD180_S1a_1 := by decide +kernel

set_option maxRecDepth 200000 in
theorem eS2_4 : bS2_4 natOps litTab = tkD180_S2_4 := by decide +kernel

set_option maxRecDepth 200000 in
theorem eSJts : bSJts natOps litTab = tkD180_SJts := by decide +kernel

set_option maxRecDepth 200000 in
theorem eSJtd : bSJtd natOps litTab = tkD180_SJtd := by decide +kernel

set_option maxRecDepth 200000 in
theorem eXAs : bXAs natOps litTab = tkD180_XAs := by decide +kernel

set_option maxRecDepth 200000 in
theorem eXAd : bXAd natOps litTab = tkD180_XAd := by decide +kernel

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
