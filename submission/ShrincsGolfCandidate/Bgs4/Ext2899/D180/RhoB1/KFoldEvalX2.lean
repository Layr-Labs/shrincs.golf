import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldTab
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldPack
import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-!
# RHO-B1 · packed kernel evaluation of `Xts` and `Xtd` rows [5, 6, 7]
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

set_option maxRecDepth 200000 in
theorem tXts_5 :
    (List.range' 5 3).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 5 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_5 : bXtsRowL natOps kXF 5 = tkD180_Xts_tri.getD 4 [] :=
  (bXtsRowL_packed kXF 5 tXts_5).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_5 :
    (List.range' 5 3).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 5 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_5 : bXtdRowL natOps kXF 5 = tkD180_Xtd_tri.getD 4 [] :=
  (bXtdRowL_packed kXF 5 tXtd_5).trans (by decide +kernel)
set_option maxRecDepth 200000 in
theorem tXts_6 :
    (List.range' 6 2).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 6 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_6 : bXtsRowL natOps kXF 6 = tkD180_Xts_tri.getD 5 [] :=
  (bXtsRowL_packed kXF 6 tXts_6).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_6 :
    (List.range' 6 2).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 6 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_6 : bXtdRowL natOps kXF 6 = tkD180_Xtd_tri.getD 5 [] :=
  (bXtdRowL_packed kXF 6 tXtd_6).trans (by decide +kernel)
set_option maxRecDepth 200000 in
theorem tXts_7 :
    (List.range' 7 1).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 7 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_7 : bXtsRowL natOps kXF 7 = tkD180_Xts_tri.getD 6 [] :=
  (bXtsRowL_packed kXF 7 tXts_7).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_7 :
    (List.range' 7 1).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 7 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_7 : bXtdRowL natOps kXF 7 = tkD180_Xtd_tri.getD 6 [] :=
  (bXtdRowL_packed kXF 7 tXtd_7).trans (by decide +kernel)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
