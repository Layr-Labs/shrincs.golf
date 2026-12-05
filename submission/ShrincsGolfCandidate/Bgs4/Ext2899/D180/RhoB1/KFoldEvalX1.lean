import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldTab
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFoldPack
import ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

/-!
# RHO-B1 · packed kernel evaluation of `Xts` and `Xtd` rows [1, 2, 3, 4]
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180

set_option maxRecDepth 200000 in
theorem tXts_1 :
    (List.range' 1 7).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 1 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_1 : bXtsRowL natOps kXF 1 = tkD180_Xts_tri.getD 0 [] :=
  (bXtsRowL_packed kXF 1 tXts_1).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_1 :
    (List.range' 1 7).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 1 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_1 : bXtdRowL natOps kXF 1 = tkD180_Xtd_tri.getD 0 [] :=
  (bXtdRowL_packed kXF 1 tXtd_1).trans (by decide +kernel)
set_option maxRecDepth 200000 in
theorem tXts_2 :
    (List.range' 2 6).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 2 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_2 : bXtsRowL natOps kXF 2 = tkD180_Xts_tri.getD 1 [] :=
  (bXtsRowL_packed kXF 2 tXts_2).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_2 :
    (List.range' 2 6).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 2 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_2 : bXtdRowL natOps kXF 2 = tkD180_Xtd_tri.getD 1 [] :=
  (bXtdRowL_packed kXF 2 tXtd_2).trans (by decide +kernel)
set_option maxRecDepth 200000 in
theorem tXts_3 :
    (List.range' 3 5).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 3 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_3 : bXtsRowL natOps kXF 3 = tkD180_Xts_tri.getD 2 [] :=
  (bXtsRowL_packed kXF 3 tXts_3).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_3 :
    (List.range' 3 5).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 3 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_3 : bXtdRowL natOps kXF 3 = tkD180_Xtd_tri.getD 2 [] :=
  (bXtdRowL_packed kXF 3 tXtd_3).trans (by decide +kernel)
set_option maxRecDepth 200000 in
theorem tXts_4 :
    (List.range' 4 4).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) kXF 4 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtsRow_4 : bXtsRowL natOps kXF 4 = tkD180_Xts_tri.getD 3 [] :=
  (bXtsRowL_packed kXF 4 tXts_4).trans (by decide +kernel)

set_option maxRecDepth 200000 in
theorem tXtd_4 :
    (List.range' 4 4).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) kXF 4 n2 < WX)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem eXtdRow_4 : bXtdRowL natOps kXF 4 = tkD180_Xtd_tri.getD 3 [] :=
  (bXtdRowL_packed kXF 4 tXtd_4).trans (by decide +kernel)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
