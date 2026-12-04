import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ001
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal12
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q004R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start4 : rangeCheck 0 5 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root4 : rootRaw 4 Data.p Data.a s10=143086357652405886735562657958 := by decide +kernel
theorem replay_4 : inside 4=143086357652405886735562657958 := by
  have ok:=setup12.down (by decide : 4≤12)
  let p:=bins 16 4
  let k:=kernels p 4
  have hp : WeightsCorrect 4 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 4≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 4 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start4 (by omega) (by omega))
  have run1:=mat_step (by decide : 4≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 4≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 4≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 4≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 4≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 4≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 4≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 4≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 4≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 4≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 4 p (bins 4 4) (iterate 4 p k 10 (termRows (bins 8 4) 4))=_
  change termRows (bins 8 4) 4=matrix 4 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root4
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_4

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q005R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start5 : rangeCheck 0 6 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root5 : rootRaw 5 Data.p Data.a s10=492982191451470183994451678838 := by decide +kernel
theorem replay_5 : inside 5=492982191451470183994451678838 := by
  have ok:=setup12.down (by decide : 5≤12)
  let p:=bins 16 5
  let k:=kernels p 5
  have hp : WeightsCorrect 5 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 5≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 5 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start5 (by omega) (by omega))
  have run1:=mat_step (by decide : 5≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 5≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 5≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 5≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 5≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 5≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 5≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 5≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 5≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 5≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 5 p (bins 4 5) (iterate 5 p k 10 (termRows (bins 8 5) 5))=_
  change termRows (bins 8 5) 5=matrix 5 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root5
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_5

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q006R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start6 : rangeCheck 0 7 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root6 : rootRaw 6 Data.p Data.a s10=1449185454888275655723212826571 := by decide +kernel
theorem replay_6 : inside 6=1449185454888275655723212826571 := by
  have ok:=setup12.down (by decide : 6≤12)
  let p:=bins 16 6
  let k:=kernels p 6
  have hp : WeightsCorrect 6 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 6≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 6 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start6 (by omega) (by omega))
  have run1:=mat_step (by decide : 6≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 6≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 6≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 6≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 6≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 6≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 6≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 6≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 6≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 6≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 6 p (bins 4 6) (iterate 6 p k 10 (termRows (bins 8 6) 6))=_
  change termRows (bins 8 6) 6=matrix 6 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root6
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_6

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q007R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start7 : rangeCheck 0 8 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root7 : rootRaw 7 Data.p Data.a s10=3801143268897448784266486217841 := by decide +kernel
theorem replay_7 : inside 7=3801143268897448784266486217841 := by
  have ok:=setup12.down (by decide : 7≤12)
  let p:=bins 16 7
  let k:=kernels p 7
  have hp : WeightsCorrect 7 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 7≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 7 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start7 (by omega) (by omega))
  have run1:=mat_step (by decide : 7≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 7≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 7≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 7≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 7≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 7≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 7≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 7≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 7≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 7≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 7 p (bins 4 7) (iterate 7 p k 10 (termRows (bins 8 7) 7))=_
  change termRows (bins 8 7) 7=matrix 7 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root7
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_7
