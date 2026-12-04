import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ000
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal12
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q000R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start0 : rangeCheck 0 1 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root0 : rootRaw 0 Data.p Data.a s10=0 := by decide +kernel
theorem replay_0 : inside 0=0 := by
  have ok:=setup12.down (by decide : 0≤12)
  let p:=bins 16 0
  let k:=kernels p 0
  have hp : WeightsCorrect 0 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 0≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 0 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start0 (by omega) (by omega))
  have run1:=mat_step (by decide : 0≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 0≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 0≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 0≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 0≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 0≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 0≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 0≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 0≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 0≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 0 p (bins 4 0) (iterate 0 p k 10 (termRows (bins 8 0) 0))=_
  change termRows (bins 8 0) 0=matrix 0 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root0
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_0

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q001R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start1 : rangeCheck 0 2 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root1 : rootRaw 1 Data.p Data.a s10=19026432202947620682 := by decide +kernel
theorem replay_1 : inside 1=19026432202947620682 := by
  have ok:=setup12.down (by decide : 1≤12)
  let p:=bins 16 1
  let k:=kernels p 1
  have hp : WeightsCorrect 1 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 1≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 1 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start1 (by omega) (by omega))
  have run1:=mat_step (by decide : 1≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 1≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 1≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 1≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 1≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 1≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 1≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 1≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 1≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 1≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 1 p (bins 4 1) (iterate 1 p k 10 (termRows (bins 8 1) 1))=_
  change termRows (bins 8 1) 1=matrix 1 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root1
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_1

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q002R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start2 : rangeCheck 0 3 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root2 : rootRaw 2 Data.p Data.a s10=4523097303024350290536971866 := by decide +kernel
theorem replay_2 : inside 2=4523097303024350290536971866 := by
  have ok:=setup12.down (by decide : 2≤12)
  let p:=bins 16 2
  let k:=kernels p 2
  have hp : WeightsCorrect 2 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 2≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 2 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start2 (by omega) (by omega))
  have run1:=mat_step (by decide : 2≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 2≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 2≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 2≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 2≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 2≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 2≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 2≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 2≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 2≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 2 p (bins 4 2) (iterate 2 p k 10 (termRows (bins 8 2) 2))=_
  change termRows (bins 8 2) 2=matrix 2 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root2
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_2

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q003R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start3 : rangeCheck 0 4 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root3 : rootRaw 3 Data.p Data.a s10=32440091553448784265858288194 := by decide +kernel
theorem replay_3 : inside 3=32440091553448784265858288194 := by
  have ok:=setup12.down (by decide : 3≤12)
  let p:=bins 16 3
  let k:=kernels p 3
  have hp : WeightsCorrect 3 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 3≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 3 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start3 (by omega) (by omega))
  have run1:=mat_step (by decide : 3≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 3≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 3≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 3≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 3≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 3≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 3≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 3≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 3≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 3≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 3 p (bins 4 3) (iterate 3 p k 10 (termRows (bins 8 3) 3))=_
  change termRows (bins 8 3) 3=matrix 3 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root3
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_3
