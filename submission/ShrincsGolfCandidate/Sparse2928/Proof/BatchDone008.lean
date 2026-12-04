import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ008
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal36
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q032R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start32 : rangeCheck 0 33 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root32 : rootRaw 32 Data.p Data.a s10=1052707722627163731891994029242986084 := by decide +kernel
theorem replay_32 : inside 32=1052707722627163731891994029242986084 := by
  have ok:=setup36.down (by decide : 32≤36)
  let p:=bins 16 32
  let k:=kernels p 32
  have hp : WeightsCorrect 32 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 32≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 32 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start32 (by omega) (by omega))
  have run1:=mat_step (by decide : 32≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 32≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 32≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 32≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 32≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 32≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 32≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 32≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 32≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 32≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 32 p (bins 4 32) (iterate 32 p k 10 (termRows (bins 8 32) 32))=_
  change termRows (bins 8 32) 32=matrix 32 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root32
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_32

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q033R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start33 : rangeCheck 0 34 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root33 : rootRaw 33 Data.p Data.a s10=1439387535503269077752296006227068089 := by decide +kernel
theorem replay_33 : inside 33=1439387535503269077752296006227068089 := by
  have ok:=setup36.down (by decide : 33≤36)
  let p:=bins 16 33
  let k:=kernels p 33
  have hp : WeightsCorrect 33 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 33≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 33 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start33 (by omega) (by omega))
  have run1:=mat_step (by decide : 33≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 33≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 33≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 33≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 33≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 33≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 33≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 33≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 33≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 33≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 33 p (bins 4 33) (iterate 33 p k 10 (termRows (bins 8 33) 33))=_
  change termRows (bins 8 33) 33=matrix 33 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root33
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_33

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q034R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start34 : rangeCheck 0 35 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root34 : rootRaw 34 Data.p Data.a s10=1954087137868530712389729335215249381 := by decide +kernel
theorem replay_34 : inside 34=1954087137868530712389729335215249381 := by
  have ok:=setup36.down (by decide : 34≤36)
  let p:=bins 16 34
  let k:=kernels p 34
  have hp : WeightsCorrect 34 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 34≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 34 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start34 (by omega) (by omega))
  have run1:=mat_step (by decide : 34≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 34≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 34≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 34≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 34≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 34≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 34≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 34≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 34≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 34≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 34 p (bins 4 34) (iterate 34 p k 10 (termRows (bins 8 34) 34))=_
  change termRows (bins 8 34) 34=matrix 34 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root34
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_34

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q035R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start35 : rangeCheck 0 36 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root35 : rootRaw 35 Data.p Data.a s10=2634850361572983307373709701471014002 := by decide +kernel
theorem replay_35 : inside 35=2634850361572983307373709701471014002 := by
  have ok:=setup36.down (by decide : 35≤36)
  let p:=bins 16 35
  let k:=kernels p 35
  have hp : WeightsCorrect 35 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 35≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 35 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start35 (by omega) (by omega))
  have run1:=mat_step (by decide : 35≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 35≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 35≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 35≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 35≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 35≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 35≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 35≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 35≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 35≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 35 p (bins 4 35) (iterate 35 p k 10 (termRows (bins 8 35) 35))=_
  change termRows (bins 8 35) 35=matrix 35 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root35
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_35
