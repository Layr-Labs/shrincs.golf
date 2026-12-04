import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ007
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal36
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q028R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start28 : rangeCheck 0 29 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root28 : rootRaw 28 Data.p Data.a s10=278190456613905998188726956932220176 := by decide +kernel
theorem replay_28 : inside 28=278190456613905998188726956932220176 := by
  have ok:=setup36.down (by decide : 28≤36)
  let p:=bins 16 28
  let k:=kernels p 28
  have hp : WeightsCorrect 28 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 28≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 28 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start28 (by omega) (by omega))
  have run1:=mat_step (by decide : 28≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 28≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 28≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 28≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 28≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 28≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 28≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 28≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 28≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 28≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 28 p (bins 4 28) (iterate 28 p k 10 (termRows (bins 8 28) 28))=_
  change termRows (bins 8 28) 28=matrix 28 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root28
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_28

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q029R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start29 : rangeCheck 0 30 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root29 : rootRaw 29 Data.p Data.a s10=392996446450293926287342710809882228 := by decide +kernel
theorem replay_29 : inside 29=392996446450293926287342710809882228 := by
  have ok:=setup36.down (by decide : 29≤36)
  let p:=bins 16 29
  let k:=kernels p 29
  have hp : WeightsCorrect 29 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 29≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 29 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start29 (by omega) (by omega))
  have run1:=mat_step (by decide : 29≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 29≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 29≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 29≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 29≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 29≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 29≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 29≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 29≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 29≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 29 p (bins 4 29) (iterate 29 p k 10 (termRows (bins 8 29) 29))=_
  change termRows (bins 8 29) 29=matrix 29 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root29
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_29

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q030R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start30 : rangeCheck 0 31 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root30 : rootRaw 30 Data.p Data.a s10=550295753657305030091786103699015562 := by decide +kernel
theorem replay_30 : inside 30=550295753657305030091786103699015562 := by
  have ok:=setup36.down (by decide : 30≤36)
  let p:=bins 16 30
  let k:=kernels p 30
  have hp : WeightsCorrect 30 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 30≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 30 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start30 (by omega) (by omega))
  have run1:=mat_step (by decide : 30≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 30≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 30≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 30≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 30≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 30≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 30≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 30≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 30≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 30≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 30 p (bins 4 30) (iterate 30 p k 10 (termRows (bins 8 30) 30))=_
  change termRows (bins 8 30) 30=matrix 30 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root30
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_30

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q031R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start31 : rangeCheck 0 32 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root31 : rootRaw 31 Data.p Data.a s10=764139042687082124736957197695490720 := by decide +kernel
theorem replay_31 : inside 31=764139042687082124736957197695490720 := by
  have ok:=setup36.down (by decide : 31≤36)
  let p:=bins 16 31
  let k:=kernels p 31
  have hp : WeightsCorrect 31 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 31≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 31 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start31 (by omega) (by omega))
  have run1:=mat_step (by decide : 31≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 31≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 31≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 31≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 31≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 31≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 31≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 31≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 31≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 31≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 31 p (bins 4 31) (iterate 31 p k 10 (termRows (bins 8 31) 31))=_
  change termRows (bins 8 31) 31=matrix 31 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root31
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_31
