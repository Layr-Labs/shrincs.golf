import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ002
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal12
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q008R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start8 : rangeCheck 0 9 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root8 : rootRaw 8 Data.p Data.a s10=9136217171266238229650610408331 := by decide +kernel
theorem replay_8 : inside 8=9136217171266238229650610408331 := by
  have ok:=setup12.down (by decide : 8≤12)
  let p:=bins 16 8
  let k:=kernels p 8
  have hp : WeightsCorrect 8 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 8≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 8 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start8 (by omega) (by omega))
  have run1:=mat_step (by decide : 8≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 8≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 8≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 8≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 8≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 8≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 8≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 8≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 8≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 8≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 8 p (bins 4 8) (iterate 8 p k 10 (termRows (bins 8 8) 8))=_
  change termRows (bins 8 8) 8=matrix 8 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root8
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_8

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q009R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start9 : rangeCheck 0 10 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root9 : rootRaw 9 Data.p Data.a s10=20477171632278188059146097673600 := by decide +kernel
theorem replay_9 : inside 9=20477171632278188059146097673600 := by
  have ok:=setup12.down (by decide : 9≤12)
  let p:=bins 16 9
  let k:=kernels p 9
  have hp : WeightsCorrect 9 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 9≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 9 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start9 (by omega) (by omega))
  have run1:=mat_step (by decide : 9≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 9≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 9≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 9≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 9≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 9≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 9≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 9≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 9≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 9≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 9 p (bins 4 9) (iterate 9 p k 10 (termRows (bins 8 9) 9))=_
  change termRows (bins 8 9) 9=matrix 9 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root9
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_9

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q010R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start10 : rangeCheck 0 11 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root10 : rootRaw 10 Data.p Data.a s10=43325939856401893395063366846412 := by decide +kernel
theorem replay_10 : inside 10=43325939856401893395063366846412 := by
  have ok:=setup12.down (by decide : 10≤12)
  let p:=bins 16 10
  let k:=kernels p 10
  have hp : WeightsCorrect 10 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 10≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 10 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start10 (by omega) (by omega))
  have run1:=mat_step (by decide : 10≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 10≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 10≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 10≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 10≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 10≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 10≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 10≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 10≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 10≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 10 p (bins 4 10) (iterate 10 p k 10 (termRows (bins 8 10) 10))=_
  change termRows (bins 8 10) 10=matrix 10 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root10
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_10

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q011R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start11 : rangeCheck 0 12 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root11 : rootRaw 11 Data.p Data.a s10=87320740191463995093095389228976 := by decide +kernel
theorem replay_11 : inside 11=87320740191463995093095389228976 := by
  have ok:=setup12.down (by decide : 11≤12)
  let p:=bins 16 11
  let k:=kernels p 11
  have hp : WeightsCorrect 11 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 11≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 11 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start11 (by omega) (by omega))
  have run1:=mat_step (by decide : 11≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 11≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 11≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 11≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 11≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 11≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 11≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 11≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 11≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 11≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 11 p (bins 4 11) (iterate 11 p k 10 (termRows (bins 8 11) 11))=_
  change termRows (bins 8 11) 11=matrix 11 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root11
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_11
