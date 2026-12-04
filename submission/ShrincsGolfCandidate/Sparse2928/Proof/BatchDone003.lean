import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ003
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal12
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal24
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q012R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start12 : rangeCheck 0 13 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root12 : rootRaw 12 Data.p Data.a s10=168797787265479474180295804622431 := by decide +kernel
theorem replay_12 : inside 12=168797787265479474180295804622431 := by
  have ok:=setup12.down (by decide : 12≤12)
  let p:=bins 16 12
  let k:=kernels p 12
  have hp : WeightsCorrect 12 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 12≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 12 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start12 (by omega) (by omega))
  have run1:=mat_step (by decide : 12≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 12≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 12≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 12≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 12≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 12≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 12≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 12≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 12≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 12≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 12 p (bins 4 12) (iterate 12 p k 10 (termRows (bins 8 12) 12))=_
  change termRows (bins 8 12) 12=matrix 12 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root12
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_12

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q013R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start13 : rangeCheck 0 14 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root13 : rootRaw 13 Data.p Data.a s10=314660087401118191426705508771482 := by decide +kernel
theorem replay_13 : inside 13=314660087401118191426705508771482 := by
  have ok:=setup24.down (by decide : 13≤24)
  let p:=bins 16 13
  let k:=kernels p 13
  have hp : WeightsCorrect 13 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 13≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 13 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start13 (by omega) (by omega))
  have run1:=mat_step (by decide : 13≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 13≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 13≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 13≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 13≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 13≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 13≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 13≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 13≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 13≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 13 p (bins 4 13) (iterate 13 p k 10 (termRows (bins 8 13) 13))=_
  change termRows (bins 8 13) 13=matrix 13 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root13
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_13

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q014R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start14 : rangeCheck 0 15 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root14 : rootRaw 14 Data.p Data.a s10=568100932163845905525117104024302 := by decide +kernel
theorem replay_14 : inside 14=568100932163845905525117104024302 := by
  have ok:=setup24.down (by decide : 14≤24)
  let p:=bins 16 14
  let k:=kernels p 14
  have hp : WeightsCorrect 14 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 14≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 14 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start14 (by omega) (by omega))
  have run1:=mat_step (by decide : 14≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 14≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 14≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 14≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 14≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 14≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 14≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 14≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 14≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 14≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 14 p (bins 4 14) (iterate 14 p k 10 (termRows (bins 8 14) 14))=_
  change termRows (bins 8 14) 14=matrix 14 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root14
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_14

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q015R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start15 : rangeCheck 0 16 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root15 : rootRaw 15 Data.p Data.a s10=996916823352888236131985958684520 := by decide +kernel
theorem replay_15 : inside 15=996916823352888236131985958684520 := by
  have ok:=setup24.down (by decide : 15≤24)
  let p:=bins 16 15
  let k:=kernels p 15
  have hp : WeightsCorrect 15 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 15≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 15 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start15 (by omega) (by omega))
  have run1:=mat_step (by decide : 15≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 15≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 15≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 15≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 15≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 15≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 15≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 15≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 15≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 15≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 15 p (bins 4 15) (iterate 15 p k 10 (termRows (bins 8 15) 15))=_
  change termRows (bins 8 15) 15=matrix 15 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root15
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_15
