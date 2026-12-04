import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ004
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal24
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q016R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start16 : rangeCheck 0 17 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root16 : rootRaw 16 Data.p Data.a s10=1705383295122024642713467743204379 := by decide +kernel
theorem replay_16 : inside 16=1705383295122024642713467743204379 := by
  have ok:=setup24.down (by decide : 16≤24)
  let p:=bins 16 16
  let k:=kernels p 16
  have hp : WeightsCorrect 16 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 16≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 16 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start16 (by omega) (by omega))
  have run1:=mat_step (by decide : 16≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 16≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 16≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 16≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 16≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 16≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 16≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 16≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 16≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 16≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 16 p (bins 4 16) (iterate 16 p k 10 (termRows (bins 8 16) 16))=_
  change termRows (bins 8 16) 16=matrix 16 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root16
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_16

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q017R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start17 : rangeCheck 0 18 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root17 : rootRaw 17 Data.p Data.a s10=2850968772834917838203258060463727 := by decide +kernel
theorem replay_17 : inside 17=2850968772834917838203258060463727 := by
  have ok:=setup24.down (by decide : 17≤24)
  let p:=bins 16 17
  let k:=kernels p 17
  have hp : WeightsCorrect 17 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 17≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 17 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start17 (by omega) (by omega))
  have run1:=mat_step (by decide : 17≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 17≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 17≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 17≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 17≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 17≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 17≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 17≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 17≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 17≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 17 p (bins 4 17) (iterate 17 p k 10 (termRows (bins 8 17) 17))=_
  change termRows (bins 8 17) 17=matrix 17 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root17
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_17

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q018R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start18 : rangeCheck 0 19 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root18 : rootRaw 18 Data.p Data.a s10=4667539493787253917299193272390718 := by decide +kernel
theorem replay_18 : inside 18=4667539493787253917299193272390718 := by
  have ok:=setup24.down (by decide : 18≤24)
  let p:=bins 16 18
  let k:=kernels p 18
  have hp : WeightsCorrect 18 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 18≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 18 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start18 (by omega) (by omega))
  have run1:=mat_step (by decide : 18≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 18≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 18≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 18≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 18≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 18≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 18≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 18≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 18≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 18≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 18 p (bins 4 18) (iterate 18 p k 10 (termRows (bins 8 18) 18))=_
  change termRows (bins 8 18) 18=matrix 18 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root18
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_18

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q019R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start19 : rangeCheck 0 20 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root19 : rootRaw 19 Data.p Data.a s10=7497178076998146035067227277122491 := by decide +kernel
theorem replay_19 : inside 19=7497178076998146035067227277122491 := by
  have ok:=setup24.down (by decide : 19≤24)
  let p:=bins 16 19
  let k:=kernels p 19
  have hp : WeightsCorrect 19 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 19≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 19 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start19 (by omega) (by omega))
  have run1:=mat_step (by decide : 19≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 19≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 19≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 19≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 19≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 19≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 19≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 19≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 19≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 19≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 19 p (bins 4 19) (iterate 19 p k 10 (termRows (bins 8 19) 19))=_
  change termRows (bins 8 19) 19=matrix 19 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root19
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_19
