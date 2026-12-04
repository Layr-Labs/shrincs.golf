import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ006
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal24
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal36
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q024R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start24 : rangeCheck 0 25 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root24 : rootRaw 24 Data.p Data.a s10=63224865828502029864571994770570668 := by decide +kernel
theorem replay_24 : inside 24=63224865828502029864571994770570668 := by
  have ok:=setup24.down (by decide : 24≤24)
  let p:=bins 16 24
  let k:=kernels p 24
  have hp : WeightsCorrect 24 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 24≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 24 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start24 (by omega) (by omega))
  have run1:=mat_step (by decide : 24≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 24≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 24≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 24≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 24≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 24≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 24≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 24≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 24≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 24≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 24 p (bins 4 24) (iterate 24 p k 10 (termRows (bins 8 24) 24))=_
  change termRows (bins 8 24) 24=matrix 24 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root24
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_24

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q025R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start25 : rangeCheck 0 26 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root25 : rootRaw 25 Data.p Data.a s10=93065873016297885876458042300490731 := by decide +kernel
theorem replay_25 : inside 25=93065873016297885876458042300490731 := by
  have ok:=setup36.down (by decide : 25≤36)
  let p:=bins 16 25
  let k:=kernels p 25
  have hp : WeightsCorrect 25 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 25≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 25 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start25 (by omega) (by omega))
  have run1:=mat_step (by decide : 25≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 25≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 25≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 25≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 25≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 25≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 25≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 25≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 25≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 25≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 25 p (bins 4 25) (iterate 25 p k 10 (termRows (bins 8 25) 25))=_
  change termRows (bins 8 25) 25=matrix 25 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root25
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_25

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q026R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start26 : rangeCheck 0 27 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root26 : rootRaw 26 Data.p Data.a s10=135457806393211317972050055803415275 := by decide +kernel
theorem replay_26 : inside 26=135457806393211317972050055803415275 := by
  have ok:=setup36.down (by decide : 26≤36)
  let p:=bins 16 26
  let k:=kernels p 26
  have hp : WeightsCorrect 26 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 26≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 26 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start26 (by omega) (by omega))
  have run1:=mat_step (by decide : 26≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 26≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 26≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 26≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 26≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 26≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 26≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 26≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 26≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 26≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 26 p (bins 4 26) (iterate 26 p k 10 (termRows (bins 8 26) 26))=_
  change termRows (bins 8 26) 26=matrix 26 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root26
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_26

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q027R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start27 : rangeCheck 0 28 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root27 : rootRaw 27 Data.p Data.a s10=195087842947870828982414038858169153 := by decide +kernel
theorem replay_27 : inside 27=195087842947870828982414038858169153 := by
  have ok:=setup36.down (by decide : 27≤36)
  let p:=bins 16 27
  let k:=kernels p 27
  have hp : WeightsCorrect 27 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 27≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 27 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start27 (by omega) (by omega))
  have run1:=mat_step (by decide : 27≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 27≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 27≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 27≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 27≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 27≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 27≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 27≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 27≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 27≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 27 p (bins 4 27) (iterate 27 p k 10 (termRows (bins 8 27) 27))=_
  change termRows (bins 8 27) 27=matrix 27 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root27
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_27
