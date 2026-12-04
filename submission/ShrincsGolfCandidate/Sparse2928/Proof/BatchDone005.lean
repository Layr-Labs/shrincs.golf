import ShrincsGolfCandidate.Sparse2928.Proof.BatchQ005
import ShrincsGolfCandidate.Sparse2928.Proof.NumericGlobal24
import ShrincsGolfCandidate.Sparse2928.Proof.NumericRootRows

set_option Elab.async false

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q020R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start20 : rangeCheck 0 21 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root20 : rootRaw 20 Data.p Data.a s10=11833317505449296194136894307408794 := by decide +kernel
theorem replay_20 : inside 20=11833317505449296194136894307408794 := by
  have ok:=setup24.down (by decide : 20≤24)
  let p:=bins 16 20
  let k:=kernels p 20
  have hp : WeightsCorrect 20 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 20≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 20 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start20 (by omega) (by omega))
  have run1:=mat_step (by decide : 20≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 20≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 20≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 20≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 20≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 20≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 20≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 20≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 20≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 20≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 20 p (bins 4 20) (iterate 20 p k 10 (termRows (bins 8 20) 20))=_
  change termRows (bins 8 20) 20=matrix 20 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root20
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_20

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q021R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start21 : rangeCheck 0 22 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root21 : rootRaw 21 Data.p Data.a s10=18378601788391792323885041722403131 := by decide +kernel
theorem replay_21 : inside 21=18378601788391792323885041722403131 := by
  have ok:=setup24.down (by decide : 21≤24)
  let p:=bins 16 21
  let k:=kernels p 21
  have hp : WeightsCorrect 21 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 21≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 21 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start21 (by omega) (by omega))
  have run1:=mat_step (by decide : 21≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 21≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 21≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 21≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 21≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 21≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 21≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 21≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 21≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 21≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 21 p (bins 4 21) (iterate 21 p k 10 (termRows (bins 8 21) 21))=_
  change termRows (bins 8 21) 21=matrix 21 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root21
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_21

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q022R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start22 : rangeCheck 0 23 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root22 : rootRaw 22 Data.p Data.a s10=28121748225473563176485170585517713 := by decide +kernel
theorem replay_22 : inside 22=28121748225473563176485170585517713 := by
  have ok:=setup24.down (by decide : 22≤24)
  let p:=bins 16 22
  let k:=kernels p 22
  have hp : WeightsCorrect 22 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 22≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 22 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start22 (by omega) (by omega))
  have run1:=mat_step (by decide : 22≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 22≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 22≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 22≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 22≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 22≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 22≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 22≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 22≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 22≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 22 p (bins 4 22) (iterate 22 p k 10 (termRows (bins 8 22) 22))=_
  change termRows (bins 8 22) 22=matrix 22 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root22
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_22

namespace ShrincsGolfCandidate.Sparse2928.Numeric
open Lane Q023R10
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500000
theorem start23 : rangeCheck 0 24 (fun z=>StartOK z (s0.getD z 0) (Data.ends.getD 0 0))=true := by decide +kernel
theorem root23 : rootRaw 23 Data.p Data.a s10=42438731289112278815951797525602891 := by decide +kernel
theorem replay_23 : inside 23=42438731289112278815951797525602891 := by
  have ok:=setup24.down (by decide : 23≤24)
  let p:=bins 16 23
  let k:=kernels p 23
  have hp : WeightsCorrect 23 p Data.p:=fun z hz j _=>weights_full Data.p ok.weights z hz j
  have hk:=kernel_correct (by decide : 23≤113) Data.p Data.rows Data.cols ok.weights ok.kernel
  have h0:=start_correct 23 s0 (Data.ends.getD 0 0) ok.term (fun z hz=>checked_range start23 (by omega) (by omega))
  have run1:=mat_step (by decide : 23≤113) p k Data.p s0 d1 t1 s1 Data.cols hp hk h1
  have run2:=mat_step (by decide : 23≤113) p k Data.p s1 d2 t2 s2 Data.cols hp hk h2
  have run3:=mat_step (by decide : 23≤113) p k Data.p s2 d3 t3 s3 Data.cols hp hk h3
  have run4:=mat_step (by decide : 23≤113) p k Data.p s3 d4 t4 s4 Data.cols hp hk h4
  have run5:=mat_step (by decide : 23≤113) p k Data.p s4 d5 t5 s5 Data.cols hp hk h5
  have run6:=mat_step (by decide : 23≤113) p k Data.p s5 d6 t6 s6 Data.cols hp hk h6
  have run7:=mat_step (by decide : 23≤113) p k Data.p s6 d7 t7 s7 Data.cols hp hk h7
  have run8:=mat_step (by decide : 23≤113) p k Data.p s7 d8 t8 s8 Data.cols hp hk h8
  have run9:=mat_step (by decide : 23≤113) p k Data.p s8 d9 t9 s9 Data.cols hp hk h9
  have run10:=mat_step (by decide : 23≤113) p k Data.p s9 d10 t10 s10 Data.cols hp hk h10
  change initial 23 p (bins 4 23) (iterate 23 p k 10 (termRows (bins 8 23) 23))=_
  change termRows (bins 8 23) 23=matrix 23 s0 at h0
  rw [h0]
  simp only [iterate]
  rw [run1, run2, run3, run4, run5, run6, run7, run8, run9, run10]
  exact (root_correct Data.p Data.a s10 ok.weights ok.initial).trans root23
end ShrincsGolfCandidate.Sparse2928.Numeric
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.replay_23
