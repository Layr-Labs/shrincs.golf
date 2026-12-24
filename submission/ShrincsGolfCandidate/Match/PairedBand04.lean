import ShrincsGolfCandidate.Match.PairedGrossSimplex
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for shared directs, displacement 4.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr04000P arr04000N arr04000W 0 4 0 0 0
theorem arr04000P_ok : checkSame false 0 0 4 false arr04000P = true := by decide +kernel
theorem arr04000N_ok : checkSame false 0 0 4 true arr04000N = true := by decide +kernel
theorem arr04000W_ok : checkSparse arr04000P arr04000N arr04000W = true := by decide +kernel

activeGrids arr04001P arr04001N arr04001W 0 4 0 0 1
theorem arr04001P_ok : checkSame false 0 1 4 false arr04001P = true := by decide +kernel
theorem arr04001N_ok : checkSame false 0 1 4 true arr04001N = true := by decide +kernel
theorem arr04001W_ok : checkSparse arr04001P arr04001N arr04001W = true := by decide +kernel

activeGrids arr04010P arr04010N arr04010W 0 4 0 1 0
theorem arr04010P_ok : checkSame false 1 0 4 false arr04010P = true := by decide +kernel
theorem arr04010N_ok : checkSame false 1 0 4 true arr04010N = true := by decide +kernel
theorem arr04010W_ok : checkSparse arr04010P arr04010N arr04010W = true := by decide +kernel

activeGrids arr04011P arr04011N arr04011W 0 4 0 1 1
theorem arr04011P_ok : checkSame false 1 1 4 false arr04011P = true := by decide +kernel
theorem arr04011N_ok : checkSame false 1 1 4 true arr04011N = true := by decide +kernel
theorem arr04011W_ok : checkSparse arr04011P arr04011N arr04011W = true := by decide +kernel

noncomputable def band040 : SameBand false 4 :=
  ⟨channel arr04000P arr04000N arr04001P arr04001N
    arr04010P arr04010N arr04011P arr04011N,
    channel_ok (fun s t b w => checkSame false s t 4 b w = true)
      arr04000P_ok arr04000N_ok arr04001P_ok arr04001N_ok
      arr04010P_ok arr04010N_ok arr04011P_ok arr04011N_ok⟩

noncomputable def book040 : SameBook false 4 :=
  ⟨band040,quartet arr04000W arr04001W arr04010W arr04011W,
    quartet_ok arr04000W_ok arr04001W_ok arr04010W_ok arr04011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for shared directs, displacement 4.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr04100P arr04100N arr04100W 0 4 1 0 0
theorem arr04100P_ok : checkSame true 0 0 4 false arr04100P = true := by decide +kernel
theorem arr04100N_ok : checkSame true 0 0 4 true arr04100N = true := by decide +kernel
theorem arr04100W_ok : checkSparse arr04100P arr04100N arr04100W = true := by decide +kernel

activeGrids arr04101P arr04101N arr04101W 0 4 1 0 1
theorem arr04101P_ok : checkSame true 0 1 4 false arr04101P = true := by decide +kernel
theorem arr04101N_ok : checkSame true 0 1 4 true arr04101N = true := by decide +kernel
theorem arr04101W_ok : checkSparse arr04101P arr04101N arr04101W = true := by decide +kernel

activeGrids arr04110P arr04110N arr04110W 0 4 1 1 0
theorem arr04110P_ok : checkSame true 1 0 4 false arr04110P = true := by decide +kernel
theorem arr04110N_ok : checkSame true 1 0 4 true arr04110N = true := by decide +kernel
theorem arr04110W_ok : checkSparse arr04110P arr04110N arr04110W = true := by decide +kernel

activeGrids arr04111P arr04111N arr04111W 0 4 1 1 1
theorem arr04111P_ok : checkSame true 1 1 4 false arr04111P = true := by decide +kernel
theorem arr04111N_ok : checkSame true 1 1 4 true arr04111N = true := by decide +kernel
theorem arr04111W_ok : checkSparse arr04111P arr04111N arr04111W = true := by decide +kernel

noncomputable def band041 : SameBand true 4 :=
  ⟨channel arr04100P arr04100N arr04101P arr04101N
    arr04110P arr04110N arr04111P arr04111N,
    channel_ok (fun s t b w => checkSame true s t 4 b w = true)
      arr04100P_ok arr04100N_ok arr04101P_ok arr04101N_ok
      arr04110P_ok arr04110N_ok arr04111P_ok arr04111N_ok⟩

noncomputable def book041 : SameBook true 4 :=
  ⟨band041,quartet arr04100W arr04101W arr04110W arr04111W,
    quartet_ok arr04100W_ok arr04101W_ok arr04110W_ok arr04111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
