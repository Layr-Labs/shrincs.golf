import ShrincsGolfCandidate.Match.PairedGrossSimplex
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for shared directs, displacement 1.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr01000P arr01000N arr01000W 0 1 0 0 0
theorem arr01000P_ok : checkSame false 0 0 1 false arr01000P = true := by decide +kernel
theorem arr01000N_ok : checkSame false 0 0 1 true arr01000N = true := by decide +kernel
theorem arr01000W_ok : checkSparse arr01000P arr01000N arr01000W = true := by decide +kernel

activeGrids arr01001P arr01001N arr01001W 0 1 0 0 1
theorem arr01001P_ok : checkSame false 0 1 1 false arr01001P = true := by decide +kernel
theorem arr01001N_ok : checkSame false 0 1 1 true arr01001N = true := by decide +kernel
theorem arr01001W_ok : checkSparse arr01001P arr01001N arr01001W = true := by decide +kernel

activeGrids arr01010P arr01010N arr01010W 0 1 0 1 0
theorem arr01010P_ok : checkSame false 1 0 1 false arr01010P = true := by decide +kernel
theorem arr01010N_ok : checkSame false 1 0 1 true arr01010N = true := by decide +kernel
theorem arr01010W_ok : checkSparse arr01010P arr01010N arr01010W = true := by decide +kernel

activeGrids arr01011P arr01011N arr01011W 0 1 0 1 1
theorem arr01011P_ok : checkSame false 1 1 1 false arr01011P = true := by decide +kernel
theorem arr01011N_ok : checkSame false 1 1 1 true arr01011N = true := by decide +kernel
theorem arr01011W_ok : checkSparse arr01011P arr01011N arr01011W = true := by decide +kernel

noncomputable def band010 : SameBand false 1 :=
  ⟨channel arr01000P arr01000N arr01001P arr01001N
    arr01010P arr01010N arr01011P arr01011N,
    channel_ok (fun s t b w => checkSame false s t 1 b w = true)
      arr01000P_ok arr01000N_ok arr01001P_ok arr01001N_ok
      arr01010P_ok arr01010N_ok arr01011P_ok arr01011N_ok⟩

noncomputable def book010 : SameBook false 1 :=
  ⟨band010,quartet arr01000W arr01001W arr01010W arr01011W,
    quartet_ok arr01000W_ok arr01001W_ok arr01010W_ok arr01011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for shared directs, displacement 1.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr01100P arr01100N arr01100W 0 1 1 0 0
theorem arr01100P_ok : checkSame true 0 0 1 false arr01100P = true := by decide +kernel
theorem arr01100N_ok : checkSame true 0 0 1 true arr01100N = true := by decide +kernel
theorem arr01100W_ok : checkSparse arr01100P arr01100N arr01100W = true := by decide +kernel

activeGrids arr01101P arr01101N arr01101W 0 1 1 0 1
theorem arr01101P_ok : checkSame true 0 1 1 false arr01101P = true := by decide +kernel
theorem arr01101N_ok : checkSame true 0 1 1 true arr01101N = true := by decide +kernel
theorem arr01101W_ok : checkSparse arr01101P arr01101N arr01101W = true := by decide +kernel

activeGrids arr01110P arr01110N arr01110W 0 1 1 1 0
theorem arr01110P_ok : checkSame true 1 0 1 false arr01110P = true := by decide +kernel
theorem arr01110N_ok : checkSame true 1 0 1 true arr01110N = true := by decide +kernel
theorem arr01110W_ok : checkSparse arr01110P arr01110N arr01110W = true := by decide +kernel

activeGrids arr01111P arr01111N arr01111W 0 1 1 1 1
theorem arr01111P_ok : checkSame true 1 1 1 false arr01111P = true := by decide +kernel
theorem arr01111N_ok : checkSame true 1 1 1 true arr01111N = true := by decide +kernel
theorem arr01111W_ok : checkSparse arr01111P arr01111N arr01111W = true := by decide +kernel

noncomputable def band011 : SameBand true 1 :=
  ⟨channel arr01100P arr01100N arr01101P arr01101N
    arr01110P arr01110N arr01111P arr01111N,
    channel_ok (fun s t b w => checkSame true s t 1 b w = true)
      arr01100P_ok arr01100N_ok arr01101P_ok arr01101N_ok
      arr01110P_ok arr01110N_ok arr01111P_ok arr01111N_ok⟩

noncomputable def book011 : SameBook true 1 :=
  ⟨band011,quartet arr01100W arr01101W arr01110W arr01111W,
    quartet_ok arr01100W_ok arr01101W_ok arr01110W_ok arr01111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
