import ShrincsGolfCandidate.Match.PairedGrossSimplex
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for shared directs, displacement 2.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr02000P arr02000N arr02000W 0 2 0 0 0
theorem arr02000P_ok : checkSame false 0 0 2 false arr02000P = true := by decide +kernel
theorem arr02000N_ok : checkSame false 0 0 2 true arr02000N = true := by decide +kernel
theorem arr02000W_ok : checkSparse arr02000P arr02000N arr02000W = true := by decide +kernel

activeGrids arr02001P arr02001N arr02001W 0 2 0 0 1
theorem arr02001P_ok : checkSame false 0 1 2 false arr02001P = true := by decide +kernel
theorem arr02001N_ok : checkSame false 0 1 2 true arr02001N = true := by decide +kernel
theorem arr02001W_ok : checkSparse arr02001P arr02001N arr02001W = true := by decide +kernel

activeGrids arr02010P arr02010N arr02010W 0 2 0 1 0
theorem arr02010P_ok : checkSame false 1 0 2 false arr02010P = true := by decide +kernel
theorem arr02010N_ok : checkSame false 1 0 2 true arr02010N = true := by decide +kernel
theorem arr02010W_ok : checkSparse arr02010P arr02010N arr02010W = true := by decide +kernel

activeGrids arr02011P arr02011N arr02011W 0 2 0 1 1
theorem arr02011P_ok : checkSame false 1 1 2 false arr02011P = true := by decide +kernel
theorem arr02011N_ok : checkSame false 1 1 2 true arr02011N = true := by decide +kernel
theorem arr02011W_ok : checkSparse arr02011P arr02011N arr02011W = true := by decide +kernel

noncomputable def band020 : SameBand false 2 :=
  ⟨channel arr02000P arr02000N arr02001P arr02001N
    arr02010P arr02010N arr02011P arr02011N,
    channel_ok (fun s t b w => checkSame false s t 2 b w = true)
      arr02000P_ok arr02000N_ok arr02001P_ok arr02001N_ok
      arr02010P_ok arr02010N_ok arr02011P_ok arr02011N_ok⟩

noncomputable def book020 : SameBook false 2 :=
  ⟨band020,quartet arr02000W arr02001W arr02010W arr02011W,
    quartet_ok arr02000W_ok arr02001W_ok arr02010W_ok arr02011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for shared directs, displacement 2.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr02100P arr02100N arr02100W 0 2 1 0 0
theorem arr02100P_ok : checkSame true 0 0 2 false arr02100P = true := by decide +kernel
theorem arr02100N_ok : checkSame true 0 0 2 true arr02100N = true := by decide +kernel
theorem arr02100W_ok : checkSparse arr02100P arr02100N arr02100W = true := by decide +kernel

activeGrids arr02101P arr02101N arr02101W 0 2 1 0 1
theorem arr02101P_ok : checkSame true 0 1 2 false arr02101P = true := by decide +kernel
theorem arr02101N_ok : checkSame true 0 1 2 true arr02101N = true := by decide +kernel
theorem arr02101W_ok : checkSparse arr02101P arr02101N arr02101W = true := by decide +kernel

activeGrids arr02110P arr02110N arr02110W 0 2 1 1 0
theorem arr02110P_ok : checkSame true 1 0 2 false arr02110P = true := by decide +kernel
theorem arr02110N_ok : checkSame true 1 0 2 true arr02110N = true := by decide +kernel
theorem arr02110W_ok : checkSparse arr02110P arr02110N arr02110W = true := by decide +kernel

activeGrids arr02111P arr02111N arr02111W 0 2 1 1 1
theorem arr02111P_ok : checkSame true 1 1 2 false arr02111P = true := by decide +kernel
theorem arr02111N_ok : checkSame true 1 1 2 true arr02111N = true := by decide +kernel
theorem arr02111W_ok : checkSparse arr02111P arr02111N arr02111W = true := by decide +kernel

noncomputable def band021 : SameBand true 2 :=
  ⟨channel arr02100P arr02100N arr02101P arr02101N
    arr02110P arr02110N arr02111P arr02111N,
    channel_ok (fun s t b w => checkSame true s t 2 b w = true)
      arr02100P_ok arr02100N_ok arr02101P_ok arr02101N_ok
      arr02110P_ok arr02110N_ok arr02111P_ok arr02111N_ok⟩

noncomputable def book021 : SameBook true 2 :=
  ⟨band021,quartet arr02100W arr02101W arr02110W arr02111W,
    quartet_ok arr02100W_ok arr02101W_ok arr02110W_ok arr02111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
