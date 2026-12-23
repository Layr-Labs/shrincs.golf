import ShrincsGolfCandidate.Match.PairedSeparateRank
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for different directs, displacement 0.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr10000P arr10000N arr10000W 1 0 0 0 0
theorem arr10000P_ok : checkTwo false 0 0 0 false arr10000P = true := by decide +kernel
theorem arr10000N_ok : checkTwo false 0 0 0 true arr10000N = true := by decide +kernel
theorem arr10000W_ok : checkSparse arr10000P arr10000N arr10000W = true := by decide +kernel

activeGrids arr10001P arr10001N arr10001W 1 0 0 0 1
theorem arr10001P_ok : checkTwo false 0 1 0 false arr10001P = true := by decide +kernel
theorem arr10001N_ok : checkTwo false 0 1 0 true arr10001N = true := by decide +kernel
theorem arr10001W_ok : checkSparse arr10001P arr10001N arr10001W = true := by decide +kernel

activeGrids arr10010P arr10010N arr10010W 1 0 0 1 0
theorem arr10010P_ok : checkTwo false 1 0 0 false arr10010P = true := by decide +kernel
theorem arr10010N_ok : checkTwo false 1 0 0 true arr10010N = true := by decide +kernel
theorem arr10010W_ok : checkSparse arr10010P arr10010N arr10010W = true := by decide +kernel

activeGrids arr10011P arr10011N arr10011W 1 0 0 1 1
theorem arr10011P_ok : checkTwo false 1 1 0 false arr10011P = true := by decide +kernel
theorem arr10011N_ok : checkTwo false 1 1 0 true arr10011N = true := by decide +kernel
theorem arr10011W_ok : checkSparse arr10011P arr10011N arr10011W = true := by decide +kernel

noncomputable def band100 : TwoBand false 0 :=
  ⟨channel arr10000P arr10000N arr10001P arr10001N
    arr10010P arr10010N arr10011P arr10011N,
    channel_ok (fun s t b w => checkTwo false s t 0 b w = true)
      arr10000P_ok arr10000N_ok arr10001P_ok arr10001N_ok
      arr10010P_ok arr10010N_ok arr10011P_ok arr10011N_ok⟩

noncomputable def book100 : TwoBook false 0 :=
  ⟨band100,quartet arr10000W arr10001W arr10010W arr10011W,
    quartet_ok arr10000W_ok arr10001W_ok arr10010W_ok arr10011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for different directs, displacement 0.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr10100P arr10100N arr10100W 1 0 1 0 0
theorem arr10100P_ok : checkTwo true 0 0 0 false arr10100P = true := by decide +kernel
theorem arr10100N_ok : checkTwo true 0 0 0 true arr10100N = true := by decide +kernel
theorem arr10100W_ok : checkSparse arr10100P arr10100N arr10100W = true := by decide +kernel

activeGrids arr10101P arr10101N arr10101W 1 0 1 0 1
theorem arr10101P_ok : checkTwo true 0 1 0 false arr10101P = true := by decide +kernel
theorem arr10101N_ok : checkTwo true 0 1 0 true arr10101N = true := by decide +kernel
theorem arr10101W_ok : checkSparse arr10101P arr10101N arr10101W = true := by decide +kernel

activeGrids arr10110P arr10110N arr10110W 1 0 1 1 0
theorem arr10110P_ok : checkTwo true 1 0 0 false arr10110P = true := by decide +kernel
theorem arr10110N_ok : checkTwo true 1 0 0 true arr10110N = true := by decide +kernel
theorem arr10110W_ok : checkSparse arr10110P arr10110N arr10110W = true := by decide +kernel

activeGrids arr10111P arr10111N arr10111W 1 0 1 1 1
theorem arr10111P_ok : checkTwo true 1 1 0 false arr10111P = true := by decide +kernel
theorem arr10111N_ok : checkTwo true 1 1 0 true arr10111N = true := by decide +kernel
theorem arr10111W_ok : checkSparse arr10111P arr10111N arr10111W = true := by decide +kernel

noncomputable def band101 : TwoBand true 0 :=
  ⟨channel arr10100P arr10100N arr10101P arr10101N
    arr10110P arr10110N arr10111P arr10111N,
    channel_ok (fun s t b w => checkTwo true s t 0 b w = true)
      arr10100P_ok arr10100N_ok arr10101P_ok arr10101N_ok
      arr10110P_ok arr10110N_ok arr10111P_ok arr10111N_ok⟩

noncomputable def book101 : TwoBook true 0 :=
  ⟨band101,quartet arr10100W arr10101W arr10110W arr10111W,
    quartet_ok arr10100W_ok arr10101W_ok arr10110W_ok arr10111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
