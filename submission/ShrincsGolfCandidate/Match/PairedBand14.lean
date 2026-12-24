import ShrincsGolfCandidate.Match.PairedSeparateRank
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for different directs, displacement 4.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr14000P arr14000N arr14000W 1 4 0 0 0
theorem arr14000P_ok : checkTwo false 0 0 4 false arr14000P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14000N_ok : checkTwo false 0 0 4 true arr14000N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14000W_ok : checkSparse arr14000P arr14000N arr14000W = true := by decide +kernel

activeGrids arr14001P arr14001N arr14001W 1 4 0 0 1
theorem arr14001P_ok : checkTwo false 0 1 4 false arr14001P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14001N_ok : checkTwo false 0 1 4 true arr14001N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14001W_ok : checkSparse arr14001P arr14001N arr14001W = true := by decide +kernel

activeGrids arr14010P arr14010N arr14010W 1 4 0 1 0
theorem arr14010P_ok : checkTwo false 1 0 4 false arr14010P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14010N_ok : checkTwo false 1 0 4 true arr14010N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14010W_ok : checkSparse arr14010P arr14010N arr14010W = true := by decide +kernel

activeGrids arr14011P arr14011N arr14011W 1 4 0 1 1
theorem arr14011P_ok : checkTwo false 1 1 4 false arr14011P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14011N_ok : checkTwo false 1 1 4 true arr14011N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr14011W_ok : checkSparse arr14011P arr14011N arr14011W = true := by decide +kernel

noncomputable def band140 : TwoBand false 4 :=
  ⟨channel arr14000P arr14000N arr14001P arr14001N
    arr14010P arr14010N arr14011P arr14011N,
    channel_ok (fun s t b w => checkTwo false s t 4 b w = true)
      arr14000P_ok arr14000N_ok arr14001P_ok arr14001N_ok
      arr14010P_ok arr14010N_ok arr14011P_ok arr14011N_ok⟩

noncomputable def book140 : TwoBook false 4 :=
  ⟨band140,quartet arr14000W arr14001W arr14010W arr14011W,
    quartet_ok arr14000W_ok arr14001W_ok arr14010W_ok arr14011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for different directs, displacement 4.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr14100P arr14100N arr14100W 1 4 1 0 0
theorem arr14100P_ok : checkTwo true 0 0 4 false arr14100P = true := by decide +kernel
theorem arr14100N_ok : checkTwo true 0 0 4 true arr14100N = true := by decide +kernel
theorem arr14100W_ok : checkSparse arr14100P arr14100N arr14100W = true := by decide +kernel

activeGrids arr14101P arr14101N arr14101W 1 4 1 0 1
theorem arr14101P_ok : checkTwo true 0 1 4 false arr14101P = true := by decide +kernel
theorem arr14101N_ok : checkTwo true 0 1 4 true arr14101N = true := by decide +kernel
theorem arr14101W_ok : checkSparse arr14101P arr14101N arr14101W = true := by decide +kernel

activeGrids arr14110P arr14110N arr14110W 1 4 1 1 0
theorem arr14110P_ok : checkTwo true 1 0 4 false arr14110P = true := by decide +kernel
theorem arr14110N_ok : checkTwo true 1 0 4 true arr14110N = true := by decide +kernel
theorem arr14110W_ok : checkSparse arr14110P arr14110N arr14110W = true := by decide +kernel

activeGrids arr14111P arr14111N arr14111W 1 4 1 1 1
theorem arr14111P_ok : checkTwo true 1 1 4 false arr14111P = true := by decide +kernel
theorem arr14111N_ok : checkTwo true 1 1 4 true arr14111N = true := by decide +kernel
theorem arr14111W_ok : checkSparse arr14111P arr14111N arr14111W = true := by decide +kernel

noncomputable def band141 : TwoBand true 4 :=
  ⟨channel arr14100P arr14100N arr14101P arr14101N
    arr14110P arr14110N arr14111P arr14111N,
    channel_ok (fun s t b w => checkTwo true s t 4 b w = true)
      arr14100P_ok arr14100N_ok arr14101P_ok arr14101N_ok
      arr14110P_ok arr14110N_ok arr14111P_ok arr14111N_ok⟩

noncomputable def book141 : TwoBook true 4 :=
  ⟨band141,quartet arr14100W arr14101W arr14110W arr14111W,
    quartet_ok arr14100W_ok arr14101W_ok arr14110W_ok arr14111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
