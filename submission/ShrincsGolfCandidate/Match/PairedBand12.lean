import ShrincsGolfCandidate.Match.PairedSeparateRank
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for different directs, displacement 2.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr12000P arr12000N arr12000W 1 2 0 0 0
theorem arr12000P_ok : checkTwo false 0 0 2 false arr12000P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12000N_ok : checkTwo false 0 0 2 true arr12000N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12000W_ok : checkSparse arr12000P arr12000N arr12000W = true := by decide +kernel

activeGrids arr12001P arr12001N arr12001W 1 2 0 0 1
theorem arr12001P_ok : checkTwo false 0 1 2 false arr12001P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12001N_ok : checkTwo false 0 1 2 true arr12001N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12001W_ok : checkSparse arr12001P arr12001N arr12001W = true := by decide +kernel

activeGrids arr12010P arr12010N arr12010W 1 2 0 1 0
theorem arr12010P_ok : checkTwo false 1 0 2 false arr12010P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12010N_ok : checkTwo false 1 0 2 true arr12010N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12010W_ok : checkSparse arr12010P arr12010N arr12010W = true := by decide +kernel

activeGrids arr12011P arr12011N arr12011W 1 2 0 1 1
theorem arr12011P_ok : checkTwo false 1 1 2 false arr12011P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12011N_ok : checkTwo false 1 1 2 true arr12011N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12011W_ok : checkSparse arr12011P arr12011N arr12011W = true := by decide +kernel

noncomputable def band120 : TwoBand false 2 :=
  ⟨channel arr12000P arr12000N arr12001P arr12001N
    arr12010P arr12010N arr12011P arr12011N,
    channel_ok (fun s t b w => checkTwo false s t 2 b w = true)
      arr12000P_ok arr12000N_ok arr12001P_ok arr12001N_ok
      arr12010P_ok arr12010N_ok arr12011P_ok arr12011N_ok⟩

noncomputable def book120 : TwoBook false 2 :=
  ⟨band120,quartet arr12000W arr12001W arr12010W arr12011W,
    quartet_ok arr12000W_ok arr12001W_ok arr12010W_ok arr12011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for different directs, displacement 2.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr12100P arr12100N arr12100W 1 2 1 0 0
theorem arr12100P_ok : checkTwo true 0 0 2 false arr12100P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12100N_ok : checkTwo true 0 0 2 true arr12100N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12100W_ok : checkSparse arr12100P arr12100N arr12100W = true := by decide +kernel

activeGrids arr12101P arr12101N arr12101W 1 2 1 0 1
theorem arr12101P_ok : checkTwo true 0 1 2 false arr12101P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12101N_ok : checkTwo true 0 1 2 true arr12101N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12101W_ok : checkSparse arr12101P arr12101N arr12101W = true := by decide +kernel

activeGrids arr12110P arr12110N arr12110W 1 2 1 1 0
theorem arr12110P_ok : checkTwo true 1 0 2 false arr12110P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12110N_ok : checkTwo true 1 0 2 true arr12110N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12110W_ok : checkSparse arr12110P arr12110N arr12110W = true := by decide +kernel

activeGrids arr12111P arr12111N arr12111W 1 2 1 1 1
theorem arr12111P_ok : checkTwo true 1 1 2 false arr12111P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12111N_ok : checkTwo true 1 1 2 true arr12111N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr12111W_ok : checkSparse arr12111P arr12111N arr12111W = true := by decide +kernel

noncomputable def band121 : TwoBand true 2 :=
  ⟨channel arr12100P arr12100N arr12101P arr12101N
    arr12110P arr12110N arr12111P arr12111N,
    channel_ok (fun s t b w => checkTwo true s t 2 b w = true)
      arr12100P_ok arr12100N_ok arr12101P_ok arr12101N_ok
      arr12110P_ok arr12110N_ok arr12111P_ok arr12111N_ok⟩

noncomputable def book121 : TwoBook true 2 :=
  ⟨band121,quartet arr12100W arr12101W arr12110W arr12111W,
    quartet_ok arr12100W_ok arr12101W_ok arr12110W_ok arr12111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
