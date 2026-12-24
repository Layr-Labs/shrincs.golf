import ShrincsGolfCandidate.Match.PairedSeparateRank
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both signed parts of the front tables for different directs, displacement 1.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr11000P arr11000N arr11000W 1 1 0 0 0
theorem arr11000P_ok : checkTwo false 0 0 1 false arr11000P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11000N_ok : checkTwo false 0 0 1 true arr11000N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11000W_ok : checkSparse arr11000P arr11000N arr11000W = true := by decide +kernel

activeGrids arr11001P arr11001N arr11001W 1 1 0 0 1
theorem arr11001P_ok : checkTwo false 0 1 1 false arr11001P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11001N_ok : checkTwo false 0 1 1 true arr11001N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11001W_ok : checkSparse arr11001P arr11001N arr11001W = true := by decide +kernel

activeGrids arr11010P arr11010N arr11010W 1 1 0 1 0
theorem arr11010P_ok : checkTwo false 1 0 1 false arr11010P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11010N_ok : checkTwo false 1 0 1 true arr11010N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11010W_ok : checkSparse arr11010P arr11010N arr11010W = true := by decide +kernel

activeGrids arr11011P arr11011N arr11011W 1 1 0 1 1
theorem arr11011P_ok : checkTwo false 1 1 1 false arr11011P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11011N_ok : checkTwo false 1 1 1 true arr11011N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11011W_ok : checkSparse arr11011P arr11011N arr11011W = true := by decide +kernel

noncomputable def band110 : TwoBand false 1 :=
  ⟨channel arr11000P arr11000N arr11001P arr11001N
    arr11010P arr11010N arr11011P arr11011N,
    channel_ok (fun s t b w => checkTwo false s t 1 b w = true)
      arr11000P_ok arr11000N_ok arr11001P_ok arr11001N_ok
      arr11010P_ok arr11010N_ok arr11011P_ok arr11011N_ok⟩

noncomputable def book110 : TwoBook false 1 :=
  ⟨band110,quartet arr11000W arr11001W arr11010W arr11011W,
    quartet_ok arr11000W_ok arr11001W_ok arr11010W_ok arr11011W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both signed parts of the rear tables for different directs, displacement 1.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 24000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

set_option maxRecDepth 30000

activeGrids arr11100P arr11100N arr11100W 1 1 1 0 0
theorem arr11100P_ok : checkTwo true 0 0 1 false arr11100P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11100N_ok : checkTwo true 0 0 1 true arr11100N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11100W_ok : checkSparse arr11100P arr11100N arr11100W = true := by decide +kernel

activeGrids arr11101P arr11101N arr11101W 1 1 1 0 1
theorem arr11101P_ok : checkTwo true 0 1 1 false arr11101P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11101N_ok : checkTwo true 0 1 1 true arr11101N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11101W_ok : checkSparse arr11101P arr11101N arr11101W = true := by decide +kernel

activeGrids arr11110P arr11110N arr11110W 1 1 1 1 0
theorem arr11110P_ok : checkTwo true 1 0 1 false arr11110P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11110N_ok : checkTwo true 1 0 1 true arr11110N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11110W_ok : checkSparse arr11110P arr11110N arr11110W = true := by decide +kernel

activeGrids arr11111P arr11111N arr11111W 1 1 1 1 1
theorem arr11111P_ok : checkTwo true 1 1 1 false arr11111P = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11111N_ok : checkTwo true 1 1 1 true arr11111N = true := by rw [← fastTwo_eq]; decide +kernel
theorem arr11111W_ok : checkSparse arr11111P arr11111N arr11111W = true := by decide +kernel

noncomputable def band111 : TwoBand true 1 :=
  ⟨channel arr11100P arr11100N arr11101P arr11101N
    arr11110P arr11110N arr11111P arr11111N,
    channel_ok (fun s t b w => checkTwo true s t 1 b w = true)
      arr11100P_ok arr11100N_ok arr11101P_ok arr11101N_ok
      arr11110P_ok arr11110N_ok arr11111P_ok arr11111N_ok⟩

noncomputable def book111 : TwoBook true 1 :=
  ⟨band111,quartet arr11100W arr11101W arr11110W arr11111W,
    quartet_ok arr11100W_ok arr11101W_ok arr11110W_ok arr11111W_ok⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
