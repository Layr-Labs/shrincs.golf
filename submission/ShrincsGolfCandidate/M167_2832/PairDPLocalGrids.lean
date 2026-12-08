import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1f
import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1a
import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1b
import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1c
import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1d
import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1e

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalData

set_option maxRecDepth 16384

private theorem tvL2L1Fast_eq_steps (tbl : List (List (List (List (List Nat))))) :
    tvL2L1Fast tbl =
      tvL2L1Step tbl (tvL2L1Step tbl (tvL2L1Step tbl (tvL2L1Step tbl
        (tvL2L1Step tbl (tvL2L1Step tbl (tvL2L1Step tbl (tvL2L1Step tbl
          [0, 0, 0, 0, 0, 0] 0) 1) 2) 3) 4) 5) 6) 7 := by
  have hfn : tvL2L1Fast tbl = (List.range 8).foldl (tvL2L1Step tbl) [0, 0, 0, 0, 0, 0] := by
    unfold tvL2L1Fast
    dsimp only
    congr 1
  rw [hfn, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from by decide]
  simp only [List.foldl_cons, List.foldl_nil]

theorem tvL2_l1_ok :
    tvL2L1Fast p1TblL =
      (List.range 6).map (fun i => (tvL2NumL1.getD (i + 1) 0 : Int)) := by
  rw [tvL2L1Fast_eq_steps, tvL2_l1_s0, tvL2_l1_s1, tvL2_l1_s23, tvL2_l1_s4, tvL2_l1_s5, tvL2_l1_s67]
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
