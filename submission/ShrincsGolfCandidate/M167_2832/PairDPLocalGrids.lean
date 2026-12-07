import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1

/-!
# `M167_2832` (`B_7884_E10`) 2-Target Prefix Grids, Max-Multiplicity & Kernel Certs (`PairDPLocalGrids.lean`)

Thin re-export hub combining the serialized low-RSS shards
`OccReplay4b` → `PairDPLocalGridsBase` → `Svo0a..d` → `SvoMa..b` → `L0` → `L2` → `L1a..d`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData

private theorem list_all_range16_of_4 (p : Nat → Bool)
    (ha : ([0, 1, 2, 3] : List Nat).all p = true)
    (hb : ([4, 5, 6, 7] : List Nat).all p = true)
    (hc : ([8, 9, 10, 11] : List Nat).all p = true)
    (hd : ([12, 13, 14, 15] : List Nat).all p = true) :
    (List.range 16).all p = true := by
  have hcat : List.range 16 = [0, 1, 2, 3] ++ ([4, 5, 6, 7] ++ ([8, 9, 10, 11] ++ [12, 13, 14, 15])) := by
    decide
  rw [hcat, List.all_append, List.all_append, List.all_append, ha, hb, hc, hd]
  rfl

private theorem list_all_range16_of_2 (p : Nat → Bool)
    (ha : ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).all p = true)
    (hb : ([8, 9, 10, 11, 12, 13, 14, 15] : List Nat).all p = true) :
    (List.range 16).all p = true := by
  have hcat : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8, 9, 10, 11, 12, 13, 14, 15] := by
    decide
  rw [hcat, List.all_append, ha, hb]
  rfl

theorem sVo2_0_vec_ok :
    (List.range 16).all (fun mask =>
      decide (sumGrid4Vec pfGrid0Lit 8 10 11 11 mask mtGrid0Lit = sVo2Tri true mask)) = true :=
  list_all_range16_of_4 _ sVo2_0_vec_ok_a sVo2_0_vec_ok_b sVo2_0_vec_ok_c sVo2_0_vec_ok_d

theorem sVo2_M_vec_ok :
    (List.range 16).all (fun mask =>
      decide (sumGrid4Vec pfGridMLit 8 9 9 5 mask mtGridMLit = sVo2Tri false mask)) = true :=
  list_all_range16_of_2 _ sVo2_M_vec_ok_a sVo2_M_vec_ok_b

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
