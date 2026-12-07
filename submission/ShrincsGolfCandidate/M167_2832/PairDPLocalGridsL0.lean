import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsSvoMb

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem mtGridLLit_len : mtGridLLit.length = 11 := by decide

private def l0Step (a : List Int) (i : Nat) : List Int :=
  sumGrid3LGT.go1 pfGridLLit (0 + i) 0 (mtGridLLit.getD i []) a

private theorem tvL2_l0_a : ([0, 1, 2, 3] : List Nat).foldl l0Step ([0, 0, 0, 0, 0, 0] : List Int) = ([67, 68694749, 121110011095, 134327515411421, 125412746994088807, 106837728244713042749] : List Int) := by decide +kernel
private theorem tvL2_l0_b : ([4, 5, 6] : List Nat).foldl l0Step ([67, 68694749, 121110011095, 134327515411421, 125412746994088807, 106837728244713042749] : List Int) = ([118, 219813974, 453899113258, 511668175124654, 475401702387093898, 401804844159982833134] : List Int) := by decide +kernel
private theorem tvL2_l0_c : ([7, 8, 9, 10] : List Nat).foldl l0Step ([118, 219813974, 453899113258, 511668175124654, 475401702387093898, 401804844159982833134] : List Int) = ([172, 423134388, 1114385025364, 1309529769693852, 1222980286581646012, 1028500491452361022788] : List Int) := by decide +kernel

theorem tvL2_l0_ok :
    sumGrid3LGT pfGridLLit mtGridLLit =
      (List.range 6).map (fun i => (tvL2NumL0.getD (i + 1) 0 : Int)) := by
  unfold sumGrid3LGT
  rw [sumGrid3LGT_go0_eq_foldl, mtGridLLit_len]
  change (List.range 11).foldl l0Step [0, 0, 0, 0, 0, 0] = _
  have hcat : List.range 11 = [0, 1, 2, 3] ++ ([4, 5, 6] ++ [7, 8, 9, 10]) := by decide
  rw [hcat, List.foldl_append, tvL2_l0_a, List.foldl_append, tvL2_l0_b, tvL2_l0_c]
  decide

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
