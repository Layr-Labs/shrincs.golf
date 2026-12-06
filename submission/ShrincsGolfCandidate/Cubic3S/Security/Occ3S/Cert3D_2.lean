import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_2c

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem iterRows_add_18 (a b : Nat) (dp : List (List (List Nat))) :
    eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) (a + b) dp =
    eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) b
      (eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) a dp) := by
  induction a generalizing dp with
  | zero => simp [eval3D160.iterRows]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [eval3D160.iterRows]
    exact ih _

private theorem step14_18 :
    closeTop3D 18 18 14 (mkBinTable 18 3)
      (eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) 7 dp7_18) ≤ 254522241588395 := by
  decide +kernel

theorem cert_3d_18 : eval3D160 18 18 18 14 ≤ 254522241588395 := by
  unfold eval3D160
  change closeTop3D 18 18 14 (mkBinTable 18 3)
      (eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) 14 (initDP3D 18 18 14)) ≤ 254522241588395
  have h14 : eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) 14 (initDP3D 18 18 14) =
      eval3D160.iterRows 18 18 18 14 (mkBinTable 18 3) 7 dp7_18 := by
    rw [show (14 : Nat) = 7 + 7 from rfl, iterRows_add_18, step7_18]
  rw [h14]
  exact step14_18

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
