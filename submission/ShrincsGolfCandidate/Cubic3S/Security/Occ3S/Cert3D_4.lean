import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_4c

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem iterRows_add_22 (a b : Nat) (dp : List (List (List Nat))) :
    eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) (a + b) dp =
    eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) b
      (eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) a dp) := by
  induction a generalizing dp with
  | zero => simp [eval3D160.iterRows]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [eval3D160.iterRows]
    exact ih _

private theorem step14_22 :
    closeTop3D 22 20 15 (mkBinTable 22 3)
      (eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) 3 dp11_22) ≤ 1970012993687951 := by
  decide +kernel

theorem cert_3d_22 : eval3D160 22 22 20 15 ≤ 1970012993687951 := by
  unfold eval3D160
  change closeTop3D 22 20 15 (mkBinTable 22 3)
      (eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) 14 (initDP3D 22 20 15)) ≤ 1970012993687951
  have h14 : eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) 14 (initDP3D 22 20 15) =
      eval3D160.iterRows 22 22 20 15 (mkBinTable 22 3) 3 dp11_22 := by
    rw [show (14 : Nat) = 4 + 10 from rfl, iterRows_add_22, step4_22,
        show (10 : Nat) = 4 + 6 from rfl, iterRows_add_22, step8_22,
        show (6 : Nat) = 3 + 3 from rfl, iterRows_add_22, step11_22]
  rw [h14]
  exact step14_22

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
