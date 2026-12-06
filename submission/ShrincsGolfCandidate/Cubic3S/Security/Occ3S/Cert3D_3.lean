import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_3b

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem iterRows_add_20 (a b : Nat) (dp : List (List (List Nat))) :
    eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) (a + b) dp =
    eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) b
      (eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) a dp) := by
  induction a generalizing dp with
  | zero => simp [eval3D160.iterRows]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [eval3D160.iterRows]
    exact ih _

private theorem step14_20 :
    closeTop3D 20 20 15 (mkBinTable 20 3)
      (eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) 7 dp7_20) ≤ 732029402507151 := by
  decide +kernel

theorem cert_3d_20 : eval3D160 20 20 20 15 ≤ 732029402507151 := by
  unfold eval3D160
  change closeTop3D 20 20 15 (mkBinTable 20 3)
      (eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) 14 (initDP3D 20 20 15)) ≤ 732029402507151
  have h14 : eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) 14 (initDP3D 20 20 15) =
      eval3D160.iterRows 20 20 20 15 (mkBinTable 20 3) 7 dp7_20 := by
    rw [show (14 : Nat) = 7 + 7 from rfl, iterRows_add_20, step7_20]
  rw [h14]
  exact step14_20

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
