import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_3a0

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem iterRows_add_19 (a b : Nat) (dp : List (List (List Nat))) :
    eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) (a + b) dp =
    eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) b
      (eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) a dp) := by
  induction a generalizing dp with
  | zero => simp [eval3D160.iterRows]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [eval3D160.iterRows]
    exact ih _

private theorem step14_19 :
    closeTop3D 19 19 14 (mkBinTable 19 3)
      (eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) 7 dp7_19) ≤ 435650455859589 := by
  decide +kernel

theorem cert_3d_19 : eval3D160 19 19 19 14 ≤ 435650455859589 := by
  unfold eval3D160
  change closeTop3D 19 19 14 (mkBinTable 19 3)
      (eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) 14 (initDP3D 19 19 14)) ≤ 435650455859589
  have h14 : eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) 14 (initDP3D 19 19 14) =
      eval3D160.iterRows 19 19 19 14 (mkBinTable 19 3) 7 dp7_19 := by
    rw [show (14 : Nat) = 7 + 7 from rfl, iterRows_add_19, step7_19]
  rw [h14]
  exact step14_19

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
