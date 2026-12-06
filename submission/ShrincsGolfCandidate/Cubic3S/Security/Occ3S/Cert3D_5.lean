import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_5c

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem iterRows_add_24 (a b : Nat) (dp : List (List (List Nat))) :
    eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) (a + b) dp =
    eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) b
      (eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) a dp) := by
  induction a generalizing dp with
  | zero => simp [eval3D160.iterRows]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [eval3D160.iterRows]
    exact ih _

private theorem step14_24 :
    closeTop3D 24 20 15 (mkBinTable 24 3)
      (eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) 3 dp11_24) ≤ 5013527761629799 := by
  decide +kernel

theorem cert_3d_24 : eval3D160 24 24 20 15 ≤ 5013527761629799 := by
  unfold eval3D160
  change closeTop3D 24 20 15 (mkBinTable 24 3)
      (eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) 14 (initDP3D 24 20 15)) ≤ 5013527761629799
  have h14 : eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) 14 (initDP3D 24 20 15) =
      eval3D160.iterRows 24 24 20 15 (mkBinTable 24 3) 3 dp11_24 := by
    rw [show (14 : Nat) = 4 + 10 from rfl, iterRows_add_24, step4_24,
        show (10 : Nat) = 4 + 6 from rfl, iterRows_add_24, step8_24,
        show (6 : Nat) = 3 + 3 from rfl, iterRows_add_24, step11_24]
  rw [h14]
  exact step14_24

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
