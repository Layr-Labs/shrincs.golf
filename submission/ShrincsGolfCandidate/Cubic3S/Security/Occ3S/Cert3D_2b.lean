import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_2a

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem cert_3d_17 : eval3D160 17 17 17 14 ≤ 145813535054547 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
