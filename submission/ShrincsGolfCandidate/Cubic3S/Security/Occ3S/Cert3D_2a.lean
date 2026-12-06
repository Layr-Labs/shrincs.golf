import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_1

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem cert_3d_16 : eval3D160 16 16 16 14 ≤ 81750724867871 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
