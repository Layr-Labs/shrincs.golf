import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_1a

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem cert_3d_15 : eval3D160 15 15 15 14 ≤ 44751931871335 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
