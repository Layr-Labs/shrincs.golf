import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

/-!
# `Cubic3S` 3D De Bruijn Direct Coverage Certificates — Part 5 (`q = 24`)

Verified by `decide +kernel` against `DPCore.eval3D160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem cert_3d_24 : eval3D160 24 24 20 15 ≤ 5013527761629799 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
