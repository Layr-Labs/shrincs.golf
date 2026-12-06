import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

/-!
# `Cubic3S` 3D De Bruijn Direct Coverage Certificates — Part 4 (`q = 22`)

Verified by `decide +kernel` against `DPCore.eval3D160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem cert_3d_22 : eval3D160 22 22 20 15 ≤ 1970012993687951 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
