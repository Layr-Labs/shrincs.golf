import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

/-!
# `Cubic3S` 3D De Bruijn Direct Coverage Certificates — Part 3 (`q ∈ {19, 20}`)

Verified by `decide +kernel` against `DPCore.eval3D160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem cert_3d_19 : eval3D160 19 19 19 14 ≤ 435650455859589 := by decide +kernel
theorem cert_3d_20 : eval3D160 20 20 20 15 ≤ 732029402507151 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
