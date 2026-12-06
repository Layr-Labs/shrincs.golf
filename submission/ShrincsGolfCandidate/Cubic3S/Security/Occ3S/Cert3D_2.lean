import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

/-!
# `Cubic3S` 3D De Bruijn Direct Coverage Certificates — Part 2 (`q ∈ {16, 17, 18}`)

Verified by `decide +kernel` against `DPCore.eval3D160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem cert_3d_16 : eval3D160 16 16 16 14 ≤ 81750724867871 := by decide +kernel
theorem cert_3d_17 : eval3D160 17 17 17 14 ≤ 145813535054547 := by decide +kernel
theorem cert_3d_18 : eval3D160 18 18 18 14 ≤ 254522241588395 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
