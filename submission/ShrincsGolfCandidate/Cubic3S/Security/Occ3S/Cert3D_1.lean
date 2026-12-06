import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

/-!
# `Cubic3S` 3D De Bruijn Direct Coverage Certificates — Part 1 (`q ∈ {8, 11, 13, 15}`)

Verified by `decide +kernel` against `DPCore.eval3D160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem cert_3d_8  : eval3D160  8  8  8  8 ≤ 245060804742 := by decide +kernel
theorem cert_3d_11 : eval3D160 11 11 11 11 ≤ 2972177045671 := by decide +kernel
theorem cert_3d_13 : eval3D160 13 13 13 13 ≤ 12343108767042 := by decide +kernel
theorem cert_3d_15 : eval3D160 15 15 15 14 ≤ 44751931871335 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
