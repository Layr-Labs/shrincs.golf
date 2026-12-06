import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

/-!
# `Cubic3S` 1D Matrix-Power Direct Coverage Certificates (`q ∈ {28, 34, 42, 54, 68, 84}`)

Verified by `decide +kernel` against `DPCore.eval1D160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert1D

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem cert_1d_28 : eval1D160 28 20 16 ≤ 210275989114000000 := by decide +kernel
theorem cert_1d_34 : eval1D160 34 20 16 ≤ 2532548186885000000 := by decide +kernel
theorem cert_1d_42 : eval1D160 42 20 16 ≤ 268049492473630000000 := by decide +kernel
theorem cert_1d_54 : eval1D160 54 20 16 ≤ 293761007745005000000000 := by decide +kernel
theorem cert_1d_68 : eval1D160 68 20 16 ≤ 126146820753457500000000000 := by decide +kernel
theorem cert_1d_84 : eval1D160 84 20 16 ≤ 24339360420634810000000000000 := by decide +kernel

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert1D
