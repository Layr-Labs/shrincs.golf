import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows

open ShrincsGolfCandidate.F139_2846.Digits

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checked1 (k : Nat) (hk : 0 < k) (hL : k < htL 1) : rowChecks 1 k = true := by
  change k < 22 at hL
  interval_cases k <;> decide +kernel

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
