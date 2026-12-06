import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows

open ShrincsGolfCandidate.F139_2846.Digits

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checked2 (k : Nat) (hk : 0 < k) (hL : k < htL 2) : rowChecks 2 k = true := by
  change k < 21 at hL
  interval_cases k <;> decide +kernel

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
