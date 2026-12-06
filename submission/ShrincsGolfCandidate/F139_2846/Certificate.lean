import ShrincsGolf
import ShrincsGolfCandidate.F139_2846.Budgets
import ShrincsGolfCandidate.F139_2846.SecFinish
import ShrincsGolfCandidate.F139_2846.Machine.KeygenProof
import ShrincsGolfCandidate.F139_2846.Machine.SignComplete
import ShrincsGolfCandidate.F139_2846.Machine.VerifyComplete

/-!
# F139_2846 Top-Level Competition Certificate (`S = 2,846 B`, `C = 569,200`)

Assembles all eight fields of `ShrincsGolf.Certificate Images.submission 569200` from:
- `Images.admission` (admission of all three RV64IM images and layout),
- `Budgets.f5_completeness` & `Budgets.f5_compressionBudgets`,
- `VerifyProof.verify_cycles` & `VerifyProof.verify_compressions`,
- `SecFinish.f5_security` (strong unforgeability with Pure-Additive Radix-139, 138-bit bit-disjoint WOTS seeds, and 12-round Sparse De Bruijn FTS),
- `KeygenProof`, `SignProof`, `VerifyProof` termination bounds.
-/

namespace ShrincsGolfCandidate.F139_2846.Certificate

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846
open Spec Budgets SecFinish
open Machine.Images Machine.KeygenProof Machine.SignComplete Machine.VerifyComplete

theorem f5_outputRefines : F5OutputRefines f5Layout f5Images :=
  ⟨keygen_output, sign_output, verify_output⟩

theorem f5_queriesBounded : F5QueriesBounded f5Layout f5Images := by
  intro p inp
  cases p with
  | keygen => exact keygen_bounded inp
  | sign => exact sign_bounded inp.1 inp.2
  | verify => exact verify_bounded inp.1 inp.2.1 inp.2.2

theorem f5_compressionBounds : F5CompressionBounds f5Layout f5Images :=
  ⟨keygen_compressions, sign_compressions⟩

theorem f5_callsLowerBound : Security.F5CallsLowerBound f5Layout f5Images :=
  ⟨keygen_calls, sign_calls, verify_calls⟩

theorem f5_verificationCycles : submission.VerificationCycles 569200 :=
  fun h ⟨msg, pk, raw⟩ => verify_cycles h msg pk raw

theorem f5_termination : submission.Termination := by
  intro h p inp
  cases p with
  | keygen => exact keygen_cycles h inp
  | sign => exact sign_cycles h inp.1 inp.2
  | verify => exact verify_cycles_lt_limit le_rfl f5_verificationCycles h inp

theorem certificate : ShrincsGolf.Certificate submission 569200 where
  admission := Machine.Images.admission
  completeness := f5_completeness f5_outputRefines f5_queriesBounded
  compressionBudgets := f5_compressionBudgets f5_outputRefines f5_compressionBounds f5_queriesBounded
  verificationCycles := f5_verificationCycles
  verificationCycleLimit := verification_cycle_limit f5Layout f5Images le_rfl
  verificationCompressionLimit := verification_compression_limit_of_bound
    (fun h ⟨msg, pk, raw⟩ => (verify_compressions h msg pk raw).trans (by decide))
  security := f5_security f5Layout f5Images f5_outputRefines f5_callsLowerBound
  termination := f5_termination

end ShrincsGolfCandidate.F139_2846.Certificate
