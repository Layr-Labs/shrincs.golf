import ShrincsGolf
import ShrincsGolfCandidate.R2a.Images
import ShrincsGolfCandidate.R2a.KeygenRefinement
import ShrincsGolfCandidate.R2a.Budgets
import ShrincsGolfCandidate.R2a.Security
import ShrincsGolfCandidate.V3.R2aSigRound

/-!
# R2a `Solution.lean` Assembly Scaffold (`S = 2920`, `C = 584000`, `A = 11104`)

Wires together the verified R2a pieces on `r2a-b1`:
- `R2a.Images` (frozen-v3 images with the folded-salt patches, `S = 2920`, `A = 11104`, admission)
- `R2a.KeygenRefinement` (`keygen_output`, `keygen_compressions`, `keygen_calls`, `keygen_cycles`, `keygen_queries_bounded`)
- `V3.R2aSigRound.wireCodec` (`R2a.Spec.WireCodec` instance + `decodeSig_encodeSig` / `honest_wellFormed` / `canonicalB_eq_decide`)
- `R2a.Completeness` (`r2a_completeness`)
- `R2a.Budgets` (`r2a_compressionBudgets`, universal verify cycle/compression bounds, sizes, admission)
- `R2a.Security` (`R2aOutputRefines`, `R2aCallsLowerBound`)

Once the signer (`V3.SignRefinement`), verifier (`V3.VerifyRefinement`), and final security (`R2a.SecFinish.r2a_security`)
lanes merge, `submission/Solution.lean` exports `mkCertificateV3` in a single call with zero glue proofs.
-/

namespace ShrincsGolfCandidate.R2a.SolutionScaffold

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.R2a
open ShrincsGolfCandidate.V3

def submission : ShrincsGolf.Submission := Images.submission

theorem signature_bytes : submission.sizes.signature = 2920 :=
  Budgets.signature_bytes

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 128 } :=
  Budgets.layout_offsets

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 11104 :=
  Budgets.algorithm_bytes

/-- Bridge `VerifyRefinement.verify_output` (`decide (UnpackSpec.canonical sig)`) to `Spec.verifyWireF`. -/
theorem verify_output_of_decide [DecidablePred UnpackSpec.canonical]
    {h : Hash} {msg : Message} {pk : PublicKey} {sig : UnpackSpec.Wire} {out : Option Unit}
    (hv : out = if (decide (UnpackSpec.canonical sig) &&
        Spec.v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
      then some () else none) :
    out = if Spec.verifyWireF h msg pk sig then some () else none := by
  rw [hv, Spec.verifyWireF]
  change (if (decide (UnpackSpec.canonical sig) &&
      Spec.v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
      then some () else none) =
    if (R2aSigRound.canonicalB sig &&
      Spec.v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
      then some () else none
  rw [R2aSigRound.canonicalB_eq_decide sig]

/-- Bridge `VerifyRefinement.verify_calls` (`decide (UnpackSpec.canonical sig)`) to `Spec.verifyWireCallsF`. -/
theorem verify_calls_of_decide [DecidablePred UnpackSpec.canonical]
    {h : Hash} {msg : Message} {sig : UnpackSpec.Wire} {n : Nat}
    (hc : (if decide (UnpackSpec.canonical sig) then
        Spec.verifyCallsF h msg (R2aSigWire.decodeSig sig) else 0) ≤ n) :
    Spec.verifyWireCallsF h msg sig ≤ n := by
  rw [Spec.verifyWireCallsF]
  change (if R2aSigRound.canonicalB sig = true then
    Spec.verifyCallsF h msg (R2aSigWire.decodeSig sig) else 0) ≤ n
  rw [R2aSigRound.canonicalB_eq_decide sig]
  exact hc

/-- Complete competition certificate modulo the sign, verify, and security lane theorems. -/
theorem mkCertificate
    (sign_output : ∀ h sk msg,
      (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
        (Spec.v3SignStructF h sk msg).map Spec.encodeSig)
    (sign_compressions : ∀ h sk msg,
      (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤
        Spec.signCompBoundF h sk msg)
    (sign_calls : ∀ h sk msg,
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h (Images.submission.run .sign (sk, msg)))
    (sign_cycles : ∀ h sk msg,
      (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT)
    (sign_queries_bounded : ∀ input,
      Spec.AllQueriesBounded (Images.submission.run .sign input))
    (verify_output : ∀ h msg pk sig,
      (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
        if Spec.verifyWireF h msg pk sig then some () else none)
    (verify_compressions : ∀ h input,
      (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ Budgets.VERIFY_MAX_COMPS)
    (verify_calls : ∀ h msg pk sig,
      Spec.verifyWireCallsF h msg sig ≤ Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)))
    (verify_cycles : Images.submission.VerificationCycles 584000)
    (verify_queries_bounded : ∀ input,
      Spec.AllQueriesBounded (Images.submission.run .verify input))
    (security : Security.R2aOutputRefines → Security.R2aCallsLowerBound → Images.submission.Security) :
    ShrincsGolf.Certificate submission 584000 := by
  have href : Completeness.R2aOutputRefines :=
    ⟨KeygenRefinement.keygen_output, sign_output, verify_output⟩
  have hsecRef : Security.R2aOutputRefines :=
    ⟨KeygenRefinement.keygen_output, sign_output, verify_output⟩
  have hcomp : Budgets.R2aCompressionBounds :=
    ⟨KeygenRefinement.keygen_compressions, sign_compressions⟩
  have hbnd : Completeness.R2aQueriesBounded := by
    intro p input
    cases p with
    | keygen => exact KeygenRefinement.keygen_queries_bounded input
    | sign => exact sign_queries_bounded input
    | verify => exact verify_queries_bounded input
  have hcalls : Security.R2aCallsLowerBound :=
    ⟨KeygenRefinement.keygen_calls, sign_calls, verify_calls⟩
  exact {
    admission := Budgets.admission
    completeness := Budgets.r2a_completeness href hbnd
    compressionBudgets := Budgets.r2a_compressionBudgets href hcomp hbnd
    verificationCycles := verify_cycles
    verificationCycleLimit := Budgets.verification_cycle_limit
    verificationCompressionLimit := Budgets.verification_compression_limit_of_bound verify_compressions
    security := security hsecRef hcalls
    termination := by
      intro h p input
      cases p with
      | keygen => exact KeygenRefinement.keygen_cycles h input
      | sign => exact sign_cycles h input.1 input.2
      | verify => exact Budgets.verify_cycles_lt_limit verify_cycles h input
  }

/-- Zero-glue certificate constructor accepting the exact signatures of `V3.SignRefinement`,
`V3.VerifyRefinement` (`decide (UnpackSpec.canonical sig)` and `≤ 2389` compressions), and
`R2a.SecFinish.r2a_security`. -/
theorem mkCertificateV3
    [DecidablePred UnpackSpec.canonical]
    (sign_output : ∀ h sk msg,
      (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).output =
        (Spec.v3SignStructF h sk msg).map R2aSigEncode.encodeSig)
    (sign_compressions : ∀ h sk msg,
      (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).compressions ≤
        Spec.signCompBoundF h sk msg)
    (sign_calls : ∀ h sk msg,
      Spec.signCallsF h sk msg ≤ Spec.hashCalls h (Images.submission.run .sign (sk, msg)))
    (sign_cycles : ∀ h sk msg,
      (evalWithAnswerFn h (Images.submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT)
    (sign_queries_bounded : ∀ input,
      Spec.AllQueriesBounded (Images.submission.run .sign input))
    (verify_output : ∀ (h : Hash) (msg : Message) (pk : PublicKey) (sig : UnpackSpec.Wire),
      (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
        if (decide (UnpackSpec.canonical sig) &&
            Spec.v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
          then some () else none)
    (verify_compressions : ∀ h input,
      (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 2389)
    (verify_calls : ∀ (h : Hash) (msg : Message) (pk : PublicKey) (sig : UnpackSpec.Wire),
      (if decide (UnpackSpec.canonical sig) then
        Spec.verifyCallsF h msg (R2aSigWire.decodeSig sig) else 0) ≤
        Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)))
    (verify_cycles : ∀ h input,
      (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 584000)
    (verify_queries_bounded : ∀ input,
      Spec.AllQueriesBounded (Images.submission.run .verify input))
    (security : Security.R2aOutputRefines → Security.R2aCallsLowerBound → Images.submission.Security) :
    ShrincsGolf.Certificate submission 584000 :=
  mkCertificate sign_output sign_compressions sign_calls sign_cycles sign_queries_bounded
    (fun h msg pk sig => verify_output_of_decide (verify_output h msg pk sig))
    (fun h input => (verify_compressions h input).trans (by decide))
    (fun h msg pk sig => verify_calls_of_decide (verify_calls h msg pk sig))
    verify_cycles verify_queries_bounded security

end ShrincsGolfCandidate.R2a.SolutionScaffold
