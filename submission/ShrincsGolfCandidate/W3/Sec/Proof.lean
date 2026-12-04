import ShrincsGolfCandidate.W3.Sec.Coupling

/-!
# Wave 3 (`S = 3,939 B`, `B2`) Adaptive Strong-EUF-CMA Security Proof

Exports the final security theorems for the clean-room Wave 3 SPHINCS+C / CPORS+FP / WOTS+C
scheme on the trusted counted game (`ShrincsGolf.Submission.Security`):
* `spec_security`: adaptive strong-EUF-CMA bound directly on `Spec.specSecurityExperiment`
  (`∀ adversary Q, 1 ≤ Q → Pr[won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤ Q / 2^127`),
  plugging directly into `W3.Res.W3_certificate_of_spec_security`.
* `security_of_refines`: transports `spec_security` to `submission.Security` for any submission
  satisfying `Spec.Refines submission` via `Spec.securityExperiment_eq_spec`.
-/

namespace ShrincsGolfCandidate.W3.Sec.Proof
open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.BlindReduction
open ShrincsGolfCandidate.W3.Sec.SpecModel
open ShrincsGolfCandidate.W3.Sec.Preplant
open ShrincsGolfCandidate.W3.Sec.Coupling

noncomputable local instance : SampleableType (Table w3Config.Source) :=
  inferInstanceAs (SampleableType (Table W3Source))

/-- **Wave 3 Specification Adaptive Strong-EUF-CMA Security:** for any classical adaptive adversary
making at most `Q ≥ 1` raw hash calls (counting all keygen, signing, and verification work) and at
most `LIFETIME = 2^40` signing queries, the probability of outputting a fresh verified forgery
`(m*, sig*)` is at most `Q / 2^127`. -/
theorem spec_security :
    ∀ (adversary : Adversary W3_SIZES) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤
        (Q : ENNReal) / (2 : ENNReal) ^ SECURITY_BITS := by
  intro adversary Q _
  exact w3Config.blind_security_of_coupling
    (specSecurityExperiment adversary)
    w3RestLaw w3MkEnv w3MkEnv_tape
    (exposedGame adversary) (startsWithKeygen_exposedGame adversary)
    Q (w3_zero_of_lt_qkg adversary Q) (fun _ _ => w3_coupling_bound adversary Q)

/-- **Wave 3 Submission Adaptive Strong-EUF-CMA Security:** any submission refining `W3.Spec`
satisfies `submission.Security`. -/
theorem security_of_refines {submission : Submission} (href : Refines submission) :
    submission.Security := by
  intro adversary Q hQ
  rw [securityExperiment_eq_spec href adversary]
  exact spec_security (cast (congrArg Adversary href.sizes_eq) adversary) Q hQ

end ShrincsGolfCandidate.W3.Sec.Proof

#print axioms ShrincsGolfCandidate.W3.Sec.Proof.spec_security
#print axioms ShrincsGolfCandidate.W3.Sec.Proof.security_of_refines
