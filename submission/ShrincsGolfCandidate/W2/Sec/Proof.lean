import ShrincsGolfCandidate.W2.Sec.Coupling

/-!
# Wave 2 (`S = 4,228 B`) Adaptive Strong-EUF-CMA Security Proof

Exports the final security theorems for the clean-room Wave 2 SPHINCS+C / FORS+C / WOTS+C
scheme on the trusted counted game (`ShrincsGolf.Submission.Security`):
* `spec_security`: adaptive strong-EUF-CMA bound directly on `Spec.specSecurityExperiment`
  (`∀ adversary Q, 1 ≤ Q → Pr[won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤ Q / 2^128`),
  plugging directly into `W2.Res.W2_certificate_of_spec_security`.
* `security_of_refines`: transports `spec_security` to `submission.Security` for any submission
  satisfying `Spec.Refines submission` via `Spec.securityExperiment_eq_spec`.
-/

namespace ShrincsGolfCandidate.W2.Sec.Proof
open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Sec.BlindCore
open ShrincsGolfCandidate.W2.Sec.BlindReduction
open ShrincsGolfCandidate.W2.Sec.SpecModel
open ShrincsGolfCandidate.W2.Sec.Preplant
open ShrincsGolfCandidate.W2.Sec.Coupling

noncomputable local instance : SampleableType (Table w2Config.Source) :=
  inferInstanceAs (SampleableType (Table W2Source))

/-- **Wave 2 Specification Adaptive Strong-EUF-CMA Security:** for any classical adaptive adversary
making at most `Q ≥ 1` raw hash calls (counting all signing and verification work) and at most
`LIFETIME = 2^40` signing queries, the probability of outputting a fresh verified forgery `(m*, sig*)`
is at most `Q / 2^128`. -/
theorem spec_security :
    ∀ (adversary : Adversary W2_SIZES) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤
        (Q : ENNReal) / (2 : ENNReal) ^ SECURITY_BITS := by
  intro adversary Q hQ
  exact w2Config.blind_security_of_coupling
    (specSecurityExperiment adversary)
    w2RestLaw w2MkEnv w2MkEnv_tape
    (exposedGame adversary) (hasReservedHonest_exposedGame adversary)
    Q hQ (fun _ => w2_coupling_bound adversary Q)

/-- **Wave 2 Submission Adaptive Strong-EUF-CMA Security:** any submission refining `W2.Spec`
satisfies `submission.Security`. -/
theorem security_of_refines {submission : Submission} (href : Refines submission) :
    submission.Security := by
  intro adversary Q hQ
  rw [securityExperiment_eq_spec href adversary]
  exact spec_security (cast (congrArg Adversary href.sizes_eq) adversary) Q hQ

end ShrincsGolfCandidate.W2.Sec.Proof

#print axioms ShrincsGolfCandidate.W2.Sec.Proof.spec_security
#print axioms ShrincsGolfCandidate.W2.Sec.Proof.security_of_refines
