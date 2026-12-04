import ShrincsGolfCandidate.BigRung.GroupedSecurity
import ShrincsGolfCandidate.BigRung.GroupedRate
import ShrincsGolfCandidate.BigRung.GroupedCalls

namespace ShrincsGolfCandidate.BigRung.GroupedSecureOf

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung
open GroupedTransfer

/-- An accepted public expansion can be checked once against the old A39 verifier.
    Its call allowance is paid by the mandatory A39 key generation, including
    on signing histories that use fewer than the lifetime number of requests. -/
theorem secure {S : Sizes}
    (pack : Bytes 3312 → Bytes S.signature) (exp : Expand S Skeleton.sizes)
    (sound : ∀ h msg pk short w, evalWithAnswerFn h (exp msg pk short) = some w →
      pack w = short ∧ evalWithAnswerFn h (Skeleton.Spec.program .verify (msg,pk,w)) = some ())
    (blind : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E) :
    ShrincsSecurityGame.Secure (grouped Skeleton.Spec.program (fun w => some (pack w)) exp) := by
  obtain ⟨E,F⟩ := blind
  apply secure_of_allowance Skeleton.Spec.program (fun w => some (pack w)) exp 2185 300000
  · constructor
    · intro h m pk s w he
      exact congrArg some (sound h m pk s w he).1
    · intro h m pk s w he
      rw [(sound h m pk s w he).2]; rfl
    · intro h m pk s w he
      exact GroupedCalls.verify_ceiling h m pk w
  · intro h sk pk hk
    exact GroupedCalls.keygen_floor h sk
  · exact fun adv Q hQ => GroupedRate.long_sharp E F adv Q hQ
  · exact GroupedRate.overhead

end ShrincsGolfCandidate.BigRung.GroupedSecureOf
