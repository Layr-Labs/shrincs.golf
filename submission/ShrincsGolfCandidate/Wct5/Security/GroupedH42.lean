import ShrincsGolfCandidate.Wct5.Security.GroupedSecurity
import ShrincsGolfCandidate.Wct5.Security.BlindBound

namespace GroupedTransfer
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5.Security
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
open scoped ENNReal
variable {L S : Sizes}

/-- Concrete security accounting for 3,449-byte grouped signatures and 2,785 final
    long-verification calls. The long scheme supplies its margin and its keygen cost. -/
theorem secure_3449 (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (refineSig : Refinement p pack exp 2785)
    (floor : ∀ h sk pk, evalWithAnswerFn h (p .keygen sk) = some pk → 44746 ≤ calls h (p .keygen sk))
    (sharp : ∀ adv Q, Pr[winAt Q | experiment p adv] ≤ (Q : ENNReal) * (241 / 2^135)) :
    IdealSecure (grouped p pack exp) := by
  apply secure_of_allowance p pack exp 2785 44746 refineSig floor
    (fun Q => (Q : ENNReal) * (241 / 2^135)) (fun adv Q _ => sharp adv Q)
  intro Q hQ
  apply BlindBound.fixed_overhead
  omega

end GroupedTransfer
