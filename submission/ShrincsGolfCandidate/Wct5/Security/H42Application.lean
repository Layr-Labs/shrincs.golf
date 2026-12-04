import ShrincsGolfCandidate.Wct5.Security.GroupedH42
import ShrincsGolfCandidate.Wct5.Security.H42Cost

namespace GroupedTransfer
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Security
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
open scoped ENNReal

/-- The H42 wrapper discharges the keygen floor, verification charge, sharp UF bound and
    numeric allowance. Only canonical re-encoding and validity of the expanded signature remain. -/
theorem h42_grouped_secure {S : Sizes} (pack : Quotient wct5Sizes S) (exp : Expand S wct5Sizes)
    (repack : ∀ h m pk s l, evalWithAnswerFn h (exp m pk s) = some l → pack l = some s)
    (accept : ∀ h m pk s l, evalWithAnswerFn h (exp m pk s) = some l →
      (evalWithAnswerFn h (verifyIdeal (m,pk,l))).isSome) :
    IdealSecure (grouped idealProgram pack exp) := by
  apply secure_of_allowance idealProgram pack exp VERIFY_MAX_BLOCKS 387071
  · exact ⟨repack,accept,fun h m pk _ l _ => H42Cost.calls_verifyIdeal_le h (m,pk,l)⟩
  · intro h sk _ _
    exact (H42Cost.calls_keygenIdeal h sk).ge
  · exact fun adv Q _ => BlindBound.ideal_secure_margin adv Q
  · intro Q hQ
    apply BlindBound.fixed_overhead
    exact (by decide : 241 * VERIFY_MAX_BLOCKS ≤ 15 * 387071).trans (Nat.mul_le_mul_left 15 hQ)

end GroupedTransfer
