import ShrincsGolfCandidate.Wct5.GroupedSound
import ShrincsGolfCandidate.Wct5.GroupedPrograms
import ShrincsGolfCandidate.Wct5.Security.H43Cost
import ShrincsGolfCandidate.Wct5.Security.BlindBound

namespace ShrincsGolfCandidate.Wct5.GroupedIdeal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme GroupedScheme GroupedWire Security Security.FiniteTable
open GroupedTransfer.H43Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- Expansion recovers an accepted long signature. The cost of verifying that
    signature is absorbed using separate occupancy bounds for short and long histories. -/
theorem ideal_secure : IdealSecure programs := by
  refine GroupedTransfer.secure_of_allowance idealProgram (fun w => some (pack w)) expand
    2808 20000 ?_ ?_ rate ?_ ?_
  · refine ⟨?_,?_,fun h m pk _ w _ => GroupedTransfer.H43Cost.calls_verifyIdeal_le h (m,pk,w)⟩
    · intro h m pk s w hit
      exact congrArg some (expand_sound h m pk s w hit).1
    · intro h m pk s w hit
      change (evalWithAnswerFn h (verifyIdeal (m,pk,w))).isSome = true
      rw [(expand_sound h m pk s w hit).2]
      rfl
  · intro h sk pk hk
    exact (by decide : 20000 ≤ 366591).trans (GroupedTransfer.H43Cost.calls_keygenIdeal h sk).ge
  · intro adv Q _
    apply BlindBound.ideal_scaled adv Q (occupancyUnits Q)
    apply WctOccupancy.expected_coverage_scaled
    unfold occupancyUnits
    split_ifs with small
    · exact WctOccupancy.occupancy_small _ ((Nat.min_le_left _ _).trans small)
    · exact WctOccupancy.occupancy_large _ (Nat.min_le_right _ _)
  · intro Q floor
    exact overhead floor

end ShrincsGolfCandidate.Wct5.GroupedIdeal
