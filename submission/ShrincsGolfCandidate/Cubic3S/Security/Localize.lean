import ShrincsGolfCandidate.Cubic3S.Security.LocalizeHonest
import ShrincsGolfCandidate.Cubic3S.Security.LocalizeBackward

/-!
# Cubic3S Track S1: Honest Evaluation & Deterministic Forgery Localization (`Localize.lean`)

Umbrella module (split for build memory/time and parallel repair):
1. `LocalizeCanon`: canonical signature constructors, `honestWotsSearch`, `TrialRejected`.
2. `LocalizeHonest`: honest evaluation under `AgreesOnCircuit`.
3. `LocalizeBackward`: `GoodVerificationRun`, backward verification, `localize_forgery`.

All declarations live in namespace `ShrincsGolfCandidate.Cubic3S.Security.Localize`.
-/
