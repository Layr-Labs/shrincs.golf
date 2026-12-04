import ShrincsGolfCandidate.Bgs4.WidthSignedWire
import ShrincsGolfCandidate.Bgs4.WidthVerified
import ShrincsGolfCandidate.Bgs4.WidthCharge
import ShrincsGolfCandidate.Bgs4.WidthTransferGame

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Security.FiniteTable

/-- Strong adaptive random-oracle security of the actual 2,989-byte public programs. -/
theorem ideal_secure : IdealSecure programs := WidthTranslate.ideal_secure
  (C := reconstruct) (D := recover)
  { key := fun _ _ => rfl
    keyCredit := WidthQueryCredit.keygen
    sign := WidthSigner.public_sign
    signCredit := WidthTranslate.sign_credit
    expandCost := recover_calls
    longCost := WidthTranslate.verify_cost
    sound := accepted_transfer }

end ShrincsGolfCandidate.Bgs4.WidthPublic
#print axioms ShrincsGolfCandidate.Bgs4.WidthPublic.ideal_secure
