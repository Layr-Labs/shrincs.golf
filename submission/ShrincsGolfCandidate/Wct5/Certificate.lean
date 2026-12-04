import ShrincsGolfCandidate.Wct5.BipIdeal
import ShrincsGolfCandidate.Wct5.BipMachine

namespace ShrincsGolfCandidate.Wct5.Certificate

open ShrincsGolfCandidate.Wct5

theorem certificate : ShrincsGolf.Certificate Machine.Images.bipSubmission 684600 :=
  BipMachine.certify BipIdeal.ideal_secure

end ShrincsGolfCandidate.Wct5.Certificate
