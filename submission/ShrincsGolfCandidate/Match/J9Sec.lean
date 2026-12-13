import ShrincsGolfCandidate.Match.J9Table92

namespace ShrincsGolfCandidate.J9

open S2769.Red S2795.Transfer
export Salt92 (winBillJ8_of_windows)

theorem winBillJ9 : J8.WinBillJ8 (capOf Salt92.windows) :=
  winBillJ8_of_windows

theorem ideal_secure_j9 : IdealSecure (sizes := Sizes69) idealProgram :=
  J8.ideal_secure_j8 (capOf Salt92.windows) winBillJ9

end ShrincsGolfCandidate.J9
