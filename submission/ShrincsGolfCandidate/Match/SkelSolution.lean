-- PiHiker, modified 2026-12-15. Update the image sizes in the certificate comment.
-- Modified 2026-12-15 for the follow-up entry: signer and keygen streams re-encoded; sizes updated.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SearchP6
import ShrincsGolfCandidate.Match.Machine.SignAll
import ShrincsGolfCandidate.Match.J9Sec

/-! The 2,755-byte certificate for the three installed images (2,996 + 11,028 + 5,038 = 19,062 B). -/
namespace ShrincsGolfCandidate.S2769.Draft

open ShrincsGolf
open ShrincsGolfCandidate.S2769.Machine

section
variable (ideal_secure_j9 : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
  (sizes := Red.Sizes69) Red.idealProgram)
include ideal_secure_j9

theorem certificate_of_open : ShrincsGolf.Certificate submission69Emu 551000 :=
  SearchP.certificateP ideal_secure_j9 admission69Emu programs_ok_emu
    (verify_cycles_shared rfl) (by decide)

end

end ShrincsGolfCandidate.S2769.Draft
