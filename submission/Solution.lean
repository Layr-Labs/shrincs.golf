-- Modified 2026-12-16 (Yukon, merge E): frontier c39279f6 verifier combined with the A1/A2 signer, FoldGen key generator and Exp-Golomb lane-LZ signer data.
-- Modified 2026-12-16 (Yukon, link D): verify change from Sikloon-btc PR 981 (6e7b0312) stacked with Yukon links A1 and A2; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link A1): never-executed nop padding removed; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769

def submission : ShrincsGolf.Submission := Machine.Survive.submission69

theorem signature_bytes : submission.sizes.signature = 2754 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 94940 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
