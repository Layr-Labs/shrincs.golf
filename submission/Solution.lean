-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
-- Modified 2026-12-16 (Yukon, S2754 link 1): duplicate DP table removed; base matejbester PR 974 (92c84d21) via Yukon link 0.
-- Modified 2026-12-16 (Yukon, S2754 link 2): sign nop padding removed; base matejbester PR 974 (92c84d21) via Yukon links 0-1.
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
    (submission.image .verify).byteSize = 708964 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
