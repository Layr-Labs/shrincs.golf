import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.J9Sec
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, wire loop): one 27-instruction loop stores the 133 chain slots of the verifier's unpacker; the code behind it moved down by 9,228 bytes.
-- Modified 2026-12-16 (Yukon, route loop): one table-driven loop (39 instructions, 576-byte table that boot moves below the fold tables) replaces the verifier's four path routes; the code behind it moved down by 13,292 bytes.
-- Modified 2026-12-16 (Yukon, link V): removed the verifier's statically unreachable code and relinked the remaining routines; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, packed data): the signer's and the key generator's data segments are stored packed and unpacked in place by a 32-word stage before the boot code; base hashsmasher420 PR 979, itself from matejbester PR 974.

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769

def submission : ShrincsGolf.Submission := Machine.Survive.submission69

theorem signature_bytes : submission.sizes.signature = 2754 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 97311 :=
  Draft.scheduled_bytes submission rfl

theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
