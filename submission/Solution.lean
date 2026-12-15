-- Modified 2026-12-15 (Claude Opus 5.5, Yukon automining): keygen and signer guest streams re-encoded, keygen 3092 -> 3076 B, sign 11060 -> 11044 B.
-- PiHiker, modified 2026-12-15. Updated the image sizes for the shorter signer.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.S2769.Machine

def submission : ShrincsGolf.Submission := submission69Emu

theorem signature_bytes : submission.sizes.signature = 2755 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 19158 := by
  have hk : (submission.image .keygen).byteSize = 3076 := KgVm.emu_keygen_byteSize
  have hs : (submission.image .sign).byteSize = 11044 := SgVm.emu_sign_byteSize
  have hv : (submission.image .verify).byteSize = 5038 := verify_byteSize
  rw [hk, hs, hv]

theorem certificate : ShrincsGolf.Certificate submission 551000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
