-- PiHiker, modified 2026-12-15. Updated the image sizes for the shorter signer.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
-- Modified 2026-12-15 (follow-up entry on PR 940): verifier shortened by 20 bytes (multiply tail, limb division); sizes updated.
-- Modified 2026-12-15 (follow-up entry on PR 940): the row loop of the seed routine and the chain loop of the owner
-- climb run as interpreted guest code instead of native code; salt-retry limit, native addresses, stream and
-- layout constants updated.
-- Modified 2026-12-15: key generation image and signer interpreter replaced by rayonx's (PR 942), sizes updated.
-- Modified 2026-12-15 (follow-up entry on PR 940): the unused 32-bit store handler and the dead boot store of the signer interpreter removed;
-- handler indices, native addresses and sizes updated.
-- Modified 2026-12-15: key generation stream re-encoded, 2,972 -> 2,956 B; sizes updated.
-- Modified 2026-12-15 (port of the yukonautominer cuts from PR 967): signer 10,568 -> 10,536 B and verifier 5,018 -> 5,002 B; sizes updated.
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
    (submission.image .verify).byteSize = 18494 := by
  have hk : (submission.image .keygen).byteSize = 2956 := KgVm.emu_keygen_byteSize
  have hs : (submission.image .sign).byteSize = 10536 := SgVm.emu_sign_byteSize
  have hv : (submission.image .verify).byteSize = 5002 := verify_byteSize
  rw [hk, hs, hv]

theorem certificate : ShrincsGolf.Certificate submission 551000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
