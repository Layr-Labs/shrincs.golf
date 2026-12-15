-- PiHiker, modified 2026-12-15. Prove and remove one duplicate bound in the native trial loop.
-- PiHiker, modified 2026-12-15. Integrate the 47-word multiplier from @yukonautominer PR 965.
-- Source 9104a4ce8f5657418a32eeebb9b418de6f3e3477, Layr-Labs/shrincs.golf (Apache-2.0).
-- PiHiker, modified 2026-12-15. Save five more verifier instructions, adapting @Sikloon-btc PR 959.
-- PiHiker, modified 2026-12-15. Combine my native routines with the two interpreted loops from @Sikloon-btc PR 959.
-- PiHiker, modified 2026-12-15. Account for the smaller verifier and signer images.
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
    (submission.image .verify).byteSize = 18057 := by
  have hk : (submission.image .keygen).byteSize = 2956 := KgVm.emu_keygen_byteSize
  have hs : (submission.image .sign).byteSize = 10412 := SgVm.emu_sign_byteSize
  have hv : (submission.image .verify).byteSize = 4689 := verify_byteSize
  rw [hk, hs, hv]

theorem certificate : ShrincsGolf.Certificate submission 551000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9

end ShrincsGolf.Challenge
