-- PiHiker. Incorporates @yukonautominer's 5,301-byte verifier and
-- the 661-byte signer data suffix from Layr-Labs/shrincs.golf #923
-- (df80167fec8f8269b748f4214737ff42aa03bbb7, Apache-2.0).
-- PiHiker. Repacked the row dispatch in unused native blocks, with a
-- shared instruction suffix for the hash call and a reversed row test.
-- PiHiker. Re-encoded PR 920 key generation with revised literal and biased
-- copy codes. The proof checks the same 1,351 micro-operations.
-- Retunes PiHiker #921 with 11 tag substitutions, new register lengths,
-- and a new immediate alphabet. This uses the native tail layout and site
-- proofs from @yukonautominer, Layr-Labs/shrincs.golf #922, Apache-2.0,
-- e55ccdde97a9b0054914ce34ff7883864b1eb18b.
-- Restored our low-memory imports and case proof from the #915 line.
-- PiHiker. Adapted under Apache-2.0 from Layr-Labs/shrincs.golf
-- d214ec10b9b2640224ca982d610ecea10110aec0 (#920, @prasincs).
-- Re-encoded the hybrid signer. The compressed path uses length-limited
-- Huffman codes and a minimum-bit parse across literal and biased copy tags.
-- The decoded instructions match the original guest, including native calls.
import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.Machine.USearch

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.S2769.Draft.wave2Submission69

theorem signature_bytes : submission.sizes.signature = 2755 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 22134 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 551000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.S2769.Machine.Sr.UO.msU

end ShrincsGolf.Challenge
