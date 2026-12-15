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
    (submission.image .verify).byteSize = 22436 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 551000 :=
  ShrincsGolfCandidate.S2769.Draft.certificate_of_open ShrincsGolfCandidate.S2769.Machine.Sr.UO.msU

end ShrincsGolf.Challenge
