import ShrincsGolf
import ShrincsGolfCandidate.Match.SkelSolution
import ShrincsGolfCandidate.Match.Machine.USearch

namespace ShrincsGolf.Challenge

/-! The S = 2,757 construction, including the salt survival bound and doubled leaves,
is from matejbester's dc2f4a29. The compressed images are ported from tree w.
The VM and earlier image cuts build on 198814c8 and 9d7bfeb7. The single-site
inlining pass follows abb02a1d. The VM register and Huffman review follows a8682898. -/

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.S2769.Machine.Vm.emuSubmission69

theorem signature_bytes : submission.sizes.signature = 2757 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 18546 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 551400 :=
  ShrincsGolfCandidate.S2769.Draft.emu_certificate_of_open ShrincsGolfCandidate.S2769.Machine.Sr.UO.msU

end ShrincsGolf.Challenge
