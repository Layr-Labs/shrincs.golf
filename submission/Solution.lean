-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): keygen 7,114 and signer 24,800 (PR 1043), verifier 9,632 (PR 1042), total 41,546 bytes.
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
    (submission.image .verify).byteSize = 38030 :=
  Draft.scheduled_bytes submission rfl
theorem certificate : ShrincsGolf.Certificate submission 550800 :=
  Draft.certificate_of_open ShrincsGolfCandidate.J9.ideal_secure_j9
end ShrincsGolf.Challenge
