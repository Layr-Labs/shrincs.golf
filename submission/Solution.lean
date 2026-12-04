import ShrincsGolfCandidate.V3.Compact2943.Join
import ShrincsGolfCandidate.V3.Compact2943.LeafKeygen
set_option maxRecDepth 16000
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.V3.Compact2943
def submission : Submission := LeafKeygen.submission
theorem signature_bytes : submission.sizes.signature = 2943 := rfl
theorem layout_offsets : submission.layout = {message:=48,secretKey:=0,publicKey:=32,signature:=128} := rfl
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 10584 := LeafKeygen.bytes
theorem certificate : Certificate submission 544400 := LeafKeygen.certificate Join.certificate
end ShrincsGolf.Challenge
