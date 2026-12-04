import ShrincsGolfCandidate.V3.Compact2942.Join
set_option maxRecDepth 16000
namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.V3.Compact2942
def submission : Submission := VerifyImage.submission
theorem signature_bytes : submission.sizes.signature = 2942 := rfl
theorem layout_offsets : submission.layout = {message:=48,secretKey:=0,publicKey:=32,signature:=128} := rfl
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 10908 := Admission.bytes
theorem certificate : Certificate submission 560400 := Join.certificate
end ShrincsGolf.Challenge
