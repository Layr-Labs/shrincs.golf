import ShrincsGolfCandidate.V3.Compact2943.VerifyImage
namespace ShrincsGolfCandidate.V3.Compact2943.Admission
open ShrincsGolf
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
theorem valid : VerifyImage.submission.Admission := by decide +kernel
theorem bytes : (VerifyImage.submission.image .keygen).byteSize +
    (VerifyImage.submission.image .sign).byteSize + (VerifyImage.submission.image .verify).byteSize = 10572 := by
  change Images.keygenImage.byteSize + SignImage.image.byteSize + VerifyImage.image.byteSize = 10572
  rw [Images.keygen_bytes,SignImage.size,VerifyImage.size]
end ShrincsGolfCandidate.V3.Compact2943.Admission
