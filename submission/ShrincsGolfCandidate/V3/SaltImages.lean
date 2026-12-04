import ShrincsGolfCandidate.V3.Images
namespace ShrincsGolfCandidate.V3.SaltImages
open ShrincsGolf
def submission : Submission := {Images.submission with sizes := ⟨2939⟩}
theorem admission : submission.Admission := by decide +kernel
end ShrincsGolfCandidate.V3.SaltImages
