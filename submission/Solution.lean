import ShrincsGolf
import ShrincsGolfCandidate.S2795.Certificate
import ShrincsGolfCandidate.S2795.Machine.Top

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission :=
  ShrincsGolfCandidate.S2795.Budgets.sub95 ShrincsGolfCandidate.S2795.Machine.Img.layout95 ShrincsGolfCandidate.S2795.Machine.Img.images95

theorem signature_bytes : submission.sizes.signature = 2790 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 15822 := by decide +kernel

theorem certificate : ShrincsGolf.Certificate submission 558000 := by
  unfold submission
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ShrincsGolfCandidate.S2795.Machine.Specs.machine_ok
  exact ShrincsGolfCandidate.S2795.certificate_of_machine h1 h2 h3 h4 h5 le_rfl h6

end ShrincsGolf.Challenge
