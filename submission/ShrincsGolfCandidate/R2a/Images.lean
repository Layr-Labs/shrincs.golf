import ShrincsGolfCandidate.V3.Images

/-!
# R2a images, as named inside the R2a family

The frozen-v3 R2a images live in `V3/Images.lean` (`SIG_BYTES = 2921`). These abbreviations let
the R2a security chain say `Images.submission` without opening the `V3` namespace.
-/

namespace ShrincsGolfCandidate.R2a.Images

abbrev SIG_BYTES : Nat := ShrincsGolfCandidate.V3.Images.SIG_BYTES
abbrev submission : ShrincsGolf.Submission := ShrincsGolfCandidate.V3.Images.submission

theorem submission_sizes : submission.sizes = ⟨2921⟩ := rfl

end ShrincsGolfCandidate.R2a.Images
