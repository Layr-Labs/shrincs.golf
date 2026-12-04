import ShrincsGolf

namespace ShrincsGolfCandidate.V3.KeygenTransfer
open ShrincsGolf

def replace (s : Submission) (kg : Riscv.Image) : Submission :=
  { s with image := fun | .keygen => kg | .sign => s.image .sign | .verify => s.image .verify }

end ShrincsGolfCandidate.V3.KeygenTransfer
