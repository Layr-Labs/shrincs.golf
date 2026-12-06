import ShrincsGolfCandidate.Caps2833.Forest.Digit1R10
import ShrincsGolfCandidate.Caps2833.Forest.Digit0R11B5

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B7 : chunkOK false 5 7 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B8 : chunkOK false 5 8 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B9 : chunkOK false 5 9 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
theorem checked0R5 : cellsCheck false 5=true := by
  apply check_of_chunks
  change ∀ b : Fin 13, _
  exact Fin.cases ok0R5B0 (Fin.cases ok0R5B1 (Fin.cases ok0R5B2 (Fin.cases ok0R5B3 (Fin.cases ok0R5B4 (Fin.cases ok0R5B5 (Fin.cases ok0R5B6 (Fin.cases ok0R5B7 (Fin.cases ok0R5B8 (Fin.cases ok0R5B9 (Fin.cases ok0R5B10 (Fin.cases ok0R5B11 (Fin.cases ok0R5B12 (fun z => Fin.elim0 z)))))))))))))
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B0 : chunkOK true 11 0 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B1 : chunkOK true 11 1 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B2 : chunkOK true 11 2 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B3 : chunkOK true 11 3 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B4 : chunkOK true 11 4 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B5 : chunkOK true 11 5 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B6 : chunkOK true 11 6 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R11B7 : chunkOK true 11 7 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
theorem checked1R11 : cellsCheck true 11=true := by
  apply check_of_chunks
  change ∀ b : Fin 8, _
  exact Fin.cases ok1R11B0 (Fin.cases ok1R11B1 (Fin.cases ok1R11B2 (Fin.cases ok1R11B3 (Fin.cases ok1R11B4 (Fin.cases ok1R11B5 (Fin.cases ok1R11B6 (Fin.cases ok1R11B7 (fun z => Fin.elim0 z))))))))
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B0 : chunkOK true 5 0 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end
