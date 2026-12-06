import ShrincsGolfCandidate.Caps2833.Forest.Digit1R10
import ShrincsGolfCandidate.Caps2833.Forest.Digit0R5B7

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B1 : chunkOK true 5 1 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B10 : chunkOK true 5 10 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B11 : chunkOK true 5 11 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B12 : chunkOK true 5 12 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B13 : chunkOK true 5 13 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B2 : chunkOK true 5 2 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B3 : chunkOK true 5 3 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B4 : chunkOK true 5 4 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B5 : chunkOK true 5 5 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B6 : chunkOK true 5 6 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B7 : chunkOK true 5 7 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B8 : chunkOK true 5 8 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok1R5B9 : chunkOK true 5 9 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
theorem checked1R5 : cellsCheck true 5=true := by
  apply check_of_chunks
  change ∀ b : Fin 14, _
  exact Fin.cases ok1R5B0 (Fin.cases ok1R5B1 (Fin.cases ok1R5B2 (Fin.cases ok1R5B3 (Fin.cases ok1R5B4 (Fin.cases ok1R5B5 (Fin.cases ok1R5B6 (Fin.cases ok1R5B7 (Fin.cases ok1R5B8 (Fin.cases ok1R5B9 (Fin.cases ok1R5B10 (Fin.cases ok1R5B11 (Fin.cases ok1R5B12 (Fin.cases ok1R5B13 (fun z => Fin.elim0 z))))))))))))))
end ShrincsGolfCandidate.Caps2833.Forest
end
