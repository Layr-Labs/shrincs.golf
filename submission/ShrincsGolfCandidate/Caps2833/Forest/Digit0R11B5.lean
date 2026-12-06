import ShrincsGolfCandidate.Caps2833.Forest.Digit1R10

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B5 : chunkOK false 11 5 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B6 : chunkOK false 11 6 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B7 : chunkOK false 11 7 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
theorem checked0R11 : cellsCheck false 11=true := by
  apply check_of_chunks
  change ∀ b : Fin 8, _
  exact Fin.cases ok0R11B0 (Fin.cases ok0R11B1 (Fin.cases ok0R11B2 (Fin.cases ok0R11B3 (Fin.cases ok0R11B4 (Fin.cases ok0R11B5 (Fin.cases ok0R11B6 (Fin.cases ok0R11B7 (fun z => Fin.elim0 z))))))))
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B0 : chunkOK false 5 0 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B1 : chunkOK false 5 1 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B10 : chunkOK false 5 10 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B11 : chunkOK false 5 11 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B12 : chunkOK false 5 12 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B2 : chunkOK false 5 2 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B3 : chunkOK false 5 3 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B4 : chunkOK false 5 4 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B5 : chunkOK false 5 5 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R5B6 : chunkOK false 5 6 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end
