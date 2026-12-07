/-!
# `M167_2832` Round-11 2D-opt weighted codeword law (10,16,20)/21: canonical weight list (`OccLocalWCutL.lean`)
`wtL[k]` is the weight of word `k` in lexicographic order (`Wt = 512`, `171` words).
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutL

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 171
abbrev WT_TOTAL : Nat := 512

def wtL : List Nat := [
  8, 6, 6, 5, 4, 4, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0, 8, 7, 6, 6, 5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 0, 7, 6, 6, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 2, 1, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 4, 4, 2, 0, 0, 1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 0, 0, 0, 1, 1, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 5, 5, 5, 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 5, 5, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 5
]

theorem wtL_length : wtL.length = N_WORDS := by decide +kernel
theorem wtL_sum : wtL.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutL
