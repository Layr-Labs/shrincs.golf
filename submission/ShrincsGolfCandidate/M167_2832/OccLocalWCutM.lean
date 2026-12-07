/-!
# `M167_2832` Middle-rounds 2D-opt weighted codeword law (7,8,8,4)/10: canonical weight list (`OccLocalWCutM.lean`)
`wtM[k]` is the weight of word `k` in lexicographic order (`Wt = 2000`, `212` words).
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutM

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 212
abbrev WT_TOTAL : Nat := 2000

def wtM : List Nat := [
  4, 9, 15, 3, 5, 9, 17, 2, 4, 6, 12, 23, 2, 3, 6, 10, 19, 3, 5, 7, 10, 17, 6, 7, 8, 11, 17, 10, 10, 11, 13, 17, 14, 14, 16, 19, 19, 21, 22, 9, 10, 13, 20, 9, 7, 8, 12, 22, 9, 6, 5, 8, 16, 10, 6, 4, 6, 13, 13, 8, 5, 6, 12, 16, 11, 7, 7, 11, 14, 10, 8, 10, 14, 11, 11, 17, 15, 9, 10, 11, 14, 23, 11, 7, 7, 9, 14, 13, 6, 4, 6, 11, 15, 7, 4, 5, 10, 18, 10, 5, 4, 8, 13, 7, 5, 7, 10, 6, 6, 10, 7, 12, 8, 9, 10, 12, 16, 11, 8, 7, 8, 11, 14, 7, 5, 6, 9, 16, 9, 4, 5, 8, 12, 6, 4, 7, 8, 4, 5, 7, 4, 7, 7, 9, 10, 10, 12, 12, 9, 8, 8, 9, 14, 9, 6, 6, 8, 11, 6, 5, 7, 8, 5, 5, 6, 4, 5, 7, 9, 10, 10, 10, 11, 9, 9, 9, 8, 10, 8, 8, 7, 8, 6, 6, 6, 5, 5, 6, 9, 11, 11, 9, 10, 11, 11, 9, 9, 9, 8, 8, 7, 6, 8, 12, 13, 10, 12, 14, 11, 12, 10, 8
]

theorem wtM_length : wtM.length = N_WORDS := by decide +kernel
theorem wtM_sum : wtM.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutM
