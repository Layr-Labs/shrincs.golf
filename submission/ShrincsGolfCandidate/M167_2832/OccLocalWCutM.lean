/-!
# `M167_2832` Middle-round weighted codeword law (S=2823B, 2nd-moment autodiff 0ML) (`OccLocalWCutM.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 2048`, `N_WORDS = 212` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutM

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 212
abbrev WT_TOTAL : Nat := 2048

def wtM : List Nat := [
  5, 9, 16, 4, 6, 9, 18, 2, 4, 7, 12, 23, 2, 4, 6, 10, 19, 3, 5, 7, 10, 17, 6, 7, 8, 11, 16, 10, 10, 11, 13, 17, 14, 14, 15, 18, 19, 20, 21, 10, 11, 13, 21, 10, 8, 8, 12, 22, 10, 6, 6, 8, 16, 11, 6, 5, 7, 13, 13, 8, 5, 6, 12, 16, 11, 7, 7, 11, 14, 10, 9, 11, 14, 12, 12, 17, 16, 10, 10, 11, 14, 22, 12, 8, 7, 9, 14, 13, 6, 4, 6, 11, 15, 7, 4, 5, 10, 17, 10, 5, 4, 9, 13, 7, 5, 8, 10, 7, 7, 10, 8, 13, 9, 10, 10, 11, 15, 12, 8, 7, 8, 11, 14, 7, 5, 6, 9, 16, 9, 5, 5, 9, 12, 6, 5, 8, 9, 5, 6, 7, 5, 8, 8, 9, 10, 10, 12, 12, 9, 8, 8, 9, 14, 9, 6, 6, 8, 11, 7, 6, 8, 8, 5, 6, 6, 5, 5, 7, 9, 10, 10, 10, 11, 10, 9, 9, 8, 10, 8, 8, 8, 8, 7, 7, 7, 5, 5, 6, 9, 11, 11, 9, 10, 11, 11, 9, 10, 10, 8, 8, 7, 6, 8, 12, 13, 10, 12, 14, 11, 12, 10, 9
]

theorem wtM_length : wtM.length = N_WORDS := by decide +kernel
theorem wtM_sum : wtM.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutM
