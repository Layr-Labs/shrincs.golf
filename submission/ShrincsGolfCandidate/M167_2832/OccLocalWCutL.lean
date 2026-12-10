/-!
# `M167_2832` Round-11 weighted codeword law (b16 chain row, shape (9,14,19)/20) (`OccLocalWCutL.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 512`, `N_WORDS = 143` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutL

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 143
abbrev WT_TOTAL : Nat := 512

def wtL : List Nat := [
  8, 7, 6, 5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 0, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 2, 1, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 3, 3, 2, 2, 2, 6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 0, 1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 2, 0, 0, 0, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 0, 0, 0, 0, 1, 2, 3, 3, 4, 5, 5, 5, 6, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 5, 6
]

theorem wtL_length : wtL.length = N_WORDS := by decide +kernel
theorem wtL_sum : wtL.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutL
