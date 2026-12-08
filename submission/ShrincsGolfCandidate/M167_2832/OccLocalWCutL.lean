/-!
# `M167_2832` Round-11 weighted codeword law (W19 S=2810B, F1 0ML) (`OccLocalWCutL.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 512`, `N_WORDS = 93` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutL

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 93
abbrev WT_TOTAL : Nat := 512

def wtL : List Nat := [
  12, 11, 9, 8, 7, 6, 5, 4, 3, 3, 2, 2, 11, 10, 9, 8, 8, 7, 6, 5, 4, 4, 4, 3, 9, 8, 8, 8, 7, 7, 6, 6, 5, 5, 5, 4, 6, 7, 7, 7, 7, 7, 6, 6, 5, 5, 5, 6, 3, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 0, 2, 3, 4, 5, 6, 6, 6, 6, 7, 8, 4, 0, 0, 1, 3, 4, 5, 6, 6, 7, 8, 8, 0, 0, 0, 1, 3, 4, 6, 7, 8, 8
]

theorem wtL_length : wtL.length = N_WORDS := by decide +kernel
theorem wtL_sum : wtL.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutL
