/-!
# `M167_2832` Round-0 weighted codeword law (b16 chain row, shape (6,8,9,9)/11) (`OccLocalWCut0.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 512`, `N_WORDS = 311` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCut0

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 311
abbrev WT_TOTAL : Nat := 512

def wt0 : List Nat := [
  4, 3, 2, 2, 2, 3, 3, 4, 5, 3, 1, 1, 0, 1, 1, 2, 4, 7, 3, 2, 1, 0, 0, 1, 2, 3, 6, 5, 3, 2, 1, 1, 1, 2, 3, 5, 3, 2, 2, 1, 1, 2, 3, 4, 3, 2, 2, 2, 2, 3, 4, 2, 3, 2, 3, 3, 4, 3, 3, 3, 3, 4, 3, 4, 4, 4, 5, 3, 3, 2, 2, 2, 2, 3, 5, 7, 3, 1, 0, 0, 0, 0, 1, 2, 5, 5, 2, 1, 0, 0, 0, 0, 1, 4, 4, 2, 0, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 1, 3, 3, 1, 0, 0, 1, 3, 2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 2, 3, 4, 2, 2, 3, 3, 3, 3, 2, 2, 4, 3, 2, 1, 1, 0, 1, 1, 1, 3, 3, 2, 0, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 2, 3, 4, 4, 3, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 0, 0, 0, 2, 2, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 2, 0, 1, 2, 3, 3, 2, 1, 1, 0, 1, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 1, 3, 0, 0, 1, 2, 1, 1, 0, 0, 1, 3, 3, 2, 0, 0, 2, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 3, 3, 1, 0, 3, 3, 1, 0, 3, 1, 1, 2, 2
]

theorem wt0_length : wt0.length = N_WORDS := by decide +kernel
theorem wt0_sum : wt0.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCut0
