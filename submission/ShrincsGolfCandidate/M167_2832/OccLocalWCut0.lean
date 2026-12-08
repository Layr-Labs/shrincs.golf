/-!
# `M167_2832` Round-0 weighted codeword law (W19 S=2810B, F1 0ML) (`OccLocalWCut0.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 512`, `N_WORDS = 227` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCut0

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 227
abbrev WT_TOTAL : Nat := 512

def wt0 : List Nat := [
  0, 0, 0, 0, 0, 1, 3, 2, 1, 1, 1, 2, 5, 4, 4, 4, 3, 3, 3, 4, 6, 1, 3, 5, 5, 5, 4, 4, 4, 0, 3, 5, 5, 5, 4, 3, 0, 2, 4, 5, 4, 3, 0, 3, 4, 4, 3, 0, 3, 4, 3, 4, 2, 1, 1, 2, 4, 6, 10, 3, 1, 1, 1, 1, 3, 10, 8, 3, 1, 0, 0, 0, 1, 5, 5, 1, 0, 0, 0, 0, 3, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 2, 2, 1, 3, 3, 6, 6, 4, 4, 4, 4, 4, 4, 4, 6, 7, 3, 1, 0, 0, 0, 1, 5, 5, 1, 0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 2, 3, 0, 0, 0, 1, 3, 0, 0, 1, 3, 1, 3, 3, 5, 0, 2, 4, 5, 6, 5, 4, 2, 3, 2, 1, 0, 0, 1, 3, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 1, 3, 0, 0, 1, 3, 1, 2, 4, 4, 3, 0, 1, 3, 5, 4, 3, 1, 1, 2, 1, 1, 2, 3, 2, 1, 0, 0, 2, 3, 0, 0, 2, 3, 1, 2, 4, 4, 2, 0, 0, 1, 1, 1, 0, 0, 2, 3, 4, 3, 1, 3, 3, 3, 2, 4, 4, 3, 4, 2
]

theorem wt0_length : wt0.length = N_WORDS := by decide +kernel
theorem wt0_sum : wt0.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCut0
