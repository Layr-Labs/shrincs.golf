/-!
# `M167_2832` Middle-round weighted codeword law (W19 S=2810B, F1 0ML) (`OccLocalWCutM.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 2048`, `N_WORDS = 212` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutM

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 212
abbrev WT_TOTAL : Nat := 2048

def wtM : List Nat := [
  6, 10, 16, 4, 7, 10, 18, 3, 5, 7, 12, 22, 3, 4, 7, 10, 18, 4, 5, 7, 10, 16, 7, 7, 8, 11, 16, 11, 10, 10, 12, 16, 14, 14, 15, 17, 19, 19, 20, 10, 11, 13, 20, 10, 8, 9, 13, 21, 10, 7, 6, 9, 15, 11, 7, 5, 7, 13, 13, 8, 6, 7, 11, 15, 10, 7, 7, 11, 14, 10, 9, 11, 14, 12, 12, 17, 15, 10, 10, 11, 14, 21, 11, 8, 7, 9, 14, 12, 7, 5, 6, 11, 14, 7, 4, 5, 10, 16, 9, 5, 5, 9, 12, 7, 6, 8, 10, 7, 7, 11, 9, 13, 9, 9, 10, 11, 15, 12, 8, 7, 8, 11, 14, 8, 5, 6, 9, 15, 9, 5, 5, 9, 11, 7, 5, 8, 9, 6, 6, 8, 6, 8, 8, 9, 9, 10, 11, 12, 9, 8, 8, 9, 13, 9, 7, 7, 8, 10, 7, 6, 8, 8, 6, 6, 7, 5, 6, 8, 9, 9, 10, 10, 11, 10, 9, 9, 8, 10, 8, 8, 8, 8, 7, 7, 7, 6, 6, 8, 9, 10, 10, 9, 10, 10, 10, 9, 10, 9, 8, 8, 7, 7, 9, 11, 12, 10, 12, 13, 10, 11, 10, 9
]

theorem wtM_length : wtM.length = N_WORDS := by decide +kernel
theorem wtM_sum : wtM.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutM
