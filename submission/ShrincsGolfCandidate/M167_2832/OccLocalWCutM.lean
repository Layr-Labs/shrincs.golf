/-!
# `M167_2832` Middle-round weighted codeword law (b16 chain row, shape (6,7,7,4)/9) (`OccLocalWCutM.lean`)
Canonical weight list (`W` = rank multiplicities, `Wt = 2048`, `N_WORDS = 167` in `enumCW` order).
Data only, no import, so Params / BgsCode (rank map) and weighted local-table certificates read ONE literal.
-/

namespace ShrincsGolfCandidate.M167_2832.OccLocalWCutM

set_option maxRecDepth 4096

abbrev N_WORDS : Nat := 167
abbrev WT_TOTAL : Nat := 2048

def wtM : List Nat := [
  8, 14, 20, 7, 9, 12, 21, 6, 7, 9, 16, 25, 7, 7, 9, 14, 21, 10, 9, 10, 14, 20, 15, 12, 12, 15, 19, 18, 16, 17, 21, 22, 22, 23, 11, 12, 16, 23, 12, 10, 11, 15, 23, 14, 9, 8, 10, 17, 15, 10, 8, 9, 15, 18, 12, 9, 9, 12, 16, 11, 10, 12, 17, 13, 13, 20, 18, 12, 11, 12, 17, 24, 15, 10, 9, 11, 16, 17, 10, 8, 8, 11, 18, 11, 8, 7, 10, 15, 9, 8, 9, 12, 9, 9, 12, 10, 16, 12, 11, 11, 13, 18, 16, 10, 9, 10, 12, 17, 11, 8, 8, 9, 13, 9, 7, 8, 11, 8, 8, 10, 8, 10, 12, 11, 11, 12, 15, 16, 11, 10, 10, 10, 12, 10, 9, 9, 10, 8, 8, 9, 8, 9, 12, 12, 12, 12, 12, 13, 12, 11, 10, 11, 10, 9, 10, 8, 9, 13, 13, 15, 12, 15, 15, 12, 13, 11, 10
]

theorem wtM_length : wtM.length = N_WORDS := by decide +kernel
theorem wtM_sum : wtM.foldl (· + ·) 0 = WT_TOTAL := by decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalWCutM
