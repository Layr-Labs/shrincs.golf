import ShrincsGolfCandidate.S2795.PathOT
import ShrincsGolfCandidate.S2795.PathCode
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable abbrev O1 (m W neg : ℕ) : List (List (List ℕ)) := OWT (g4 P512G.N1) 255 m W neg 6 7 7 4 ((2 ^ W) ^ 16 + 7) 4 2 1
noncomputable abbrev O0 (m W neg : ℕ) : List (List (List ℕ)) := OWT (g4 P512G.N0) 255 m W neg 5 6 8 8 (2 * (2 ^ W) ^ 16 + 6) ((2 ^ W) ^ 16 + 3) 2 1
end P512E
