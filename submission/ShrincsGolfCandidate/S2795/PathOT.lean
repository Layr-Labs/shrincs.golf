-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathCk
/-! # Own signatures in rounds 0 and 1: tables (`PathOT.lean`). Names: sign, round, moment. `PathOC.lean` checks them. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def OP01 : List (List (List ℕ)) := ow3% 42000 (ow0 1 288 0 (pk3 15 42000))
noncomputable def ON01 : List (List (List ℕ)) := ow3% 42000 (ow0 1 288 1 (pk3 15 42000))
noncomputable def OP02 : List (List (List ℕ)) := ow3% 42000 (ow0 2 313 0 (pk3 15 42000))
noncomputable def ON02 : List (List (List ℕ)) := ow3% 42000 (ow0 2 313 1 (pk3 15 42000))
noncomputable def OP11 : List (List (List ℕ)) := ow3% 42000 (ow1 1 288 0 (pk3 15 42000))
noncomputable def ON11 : List (List (List ℕ)) := ow3% 42000 (ow1 1 288 1 (pk3 15 42000))
noncomputable def OP12 : List (List (List ℕ)) := ow3% 42000 (ow1 2 313 0 (pk3 15 42000))
noncomputable def ON12 : List (List (List ℕ)) := ow3% 42000 (ow1 2 313 1 (pk3 15 42000))
end P512E
