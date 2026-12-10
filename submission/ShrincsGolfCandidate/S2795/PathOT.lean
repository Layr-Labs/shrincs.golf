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
noncomputable def OP01W : List (List (List ℕ)) := ow3% 42000 (ow0W 1 288 0 (pk3 15 42000))
noncomputable def ON01W : List (List (List ℕ)) := ow3% 42000 (ow0W 1 288 1 (pk3 15 42000))
noncomputable def OP02W : List (List (List ℕ)) := ow3% 42000 (ow0W 2 313 0 (pk3 15 42000))
noncomputable def ON02W : List (List (List ℕ)) := ow3% 42000 (ow0W 2 313 1 (pk3 15 42000))
noncomputable def OP11W : List (List (List ℕ)) := ow3% 42000 (ow1W 1 288 0 (pk3 15 42000))
noncomputable def ON11W : List (List (List ℕ)) := ow3% 42000 (ow1W 1 288 1 (pk3 15 42000))
noncomputable def OP12W : List (List (List ℕ)) := ow3% 42000 (ow1W 2 313 0 (pk3 15 42000))
noncomputable def ON12W : List (List (List ℕ)) := ow3% 42000 (ow1W 2 313 1 (pk3 15 42000))
end P512E
