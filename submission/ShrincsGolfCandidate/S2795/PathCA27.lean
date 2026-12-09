import ShrincsGolfCandidate.S2795.PathCA27a
/-! Path tables: load 27, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def NA27 : List (List (List ℕ)) := ck3% 27 14500 (run1 0 288 146 50 27 OP11 ON11 MA27 (pk3b 27 14500))
theorem NA27c : run1 0 288 146 50 27 OP11 ON11 MA27 (fun R => bN (eq3 R NA27)) = 1 := by decide +kernel
theorem NA27a : At1 mA 27 NA27 := r1_lit (V := MA27) okA (by decide) MA27a ot1.1 NA27c
theorem cA27 : run0 0 288 146 50 27 OP01 ON01 NA27 (cmp mA 27 48 47 45 47261372713 6496264295 1153910024) = 1 := by decide +kernel
theorem ldA27 : Ld mA 27 48 47 45 47261372713 6496264295 1153910024 := ld1 okA (by decide) (by decide) NA27a ot0.1 cA27
end P512E
