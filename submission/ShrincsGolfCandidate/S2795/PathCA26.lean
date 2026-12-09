import ShrincsGolfCandidate.S2795.PathCA26a
/-! Path tables: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def NA26 : List (List (List ℕ)) := ck3% 26 14500 (run1 0 288 146 50 26 OP11 ON11 MA26 (pk3b 26 14500))
theorem NA26c : run1 0 288 146 50 26 OP11 ON11 MA26 (fun R => bN (eq3 R NA26)) = 1 := by decide +kernel
theorem NA26a : At1 mA 26 NA26 := r1_lit (V := MA26) okA (by decide) MA26a ot1.1 NA26c
theorem cA26 : run0 0 288 146 50 26 OP01 ON01 NA26 (cmp mA 26 48 47 45 29448165317 4035602169 707853110) = 1 := by decide +kernel
theorem ldA26 : Ld mA 26 48 47 45 29448165317 4035602169 707853110 := ld1 okA (by decide) (by decide) NA26a ot0.1 cA26
end P512E
