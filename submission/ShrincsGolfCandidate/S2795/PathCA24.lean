import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 24, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LA24 : List (List (List ℕ)) := ck3% 24 12600 (midP mA 24 6 (P512.init 24 mA.T) (pk3b 24 12600))
theorem LA24c : midP mA 24 6 (P512.init 24 mA.T) (fun R => bN (eq3 R LA24)) = 1 := by decide +kernel
theorem LA24a : At2 mA 24 6 LA24 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 24 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA24c
noncomputable def MA24 : List (List (List ℕ)) := ck3% 24 14500 (midW mA 24 6 LA24 (pk3b 24 14500))
theorem MA24c : midW mA 24 6 LA24 (fun R => bN (eq3 R MA24)) = 1 := by decide +kernel
theorem MA24a : At2w mA 24 MA24 := midW_lit (j := 6) (n := 6) (V := LA24) okA (by decide) (Eq.refl 12) LA24a MA24c
noncomputable def NA24 : List (List (List ℕ)) := ck3% 24 14500 (run1 0 288 146 50 24 OP11 ON11 MA24 (pk3b 24 14500))
theorem NA24c : run1 0 288 146 50 24 OP11 ON11 MA24 (fun R => bN (eq3 R NA24)) = 1 := by decide +kernel
theorem NA24a : At1 mA 24 NA24 := r1_lit (V := MA24) okA (by decide) MA24a ot1.1 NA24c
theorem cA24 : run0 0 288 146 50 24 OP01 ON01 NA24 (cmp mA 24 48 47 45 11024973088 1502552275 256766426) = 1 := by decide +kernel
theorem ldA24 : Ld mA 24 48 47 45 11024973088 1502552275 256766426 := ld1 okA (by decide) (by decide) NA24a ot0.1 cA24
end P512E
