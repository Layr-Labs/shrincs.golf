import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: loads 17 to 20, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
theorem cA17 : midW mA 17 12 (P512.init 17 mA.T) (fun V => run1 0 288 146 50 17 OP11 ON11 V fun V => run0 0 288 146 50 17 OP01 ON01 V (cmp mA 17 48 47 45 221423924 29848010 4591154)) = 1 := by decide +kernel
theorem ldA17 : Ld mA 17 48 47 45 221423924 29848010 4591154 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA17
theorem cA18 : midW mA 18 12 (P512.init 18 mA.T) (fun V => run1 0 288 146 50 18 OP11 ON11 V fun V => run0 0 288 146 50 18 OP01 ON01 V (cmp mA 18 48 47 45 408090352 55038391 8610287)) = 1 := by decide +kernel
theorem ldA18 : Ld mA 18 48 47 45 408090352 55038391 8610287 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA18
noncomputable def MA19 : List (List (List ℕ)) := ck3% 19 14500 (midW mA 19 12 (P512.init 19 mA.T) (pk3b 19 14500))
theorem MA19c : midW mA 19 12 (P512.init 19 mA.T) (fun R => bN (eq3 R MA19)) = 1 := by decide +kernel
theorem MA19a : At2w mA 19 MA19 := midW_lit (j := 0) (n := 12) (V := P512.init 19 mA.T) okA (by decide) (Eq.refl 12) (at2_0 okA) MA19c
theorem cA19 : run1 0 288 146 50 19 OP11 ON11 MA19 (fun V => run0 0 288 146 50 19 OP01 ON01 V (cmp mA 19 48 47 45 737336616 99534432 15824533)) = 1 := by decide +kernel
theorem ldA19 : Ld mA 19 48 47 45 737336616 99534432 15824533 := ld2 okA (by decide) (by decide) MA19a ot1.1 ot0.1 cA19
noncomputable def MA20 : List (List (List ℕ)) := ck3% 20 14500 (midW mA 20 12 (P512.init 20 mA.T) (pk3b 20 14500))
theorem MA20c : midW mA 20 12 (P512.init 20 mA.T) (fun R => bN (eq3 R MA20)) = 1 := by decide +kernel
theorem MA20a : At2w mA 20 MA20 := midW_lit (j := 0) (n := 12) (V := P512.init 20 mA.T) okA (by decide) (Eq.refl 12) (at2_0 okA) MA20c
theorem cA20 : run1 0 288 146 50 20 OP11 ON11 MA20 (fun V => run0 0 288 146 50 20 OP01 ON01 V (cmp mA 20 48 47 45 1307911225 176785920 28544289)) = 1 := by decide +kernel
theorem ldA20 : Ld mA 20 48 47 45 1307911225 176785920 28544289 := ld2 okA (by decide) (by decide) MA20a ot1.1 ot0.1 cA20
end P512E
