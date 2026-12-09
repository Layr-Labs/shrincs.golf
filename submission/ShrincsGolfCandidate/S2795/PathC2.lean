import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: loads 17 to 20, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
theorem cB17 : midW mB 17 12 (P512.init 17 mB.T) (fun V => run1 1 313 171 50 17 OP12 ON12 V fun V => run0 1 313 171 50 17 OP02 ON02 V (cmp mB 17 48 47 45 372332957 86097740 35538384)) = 1 := by decide +kernel
theorem ldB17 : Ld mB 17 48 47 45 372332957 86097740 35538384 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB17
theorem cB18 : midW mB 18 12 (P512.init 18 mB.T) (fun V => run1 1 313 171 50 18 OP12 ON12 V fun V => run0 1 313 171 50 18 OP02 ON02 V (cmp mB 18 48 47 45 669634211 154592703 64520772)) = 1 := by decide +kernel
theorem ldB18 : Ld mB 18 48 47 45 669634211 154592703 64520772 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB18
noncomputable def MB19 : List (List (List ℕ)) := ck3% 19 16100 (midW mB 19 12 (P512.init 19 mB.T) (pk3b 19 16100))
theorem MB19c : midW mB 19 12 (P512.init 19 mB.T) (fun R => bN (eq3 R MB19)) = 1 := by decide +kernel
theorem MB19a : At2w mB 19 MB19 := midW_lit (j := 0) (n := 12) (V := P512.init 19 mB.T) okB (by decide) (Eq.refl 12) (at2_0 okB) MB19c
theorem cB19 : run1 1 313 171 50 19 OP12 ON12 MB19 (fun V => run0 1 313 171 50 19 OP02 ON02 V (cmp mB 19 48 47 45 1181416491 272523572 114997437)) = 1 := by decide +kernel
theorem ldB19 : Ld mB 19 48 47 45 1181416491 272523572 114997437 := ld2 okB (by decide) (by decide) MB19a ot1.2 ot0.2 cB19
noncomputable def LB20 : List (List (List ℕ)) := ck3% 20 14100 (midP mB 20 6 (P512.init 20 mB.T) (pk3b 20 14100))
theorem LB20c : midP mB 20 6 (P512.init 20 mB.T) (fun R => bN (eq3 R LB20)) = 1 := by decide +kernel
theorem LB20a : At2 mB 20 6 LB20 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 20 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB20c
noncomputable def MB20 : List (List (List ℕ)) := ck3% 20 16100 (midW mB 20 6 LB20 (pk3b 20 16100))
theorem MB20c : midW mB 20 6 LB20 (fun R => bN (eq3 R MB20)) = 1 := by decide +kernel
theorem MB20a : At2w mB 20 MB20 := midW_lit (j := 6) (n := 6) (V := LB20) okB (by decide) (Eq.refl 12) LB20a MB20c
noncomputable def NB20 : List (List (List ℕ)) := ck3% 20 16100 (run1 1 313 171 50 20 OP12 ON12 MB20 (pk3b 20 16100))
theorem NB20c : run1 1 313 171 50 20 OP12 ON12 MB20 (fun R => bN (eq3 R NB20)) = 1 := by decide +kernel
theorem NB20a : At1 mB 20 NB20 := r1_lit (V := MB20) okB (by decide) MB20a ot1.2 NB20c
theorem cB20 : run0 1 313 171 50 20 OP02 ON02 NB20 (cmp mB 20 48 47 45 2047362915 472241824 201465304) = 1 := by decide +kernel
theorem ldB20 : Ld mB 20 48 47 45 2047362915 472241824 201465304 := ld1 okB (by decide) (by decide) NB20a ot0.2 cB20
end P512E
