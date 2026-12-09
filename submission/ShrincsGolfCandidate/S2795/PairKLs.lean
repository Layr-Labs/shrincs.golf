import ShrincsGolfCandidate.S2795.PairKGen
import ShrincsGolfCandidate.S2795.PairEL1
import ShrincsGolfCandidate.S2795.PairEL2
import ShrincsGolfCandidate.S2795.PairEL3
import ShrincsGolfCandidate.S2795.PairEL4
set_option Elab.async false
/-! # Local tables of round 0 for two leaves as series (`PairKLs.lean`) -/
namespace P512K
open P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit sF0 := tG [(1, tFS0_4), (2, tFS0_8)]
theorem sF0_eq : tG [(1, tFS0_4), (2, tFS0_8)] = sF0 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit sF1 := tG [(1, tFS1_4), (2, tFS1_8)]
theorem sF1_eq : tG [(1, tFS1_4), (2, tFS1_8)] = sF1 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit sF2 := tG [(1, tFS2_4), (2, tFS2_8)]
theorem sF2_eq : tG [(1, tFS2_4), (2, tFS2_8)] = sF2 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit sF3 := tG [(1, tFS3_1), (2, tFS3_2), (1, tFS3_5), (2, tFS3_6), (2, tFS3_9), (4, tFS3_10)]
theorem sF3_eq : tG [(1, tFS3_1), (2, tFS3_2), (1, tFS3_5), (2, tFS3_6), (2, tFS3_9), (4, tFS3_10)] = sF3 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit sF4 := tG [(1, tFS4_1), (2, tFS4_2), (1, tFS4_5), (2, tFS4_6), (2, tFS4_9), (4, tFS4_10)]
theorem sF4_eq : tG [(1, tFS4_1), (2, tFS4_2), (1, tFS4_5), (2, tFS4_6), (2, tFS4_9), (4, tFS4_10)] = sF4 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit sPH := pG [(1, tPS_4), (2, tPS_8)]
theorem sPH_eq : pG [(1, tPS_4), (2, tPS_8)] = sPH := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit sPD := pG [(1, tPS_1), (2, tPS_2), (1, tPS_5), (2, tPS_6), (2, tPS_9), (4, tPS_10)]
theorem sPD_eq : pG [(1, tPS_1), (2, tPS_2), (1, tPS_5), (2, tPS_6), (2, tPS_9), (4, tPS_10)] = sPD := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
end P512K
