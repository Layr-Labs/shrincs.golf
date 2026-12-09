import ShrincsGolfCandidate.S2795.PairKGen
import ShrincsGolfCandidate.S2795.PairEO1
import ShrincsGolfCandidate.S2795.PairEO2
import ShrincsGolfCandidate.S2795.PairEJ5
set_option Elab.async false
/-! # Local tables of round 0 as series (`PairKLb.lean`) -/
namespace P512K
open P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit aK2_1 := aG tK2 1
theorem aK2_1_eq : aG tK2 1 = aK2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aK2_2 := aG tK2 2
theorem aK2_2_eq : aG tK2 2 = aK2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aKU_1 := aG tKU 1
theorem aKU_1_eq : aG tKU 1 = aKU_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aKU_2 := aG tKU 2
theorem aKU_2_eq : aG tKU 2 = aKU_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aJ0 := aJ tJ0 tJ0b
theorem aJ0_eq : aJ tJ0 tJ0b = aJ0 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP0_4_1 := aG tFP0_4 1
theorem aFP0_4_1_eq : aG tFP0_4 1 = aFP0_4_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP0_4_2 := aG tFP0_4 2
theorem aFP0_4_2_eq : aG tFP0_4 2 = aFP0_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP0_8_1 := aG tFP0_8 1
theorem aFP0_8_1_eq : aG tFP0_8 1 = aFP0_8_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP0_8_2 := aG tFP0_8 2
theorem aFP0_8_2_eq : aG tFP0_8 2 = aFP0_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ0_0_1 := aG tFQ0_0 1
theorem aFQ0_0_1_eq : aG tFQ0_0 1 = aFQ0_0_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ0_0_2 := aG tFQ0_0 2
theorem aFQ0_0_2_eq : aG tFQ0_0 2 = aFQ0_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP1_4_1 := aG tFP1_4 1
theorem aFP1_4_1_eq : aG tFP1_4 1 = aFP1_4_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP1_4_2 := aG tFP1_4 2
theorem aFP1_4_2_eq : aG tFP1_4 2 = aFP1_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP1_8_1 := aG tFP1_8 1
theorem aFP1_8_1_eq : aG tFP1_8 1 = aFP1_8_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP1_8_2 := aG tFP1_8 2
theorem aFP1_8_2_eq : aG tFP1_8 2 = aFP1_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ1_0_1 := aG tFQ1_0 1
theorem aFQ1_0_1_eq : aG tFQ1_0 1 = aFQ1_0_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ1_0_2 := aG tFQ1_0 2
theorem aFQ1_0_2_eq : aG tFQ1_0 2 = aFQ1_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP2_4_1 := aG tFP2_4 1
theorem aFP2_4_1_eq : aG tFP2_4 1 = aFP2_4_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP2_4_2 := aG tFP2_4 2
theorem aFP2_4_2_eq : aG tFP2_4 2 = aFP2_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP2_8_1 := aG tFP2_8 1
theorem aFP2_8_1_eq : aG tFP2_8 1 = aFP2_8_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP2_8_2 := aG tFP2_8 2
theorem aFP2_8_2_eq : aG tFP2_8 2 = aFP2_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ2_0_1 := aG tFQ2_0 1
theorem aFQ2_0_1_eq : aG tFQ2_0 1 = aFQ2_0_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ2_0_2 := aG tFQ2_0 2
theorem aFQ2_0_2_eq : aG tFQ2_0 2 = aFQ2_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_1_1 := aG tFP3_1 1
theorem aFP3_1_1_eq : aG tFP3_1 1 = aFP3_1_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_1_2 := aG tFP3_1 2
theorem aFP3_1_2_eq : aG tFP3_1 2 = aFP3_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_2_1 := aG tFP3_2 1
theorem aFP3_2_1_eq : aG tFP3_2 1 = aFP3_2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_2_2 := aG tFP3_2 2
theorem aFP3_2_2_eq : aG tFP3_2 2 = aFP3_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_5_1 := aG tFP3_5 1
theorem aFP3_5_1_eq : aG tFP3_5 1 = aFP3_5_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_5_2 := aG tFP3_5 2
theorem aFP3_5_2_eq : aG tFP3_5 2 = aFP3_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_6_1 := aG tFP3_6 1
theorem aFP3_6_1_eq : aG tFP3_6 1 = aFP3_6_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_6_2 := aG tFP3_6 2
theorem aFP3_6_2_eq : aG tFP3_6 2 = aFP3_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_9_1 := aG tFP3_9 1
theorem aFP3_9_1_eq : aG tFP3_9 1 = aFP3_9_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_9_2 := aG tFP3_9 2
theorem aFP3_9_2_eq : aG tFP3_9 2 = aFP3_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_10_1 := aG tFP3_10 1
theorem aFP3_10_1_eq : aG tFP3_10 1 = aFP3_10_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP3_10_2 := aG tFP3_10 2
theorem aFP3_10_2_eq : aG tFP3_10 2 = aFP3_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_1_1 := aG tFQ3_1 1
theorem aFQ3_1_1_eq : aG tFQ3_1 1 = aFQ3_1_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_1_2 := aG tFQ3_1 2
theorem aFQ3_1_2_eq : aG tFQ3_1 2 = aFQ3_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_2_1 := aG tFQ3_2 1
theorem aFQ3_2_1_eq : aG tFQ3_2 1 = aFQ3_2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_2_2 := aG tFQ3_2 2
theorem aFQ3_2_2_eq : aG tFQ3_2 2 = aFQ3_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_5_1 := aG tFQ3_5 1
theorem aFQ3_5_1_eq : aG tFQ3_5 1 = aFQ3_5_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_5_2 := aG tFQ3_5 2
theorem aFQ3_5_2_eq : aG tFQ3_5 2 = aFQ3_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_6_1 := aG tFQ3_6 1
theorem aFQ3_6_1_eq : aG tFQ3_6 1 = aFQ3_6_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_6_2 := aG tFQ3_6 2
theorem aFQ3_6_2_eq : aG tFQ3_6 2 = aFQ3_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_9_1 := aG tFQ3_9 1
theorem aFQ3_9_1_eq : aG tFQ3_9 1 = aFQ3_9_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_9_2 := aG tFQ3_9 2
theorem aFQ3_9_2_eq : aG tFQ3_9 2 = aFQ3_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_10_1 := aG tFQ3_10 1
theorem aFQ3_10_1_eq : aG tFQ3_10 1 = aFQ3_10_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ3_10_2 := aG tFQ3_10 2
theorem aFQ3_10_2_eq : aG tFQ3_10 2 = aFQ3_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_1_1 := aG tFP4_1 1
theorem aFP4_1_1_eq : aG tFP4_1 1 = aFP4_1_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_1_2 := aG tFP4_1 2
theorem aFP4_1_2_eq : aG tFP4_1 2 = aFP4_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_2_1 := aG tFP4_2 1
theorem aFP4_2_1_eq : aG tFP4_2 1 = aFP4_2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_2_2 := aG tFP4_2 2
theorem aFP4_2_2_eq : aG tFP4_2 2 = aFP4_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_5_1 := aG tFP4_5 1
theorem aFP4_5_1_eq : aG tFP4_5 1 = aFP4_5_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_5_2 := aG tFP4_5 2
theorem aFP4_5_2_eq : aG tFP4_5 2 = aFP4_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_6_1 := aG tFP4_6 1
theorem aFP4_6_1_eq : aG tFP4_6 1 = aFP4_6_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_6_2 := aG tFP4_6 2
theorem aFP4_6_2_eq : aG tFP4_6 2 = aFP4_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_9_1 := aG tFP4_9 1
theorem aFP4_9_1_eq : aG tFP4_9 1 = aFP4_9_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_9_2 := aG tFP4_9 2
theorem aFP4_9_2_eq : aG tFP4_9 2 = aFP4_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_10_1 := aG tFP4_10 1
theorem aFP4_10_1_eq : aG tFP4_10 1 = aFP4_10_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFP4_10_2 := aG tFP4_10 2
theorem aFP4_10_2_eq : aG tFP4_10 2 = aFP4_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_1_1 := aG tFQ4_1 1
theorem aFQ4_1_1_eq : aG tFQ4_1 1 = aFQ4_1_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_1_2 := aG tFQ4_1 2
theorem aFQ4_1_2_eq : aG tFQ4_1 2 = aFQ4_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_2_1 := aG tFQ4_2 1
theorem aFQ4_2_1_eq : aG tFQ4_2 1 = aFQ4_2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_2_2 := aG tFQ4_2 2
theorem aFQ4_2_2_eq : aG tFQ4_2 2 = aFQ4_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_5_1 := aG tFQ4_5 1
theorem aFQ4_5_1_eq : aG tFQ4_5 1 = aFQ4_5_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_5_2 := aG tFQ4_5 2
theorem aFQ4_5_2_eq : aG tFQ4_5 2 = aFQ4_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_6_1 := aG tFQ4_6 1
theorem aFQ4_6_1_eq : aG tFQ4_6 1 = aFQ4_6_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_6_2 := aG tFQ4_6 2
theorem aFQ4_6_2_eq : aG tFQ4_6 2 = aFQ4_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_9_1 := aG tFQ4_9 1
theorem aFQ4_9_1_eq : aG tFQ4_9 1 = aFQ4_9_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_9_2 := aG tFQ4_9 2
theorem aFQ4_9_2_eq : aG tFQ4_9 2 = aFQ4_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_10_1 := aG tFQ4_10 1
theorem aFQ4_10_1_eq : aG tFQ4_10 1 = aFQ4_10_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aFQ4_10_2 := aG tFQ4_10 2
theorem aFQ4_10_2_eq : aG tFQ4_10 2 = aFQ4_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_4_1 := aG tPP_4 1
theorem aPP_4_1_eq : aG tPP_4 1 = aPP_4_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_4_2 := aG tPP_4 2
theorem aPP_4_2_eq : aG tPP_4 2 = aPP_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_8_1 := aG tPP_8 1
theorem aPP_8_1_eq : aG tPP_8 1 = aPP_8_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_8_2 := aG tPP_8 2
theorem aPP_8_2_eq : aG tPP_8 2 = aPP_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_1_1 := aG tPP_1 1
theorem aPP_1_1_eq : aG tPP_1 1 = aPP_1_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_1_2 := aG tPP_1 2
theorem aPP_1_2_eq : aG tPP_1 2 = aPP_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_2_1 := aG tPP_2 1
theorem aPP_2_1_eq : aG tPP_2 1 = aPP_2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_2_2 := aG tPP_2 2
theorem aPP_2_2_eq : aG tPP_2 2 = aPP_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_5_1 := aG tPP_5 1
theorem aPP_5_1_eq : aG tPP_5 1 = aPP_5_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_5_2 := aG tPP_5 2
theorem aPP_5_2_eq : aG tPP_5 2 = aPP_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_6_1 := aG tPP_6 1
theorem aPP_6_1_eq : aG tPP_6 1 = aPP_6_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_6_2 := aG tPP_6 2
theorem aPP_6_2_eq : aG tPP_6 2 = aPP_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_9_1 := aG tPP_9 1
theorem aPP_9_1_eq : aG tPP_9 1 = aPP_9_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_9_2 := aG tPP_9 2
theorem aPP_9_2_eq : aG tPP_9 2 = aPP_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_10_1 := aG tPP_10 1
theorem aPP_10_1_eq : aG tPP_10 1 = aPP_10_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPP_10_2 := aG tPP_10 2
theorem aPP_10_2_eq : aG tPP_10 2 = aPP_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_0_1 := aG tPQ_0 1
theorem aPQ_0_1_eq : aG tPQ_0 1 = aPQ_0_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_0_2 := aG tPQ_0 2
theorem aPQ_0_2_eq : aG tPQ_0 2 = aPQ_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_1_1 := aG tPQ_1 1
theorem aPQ_1_1_eq : aG tPQ_1 1 = aPQ_1_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_1_2 := aG tPQ_1 2
theorem aPQ_1_2_eq : aG tPQ_1 2 = aPQ_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_2_1 := aG tPQ_2 1
theorem aPQ_2_1_eq : aG tPQ_2 1 = aPQ_2_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_2_2 := aG tPQ_2 2
theorem aPQ_2_2_eq : aG tPQ_2 2 = aPQ_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_5_1 := aG tPQ_5 1
theorem aPQ_5_1_eq : aG tPQ_5 1 = aPQ_5_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_5_2 := aG tPQ_5 2
theorem aPQ_5_2_eq : aG tPQ_5 2 = aPQ_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_6_1 := aG tPQ_6 1
theorem aPQ_6_1_eq : aG tPQ_6 1 = aPQ_6_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_6_2 := aG tPQ_6 2
theorem aPQ_6_2_eq : aG tPQ_6 2 = aPQ_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_9_1 := aG tPQ_9 1
theorem aPQ_9_1_eq : aG tPQ_9 1 = aPQ_9_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_9_2 := aG tPQ_9 2
theorem aPQ_9_2_eq : aG tPQ_9 2 = aPQ_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_10_1 := aG tPQ_10 1
theorem aPQ_10_1_eq : aG tPQ_10 1 = aPQ_10_1 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit aPQ_10_2 := aG tPQ_10 2
theorem aPQ_10_2_eq : aG tPQ_10 2 = aPQ_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
end P512K
