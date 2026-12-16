-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Branch11
import ShrincsGolfCandidate.S54W.Leaves12
import ShrincsGolfCandidate.S54W.Owners11
import ShrincsGolfCandidate.S54W.Joint11
import ShrincsGolfCandidate.S54W.Loc0
import ShrincsGolfCandidate.S54W.Groups
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G P512K Pair54.Head0

-- With a single owner, every term except m = N has a positive power of zero.
private theorem lI_single (T : T2) (N x : ℕ) :
    lI T 1 N x = get 0 (get [] (pas 28) (28 -. N)) N *. rd 10 P64 T N 0 x := by
  unfold lI
  rw [P512G.an_eq, P512G.sumR, zero_add, Finset.sum_eq_single N]
  · simp only [Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_self, pow_zero, mul_one]
  · intro m hm hne
    have lt : m < N := by simp at hm; omega
    simp only [Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_self,
      zero_pow (Nat.sub_pos_of_lt lt).ne', mul_zero, zero_mul]
  · simp

private def singleSeries (T : T2) : List ℕ := tab 29 fun x => pk B9 (tab 29 fun N =>
  cond (Nat.ble x N) (cl ((get 0 (get [] (pas 28) (28 -. N)) N *. rd 10 P64 T N 0 x)
    *. 2 ^. 16) (1 ^. N *. fct N)) 0)

private theorem single_checked (T : T2) (out : List ℕ)
    (h : eqL Nat.beq (singleSeries T) out = true) : aG T 1 = out := by
  have he : aG T 1 = singleSeries T := by simp only [singleSeries, aG, lI_single]
  exact he.trans (eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ h)

theorem aK2_1_eq : aG Head0.tK2 1 = Groups.aK2_1 := single_checked _ _ (by decide +kernel)
theorem aK2_2_eq : aG Head0.tK2 2 = Wide.aK2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aKU_1_eq : aG Head0.tKU 1 = Groups.aKU_1 := single_checked _ _ (by decide +kernel)
theorem aKU_2_eq : aG Head0.tKU 2 = Wide.aKU_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aJ0_eq : aJ tJ0 tJ0b = Wide.aJ0 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP0_4_1_eq : aG tFP0_4 1 = Groups.aFP0_4_1 := single_checked _ _ (by decide +kernel)
theorem aFP0_4_2_eq : aG tFP0_4 2 = Wide.aFP0_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP0_8_1_eq : aG tFP0_8 1 = Groups.aFP0_8_1 := single_checked _ _ (by decide +kernel)
theorem aFP0_8_2_eq : aG tFP0_8 2 = Wide.aFP0_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ0_0_1_eq : aG tFQ0_0 1 = Groups.aFQ0_0_1 := single_checked _ _ (by decide +kernel)
theorem aFQ0_0_2_eq : aG tFQ0_0 2 = Wide.aFQ0_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP1_4_1_eq : aG tFP1_4 1 = Groups.aFP1_4_1 := single_checked _ _ (by decide +kernel)
theorem aFP1_4_2_eq : aG tFP1_4 2 = Wide.aFP1_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP1_8_1_eq : aG tFP1_8 1 = Groups.aFP1_8_1 := single_checked _ _ (by decide +kernel)
theorem aFP1_8_2_eq : aG tFP1_8 2 = Wide.aFP1_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ1_0_1_eq : aG tFQ1_0 1 = Groups.aFQ1_0_1 := single_checked _ _ (by decide +kernel)
theorem aFQ1_0_2_eq : aG tFQ1_0 2 = Wide.aFQ1_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP2_4_1_eq : aG tFP2_4 1 = Groups.aFP2_4_1 := single_checked _ _ (by decide +kernel)
theorem aFP2_4_2_eq : aG tFP2_4 2 = Wide.aFP2_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP2_8_1_eq : aG tFP2_8 1 = Groups.aFP2_8_1 := single_checked _ _ (by decide +kernel)
theorem aFP2_8_2_eq : aG tFP2_8 2 = Wide.aFP2_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ2_0_1_eq : aG tFQ2_0 1 = Groups.aFQ2_0_1 := single_checked _ _ (by decide +kernel)
theorem aFQ2_0_2_eq : aG tFQ2_0 2 = Wide.aFQ2_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP3_1_1_eq : aG tFP3_1 1 = Groups.aFP3_1_1 := single_checked _ _ (by decide +kernel)
theorem aFP3_1_2_eq : aG tFP3_1 2 = Wide.aFP3_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP3_2_1_eq : aG tFP3_2 1 = Groups.aFP3_2_1 := single_checked _ _ (by decide +kernel)
theorem aFP3_2_2_eq : aG tFP3_2 2 = Wide.aFP3_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP3_5_1_eq : aG tFP3_5 1 = Groups.aFP3_5_1 := single_checked _ _ (by decide +kernel)
theorem aFP3_5_2_eq : aG tFP3_5 2 = Wide.aFP3_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP3_6_1_eq : aG tFP3_6 1 = Groups.aFP3_6_1 := single_checked _ _ (by decide +kernel)
theorem aFP3_6_2_eq : aG tFP3_6 2 = Wide.aFP3_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP3_9_1_eq : aG tFP3_9 1 = Groups.aFP3_9_1 := single_checked _ _ (by decide +kernel)
theorem aFP3_9_2_eq : aG tFP3_9 2 = Wide.aFP3_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP3_10_1_eq : aG tFP3_10 1 = Groups.aFP3_10_1 := single_checked _ _ (by decide +kernel)
theorem aFP3_10_2_eq : aG tFP3_10 2 = Wide.aFP3_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ3_1_1_eq : aG tFQ3_1 1 = Groups.aFQ3_1_1 := single_checked _ _ (by decide +kernel)
theorem aFQ3_1_2_eq : aG tFQ3_1 2 = Wide.aFQ3_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ3_2_1_eq : aG tFQ3_2 1 = Groups.aFQ3_2_1 := single_checked _ _ (by decide +kernel)
theorem aFQ3_2_2_eq : aG tFQ3_2 2 = Wide.aFQ3_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ3_5_1_eq : aG tFQ3_5 1 = Groups.aFQ3_5_1 := aFQ3_1_1_eq
theorem aFQ3_5_2_eq : aG tFQ3_5 2 = Wide.aFQ3_5_2 := aFQ3_1_2_eq
theorem aFQ3_6_1_eq : aG tFQ3_6 1 = Groups.aFQ3_6_1 := aFQ3_2_1_eq
theorem aFQ3_6_2_eq : aG tFQ3_6 2 = Wide.aFQ3_6_2 := aFQ3_2_2_eq
theorem aFQ3_9_1_eq : aG tFQ3_9 1 = Groups.aFQ3_9_1 := aFQ3_1_1_eq
theorem aFQ3_9_2_eq : aG tFQ3_9 2 = Wide.aFQ3_9_2 := aFQ3_1_2_eq
theorem aFQ3_10_1_eq : aG tFQ3_10 1 = Groups.aFQ3_10_1 := aFQ3_2_1_eq
theorem aFQ3_10_2_eq : aG tFQ3_10 2 = Wide.aFQ3_10_2 := aFQ3_2_2_eq
theorem aFP4_1_1_eq : aG tFP4_1 1 = Groups.aFP4_1_1 := single_checked _ _ (by decide +kernel)
theorem aFP4_1_2_eq : aG tFP4_1 2 = Wide.aFP4_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP4_2_1_eq : aG tFP4_2 1 = Groups.aFP4_2_1 := single_checked _ _ (by decide +kernel)
theorem aFP4_2_2_eq : aG tFP4_2 2 = Wide.aFP4_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP4_5_1_eq : aG tFP4_5 1 = Groups.aFP4_5_1 := single_checked _ _ (by decide +kernel)
theorem aFP4_5_2_eq : aG tFP4_5 2 = Wide.aFP4_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP4_6_1_eq : aG tFP4_6 1 = Groups.aFP4_6_1 := single_checked _ _ (by decide +kernel)
theorem aFP4_6_2_eq : aG tFP4_6 2 = Wide.aFP4_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP4_9_1_eq : aG tFP4_9 1 = Groups.aFP4_9_1 := single_checked _ _ (by decide +kernel)
theorem aFP4_9_2_eq : aG tFP4_9 2 = Wide.aFP4_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFP4_10_1_eq : aG tFP4_10 1 = Groups.aFP4_10_1 := single_checked _ _ (by decide +kernel)
theorem aFP4_10_2_eq : aG tFP4_10 2 = Wide.aFP4_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ4_1_1_eq : aG tFQ4_1 1 = Groups.aFQ4_1_1 := single_checked _ _ (by decide +kernel)
theorem aFQ4_1_2_eq : aG tFQ4_1 2 = Wide.aFQ4_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ4_2_1_eq : aG tFQ4_2 1 = Groups.aFQ4_2_1 := single_checked _ _ (by decide +kernel)
theorem aFQ4_2_2_eq : aG tFQ4_2 2 = Wide.aFQ4_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aFQ4_5_1_eq : aG tFQ4_5 1 = Groups.aFQ4_5_1 := aFQ4_1_1_eq
theorem aFQ4_5_2_eq : aG tFQ4_5 2 = Wide.aFQ4_5_2 := aFQ4_1_2_eq
theorem aFQ4_6_1_eq : aG tFQ4_6 1 = Groups.aFQ4_6_1 := aFQ4_2_1_eq
theorem aFQ4_6_2_eq : aG tFQ4_6 2 = Wide.aFQ4_6_2 := aFQ4_2_2_eq
theorem aFQ4_9_1_eq : aG tFQ4_9 1 = Groups.aFQ4_9_1 := aFQ4_1_1_eq
theorem aFQ4_9_2_eq : aG tFQ4_9 2 = Wide.aFQ4_9_2 := aFQ4_1_2_eq
theorem aFQ4_10_1_eq : aG tFQ4_10 1 = Groups.aFQ4_10_1 := aFQ4_2_1_eq
theorem aFQ4_10_2_eq : aG tFQ4_10 2 = Wide.aFQ4_10_2 := aFQ4_2_2_eq
theorem aPP_4_1_eq : aG tPP_4 1 = Groups.aPP_4_1 := single_checked _ _ (by decide +kernel)
theorem aPP_4_2_eq : aG tPP_4 2 = Wide.aPP_4_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_8_1_eq : aG tPP_8 1 = Groups.aPP_8_1 := single_checked _ _ (by decide +kernel)
theorem aPP_8_2_eq : aG tPP_8 2 = Wide.aPP_8_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_1_1_eq : aG tPP_1 1 = Groups.aPP_1_1 := single_checked _ _ (by decide +kernel)
theorem aPP_1_2_eq : aG tPP_1 2 = Wide.aPP_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_2_1_eq : aG tPP_2 1 = Groups.aPP_2_1 := single_checked _ _ (by decide +kernel)
theorem aPP_2_2_eq : aG tPP_2 2 = Wide.aPP_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_5_1_eq : aG tPP_5 1 = Groups.aPP_5_1 := single_checked _ _ (by decide +kernel)
theorem aPP_5_2_eq : aG tPP_5 2 = Wide.aPP_5_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_6_1_eq : aG tPP_6 1 = Groups.aPP_6_1 := single_checked _ _ (by decide +kernel)
theorem aPP_6_2_eq : aG tPP_6 2 = Wide.aPP_6_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_9_1_eq : aG tPP_9 1 = Groups.aPP_9_1 := single_checked _ _ (by decide +kernel)
theorem aPP_9_2_eq : aG tPP_9 2 = Wide.aPP_9_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPP_10_1_eq : aG tPP_10 1 = Groups.aPP_10_1 := single_checked _ _ (by decide +kernel)
theorem aPP_10_2_eq : aG tPP_10 2 = Wide.aPP_10_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPQ_0_1_eq : aG tPQ_0 1 = Groups.aPQ_0_1 := single_checked _ _ (by decide +kernel)
theorem aPQ_0_2_eq : aG tPQ_0 2 = Wide.aPQ_0_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPQ_1_1_eq : aG tPQ_1 1 = Groups.aPQ_1_1 := single_checked _ _ (by decide +kernel)
theorem aPQ_1_2_eq : aG tPQ_1 2 = Wide.aPQ_1_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPQ_2_1_eq : aG tPQ_2 1 = Groups.aPQ_2_1 := single_checked _ _ (by decide +kernel)
theorem aPQ_2_2_eq : aG tPQ_2 2 = Wide.aPQ_2_2 := eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem aPQ_5_1_eq : aG tPQ_5 1 = Groups.aPQ_5_1 := aPQ_1_1_eq
theorem aPQ_5_2_eq : aG tPQ_5 2 = Wide.aPQ_5_2 := aPQ_1_2_eq
theorem aPQ_6_1_eq : aG tPQ_6 1 = Groups.aPQ_6_1 := aPQ_2_1_eq
theorem aPQ_6_2_eq : aG tPQ_6 2 = Wide.aPQ_6_2 := aPQ_2_2_eq
theorem aPQ_9_1_eq : aG tPQ_9 1 = Groups.aPQ_9_1 := aPQ_1_1_eq
theorem aPQ_9_2_eq : aG tPQ_9 2 = Wide.aPQ_9_2 := aPQ_1_2_eq
theorem aPQ_10_1_eq : aG tPQ_10 1 = Groups.aPQ_10_1 := aPQ_2_1_eq
theorem aPQ_10_2_eq : aG tPQ_10 2 = Wide.aPQ_10_2 := aPQ_2_2_eq
theorem sF0_eq : tG [(1, tFS0_4), (2, tFS0_8)] = Wide.sF0 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem sF1_eq : tG [(1, tFS1_4), (2, tFS1_8)] = Wide.sF1 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem sF2_eq : tG [(1, tFS2_4), (2, tFS2_8)] = Wide.sF2 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem sF3_eq : tG [(1, tFS3_1), (2, tFS3_2), (1, tFS3_5), (2, tFS3_6), (2, tFS3_9), (4, tFS3_10)] = Wide.sF3 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem sF4_eq : tG [(1, tFS4_1), (2, tFS4_2), (1, tFS4_5), (2, tFS4_6), (2, tFS4_9), (4, tFS4_10)] = Wide.sF4 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem sPH_eq : pG [(1, tPS_4), (2, tPS_8)] = Wide.sPH := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
theorem sPD_eq : pG [(1, tPS_1), (2, tPS_2), (1, tPS_5), (2, tPS_6), (2, tPS_9), (4, tPS_10)] = Wide.sPD := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
end Pair54.Local11
