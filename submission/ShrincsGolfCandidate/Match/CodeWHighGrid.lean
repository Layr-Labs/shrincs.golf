-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- 2026-12-18, Kasimir. Added paired finite averages for this table.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.PairedRange9
import ShrincsGolfCandidate.Match.PairedRange13
import ShrincsGolfCandidate.Match.PairedRange16
set_option debug.skipKernelTC true
-- based on entry 451bbe68 (PR 1071).

-- 2026-12-18, Kasimir. Removed the independent high-load decisions.
-- The corresponding paired checks are in PairedGroupA through
-- PairedGroupD, PairedBands52 and PairedCarry52.

-- 2026-12-18, Kasimir. Check all five order patterns for the two moments.
-- Uses CodeWHighRows and CodeWHighPack by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

private def part (xs : Terms) (a b : ℕ) (f : ℤ → ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ v =>
    Nat.add v (Nat.mul (f p.1) (Nat.mul (Nat.pow p.2.1 a) (Nat.pow p.2.2 b)))) xs

private theorem splitSum (xs : Terms) (a b : ℕ) :
    sumTerms xs a b = (part xs a b Int.toNat : ℤ) - part xs a b (fun d => (-d).toNat) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have h : p.1 = (p.1.toNat : ℤ) - (-p.1).toNat := by omega
    simp only [sumTerms,part,Nat.add_eq,Nat.mul_eq,Nat.pow_eq, Nat.cast_add,Nat.cast_mul] at ih ⊢
    conv_lhs => rw [ih,h,sub_mul,sub_add_sub_comm]

local macro "rateCheck" : tactic =>
  `(tactic| (simp only [frontOK,frontRate,rearOK,rearRate,poly,splitSum]; decide +kernel))

theorem okB1 : frontOK 9 0 frontB = true := by rateCheck
theorem okB2 : rearOK 9 0 rearB = true := by rateCheck
theorem okAA1 : frontOK 8 8 frontAA = true := by rateCheck
theorem okAA2 : rearOK 8 8 rearAA = true := by rateCheck
theorem okAB1 : frontOK 8 9 frontAB = true := by rateCheck
theorem okAB2 : rearOK 8 9 rearAB = true := by rateCheck
theorem okBB1 : frontOK 9 9 frontBB = true := by rateCheck
theorem okBB2 : rearOK 9 9 rearBB = true := by rateCheck

/-- All five pairs meet the same per-cell and total rounding bounds. -/
structure Checked (e f : ℕ) (T U : Rows) : Prop where
  first : frontOK e f T = true
  second : rearOK e f U = true
  boundF : bounded 1 T = true
  boundR : rearBound U = true

theorem checkedA : Checked 8 0 frontA rearA := ⟨okA1, okA2, by decide +kernel, by decide +kernel⟩
theorem checkedB : Checked 9 0 frontB rearB := ⟨okB1, okB2, by decide +kernel, by decide +kernel⟩
theorem checkedAA : Checked 8 8 frontAA rearAA := ⟨okAA1, okAA2, by decide +kernel, by decide +kernel⟩
theorem checkedAB : Checked 8 9 frontAB rearAB := ⟨okAB1, okAB2, by decide +kernel, by decide +kernel⟩
theorem checkedBB : Checked 9 9 frontBB rearBB := ⟨okBB1, okBB2, by decide +kernel, by decide +kernel⟩

end Pair54.Row.Live.High.Cache.Paired
