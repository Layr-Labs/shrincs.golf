-- 2026-12-19, Kasimir. Use the measured opening and final deductions.
-- The other two parts of the bound are charged at zero for every load.
import ShrincsGolfCandidate.Match.PairedBudgetRows
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Paired.Line
open Input KeyW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def Gross (k q : ℕ) [NeZero (Sheet.own k)] :=
  products (Sheet.own k) q ≤ Bill.scaled (rates.gross k q)

def UpperRows : Prop :=
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 7 ≤ q → q ≤ 28 → Gross k q

def Opening (k q : ℕ) :=
  Bill.scaled (merged k q) ≤ keptBill (U:=Sheet.own k) (q:=q)
    (nominal (WinH.numer k) (WinH.denom k)
      (marginal (readBoth (Sheet.own k) q).1) (marginal (readBoth (Sheet.own k) q).2))

def Last (k q : ℕ) [NeZero (Sheet.own k)] :=
  Bill.scaled (getBill k q).last ≤ PathClip.moment (Late.scope (Sheet.own k) q false)
    Late.prob (Late.net (threshold WinH.e k))

theorem row {k q : ℕ} [NeZero (Sheet.own k)] (hk : k < 3)
    (g : Gross k q) (o : Opening k q) (f : ¬(6 ≤ q ∧ q ≤ 10) → Last k q) :
    (bill rates k q).Parts (Sheet.own k) q
      (readBoth (Sheet.own k) q).1 (readBoth (Sheet.own k) q).2
      (WinH.numer k) (WinH.denom k) (threshold WinH.e k) := by
  have E := WinH.rows k hk
  refine ⟨g, o, rejoin_zero _ _ _ _ _ _ E.1 E.2.2.1.1, ?_, late_zero _ _ true E.2.2.1.1⟩
  change Bill.scaled (if 6 ≤ q ∧ q ≤ 10 then 0 else (getBill k q).last) ≤ _
  split
  · exact late_zero _ _ false E.2.2.1.1
  · exact f (by assumption)

theorem assemble (m : Measured readBoth) (tail : EndPrices)
    (g : UpperRows)
    (o : ∀ k q, k < 3 → 7 ≤ q → q ≤ 28 → Opening k q)
    (f : ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 7 ≤ q → q ≤ 28 → ¬(6 ≤ q ∧ q ≤ 10) → Last k q) :
    SignedCoverage := by
  refine signed m ?_ tail
  intro k hk inst q lo hi
  exact row hk (g k hk q lo hi) (o k q hk lo hi) (f k hk q lo hi)

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
