-- 2026-12-18, Kasimir. Check each order separately for large loads.
-- The 8/9 term is counted twice through the exact exchange law.
import ShrincsGolfCandidate.Match.PairedBasis
import ShrincsGolfCandidate.Match.PairedLastRates
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix
open Pair54.Row.Live.High.Cache.Paired.Face
open ScorePlan ScorePlan.Last
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (scope prob net)
open Paired.Line.Late.Rear (charged1 charged2 fees_ready1 fees_ready2)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def LastCharge (k q : ℕ) [NeZero (Sheet.own k)] :=
  ((getBill k q).last:ℚ)/2^196 ≤
    PathClip.moment (scope (Sheet.own k) q false) prob (net (threshold WinH.e k))

def lateCheck (k q : ℕ) (u v : Flow.Rows) :=
  Flow.force (PairedRows.gather q (Sheet.own k) 1 u) fun a =>
  Flow.force (PairedRows.gather q (Sheet.own k) 2 v) fun b =>
    Nat.ble (getBill k q).last (receipt (WinH.numer k) (WinH.denom k) a b)

theorem lateRefund {k q : ℕ} [NeZero (Sheet.own k)] (hk : k < 3)
    (lq : 2 ≤ q) (hq : q ≤ 28) (proofs : Rules 1 allTables ∧ Rules 2 allTables)
    {u v : Flow.Rows} (hu : runMatrix q 1 allTables charged1 6 = u)
    (hv : runMatrix q 2 allTables charged2 6 = v) (ok : lateCheck k q u v = true) :
    LastCharge k q := by
  have E := WinH.rows k hk
  have S := classes hk
  rw [lateCheck,force_eq,force_eq] at ok
  exact matrix_slot fees_ready1 fees_ready2 S lq hq
    (Head.Strip.power1.route S) (Head.Strip.power2.route S) proofs E.2.2.1.1 E.1 E.2.1
    (congrArg (PairedRows.gather q (Sheet.own k) 1) hu)
    (congrArg (PairedRows.gather q (Sheet.own k) 2) hv)
    (Nat.le_of_ble_eq_true ok)

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Flow
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Fees)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

variable {q n : ℕ} {u : Store} {v x y z w : Rows} {g : Laws}

theorem first_piece (h : advanceRows q 1 g u (n+1) = v)
    (hx : Flow.same (part q g v 8 0) x = true)
    (hy : Flow.same (part q g v 9 0) y = true)
    (hu : Flow.same (join1 q x y) w = true) :
    advanceRows q 1 g u (n+2) = w := by
  apply advance_row h
  rw [← first_join,show part q g v 8 0 = x from beq_iff_eq.mp hx,
    show part q g v 9 0 = y from beq_iff_eq.mp hy]
  exact hu

theorem second_piece (hs : exchange g) (h : advanceRows q 2 g u (n+1) = v)
    (hx : Flow.same (part q g v 8 8) x = true)
    (hy : Flow.same (part q g v 8 9) y = true)
    (hz : Flow.same (part q g v 9 9) z = true)
    (hu : Flow.same (join2 q x y z) w = true) :
    advanceRows q 2 g u (n+2) = w := by
  apply advance_row h
  rw [cross_wave q g v hs,← second_join,show part q g v 8 8 = x from beq_iff_eq.mp hx,
    show part q g v 8 9 = y from beq_iff_eq.mp hy,
    show part q g v 9 9 = z from beq_iff_eq.mp hz]
  exact hu

def pieceRun (q k : ℕ) (w : Array Fees) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let mut v := firstOffer q k books w
  Split.proofTable `v1 v
  for d in [2:7] do
    let bg := swept q v
    let rows := books.map fun p => one q p.1 p.2 bg
    for i in [:rows.size] do
      Split.proofTable (Lean.Name.mkSimple s!"p{d}_{i}") rows[i]!
    v := Flow.cells q 7 fun a b h =>
      let x := fun i : ℕ => atH rows[i]! a b h
      if k = 1 then down (mask 79) (x 0 + x 1) 1
      else down (mask 79) (x 0 + 2*x 1 + x 2) 2
    Split.proofTable (Lean.Name.mkSimple s!"v{d}") v

elab "latePieces " q:num k:num "[" names:ident,* "]" : command => do
  let nums ← names.getElems.mapM fun i => loadNumbers i.getId
  pieceRun q.getNat k.getNat nums

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
