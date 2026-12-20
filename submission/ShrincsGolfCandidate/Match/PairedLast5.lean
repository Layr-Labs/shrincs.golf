-- 2026-12-18, Kasimir. Check each selected integer refund against
-- the two replayed last-leaf columns and use the exact signed window.
import ShrincsGolfCandidate.Match.PairedBasis
import ShrincsGolfCandidate.Match.PairedLastRates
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
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (charged1 charged2)
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (lateRefund LastCharge)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R5K1
lateWaves 5 1 [ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees80,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees90]
theorem phase1 : runMatrix 5 1 allTables charged1 1 = v1 :=
  begin_row (q:=5) (k:=1) (g:=allTables) (u:=bank charged1) (by decide +kernel)
theorem phase2 : runMatrix 5 1 allTables charged1 2 = v2 :=
  advance_row (n:=0) phase1 (by decide +kernel)
theorem phase3 : runMatrix 5 1 allTables charged1 3 = v3 :=
  advance_row (n:=1) phase2 (by decide +kernel)
theorem phase4 : runMatrix 5 1 allTables charged1 4 = v4 :=
  advance_row (n:=2) phase3 (by decide +kernel)
theorem phase5 : runMatrix 5 1 allTables charged1 5 = v5 :=
  advance_row (n:=3) phase4 (by decide +kernel)
theorem phase6 : runMatrix 5 1 allTables charged1 6 = v6 :=
  advance_row (n:=4) phase5 (by decide +kernel)
end R5K1

namespace R5K2
lateWaves 5 2 [ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees88,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees89,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees98,ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.fees99]
theorem phase1 : runMatrix 5 2 allTables charged2 1 = v1 :=
  begin_row (q:=5) (k:=2) (g:=allTables) (u:=bank charged2) (by decide +kernel)
theorem phase2 : runMatrix 5 2 allTables charged2 2 = v2 :=
  advance_row (n:=0) phase1 (by decide +kernel)
theorem phase3 : runMatrix 5 2 allTables charged2 3 = v3 :=
  advance_row (n:=1) phase2 (by decide +kernel)
theorem phase4 : runMatrix 5 2 allTables charged2 4 = v4 :=
  advance_row (n:=2) phase3 (by decide +kernel)
theorem phase5 : runMatrix 5 2 allTables charged2 5 = v5 :=
  advance_row (n:=3) phase4 (by decide +kernel)
theorem phase6 : runMatrix 5 2 allTables charged2 6 = v6 :=
  advance_row (n:=4) phase5 (by decide +kernel)
end R5K2

theorem refund5_0 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 0)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 0 5 :=
  lateRefund (k:=0) (q:=5) (by decide) (by decide) (by decide) p R5K1.phase6 R5K2.phase6 (by decide +kernel)

theorem refund5_1 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 1)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 1 5 :=
  lateRefund (k:=1) (q:=5) (by decide) (by decide) (by decide) p R5K1.phase6 R5K2.phase6 (by decide +kernel)

theorem refund5_2 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 2)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 2 5 :=
  lateRefund (k:=2) (q:=5) (by decide) (by decide) (by decide) p R5K1.phase6 R5K2.phase6 (by decide +kernel)

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
