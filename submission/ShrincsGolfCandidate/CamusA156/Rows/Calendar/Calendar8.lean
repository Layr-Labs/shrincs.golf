-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Rows.Calendar.Total
import ShrincsGolfCandidate.CamusA156.Rows.RoomBridge
import ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section
namespace A156.RowsClosed.Calendar8

open scoped Classical
open A156.Geometry A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three A156.Two
open A156.RowsClosed.StripPositive A156.RowsClosed.Window A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowGeom A156.RowsClosed.WindowCore A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound2

open A156.RowsClosed.WindowSound3

open A156.RowsClosed.WindowSound4

/-! End-to-end interface for the eight-column proof. The two inputs on this
route are the comparison with the layout law and the finite integer check.
The latter depends only on the selected catalog and logical root prices. -/

open A156.C4Gates.FiniteRows

def width : Owner → Nat
  | .u16 => 16
  | .u32 => 32
  | .u64 => 64

def row (c : Catalog) (p : RootFee) (u : Owner) (q : Nat) : Nat :=
  totalGrid (width u) q p (runGrid c (width u) q)

def law (c : Catalog) (p : RootFee) (u : Owner) (q : Nat) : Rat :=
  total (width u) q p (run c (width u) q)

theorem rounding (c : Catalog) (p : RootFee) (u : Owner) (q : Nat) :
    law c p u q ≤ amount S300 (row c p u q) :=
  total_bound (run_bound c (width u) q) _ _ p

def ValidReduction (c : Catalog) (p : RootFee) : Prop :=
  ∀ (u : Owner) (q : Nat), 5 ≤ q → q < 80 →
    (layouts (A156.C4Gates.FiniteRows.center u) (q+1)).prob (RoomBridge.occursQ q) ≤
      law c p u q

end A156.RowsClosed.Calendar8
end
