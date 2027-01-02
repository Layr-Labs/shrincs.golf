import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Overflow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.StepNodes
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Coins
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_69c5c9e117fe512c
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5

open ShrincsGolfCandidate.M_e6561a166a4c7055

open ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_5a0a278e1fc7e1e1

open ShrincsGolfCandidate.M_2daee235e8c9e93f
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateFlow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateMoment AggregateStep AggregateRates AggregateBasis AggregateCoins

/-- The two constants in a release rate do not depend on any node or tag. -/
noncomputable def floorDen (p : Pair) (r n : Nat) :=
  AggregateOverflow.scale n * (natFact r * p.den * 100^r)
noncomputable def rawCost (p : Pair) (i n r v : Nat) :=
  amount (floorDen p r n) (AggregateOverflow.scale i*v)

noncomputable def k0 (p : Pair) (i n r : Nat) := up S240 (AggregateOverflow.scale i*p.base) (floorDen p r n)
noncomputable def k1 (p : Pair) (i n r : Nat) :=
  up S240 (AggregateOverflow.scale i*(2*p.extra-p.base)) (floorDen p r n)


theorem den_pos {p : Pair} (hp : 0 < p.den) (r n : Nat) : 0 < floorDen p r n :=
  Nat.mul_pos (AggregateOverflow.scale_pos n)
    (Nat.mul_pos (Nat.mul_pos (natFact_pos _) hp) (Nat.pow_pos hundred))

theorem per_cent (x : Nat) : amount 100 (x*100) = (x:Rat) := by
  rw [← put_cast,amt_self hundred,Rat.mul_one]


end AggregateFlow
end

set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateFlow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateMoment AggregateStep AggregateRates AggregateBasis AggregateCoins

noncomputable def peak (x y : Nat) := Nat.add (Nat.sub x y) y

noncomputable def merge (ts : List Tag) (g : Tag → Nat) :=
  ts.foldr (fun t v => peak (g t) v) 0


variable {t : Tag}

theorem below_merge {ts : List Tag} (ht : t ∈ ts) (g : Tag → Nat) : g t ≤ merge ts g := by
  induction ts with
  | nil => contradiction
  | cons x xs ih =>
    change g t ≤ g x - merge xs g + merge xs g
    rcases List.mem_cons.mp ht with rfl|h
    · omega
    exact Nat.le_trans (ih h) (Nat.le_add_left ..)


end AggregateFlow
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateFlow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateMoment AggregateStep AggregateRates AggregateBasis AggregateCoins

noncomputable def unit := S240 * (Q192 * Q192)
theorem unit_pos : 0 < unit := Nat.mul_pos s240_pos (Nat.mul_pos qpos qpos)

structure Billed (x : Rat) (v : Nat) : Prop where
  pos : 0 ≤ x
  le : x ≤ amount unit v

noncomputable def invoiceQ (a : Nat) := ceil a (Nat.mul S240 Q192)

theorem Billed.pays {x : Rat} {v : Nat} (h : Billed x v) : Pays x (invoiceQ v) := by
  refine ⟨h.pos,Rat.le_trans h.le ?_⟩
  unfold unit
  rw [← Nat.mul_assoc]
  exact round_le (Nat.mul_pos s240_pos qpos) _

noncomputable def order (r : Profile) := Nat.sub (Nat.add r.n r.k) r.i


end AggregateFlow
end

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateFlow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.Calendar8.Grid
open AggregateMoment AggregateStep AggregateRates AggregateBasis AggregateCoins

noncomputable def key (m : Nat) (t : Tag) : Nat :=
  if m = 1 then 0 else
  if m = 2 then (if t.length < 4 then 0 else 1) else
  if t.length < 4 then t.length else
  if m = 6 then 4 + costly t 1 else
  if m = 7 then 4 + 2 * costly t 1 + (if t.head? = some 0 then 0 else 1) else
  if m = 8 then 4 + 3 * costly t 1 + t.headD 0 else 4

noncomputable def exactAt (m : Nat) (t : Tag) := m == 0 || m == 12 && Nat.ble 4 t.length


end AggregateFlow
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 19500

noncomputable section
namespace AggregateFlow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.Calendar8.Grid
open AggregateMoment AggregateStep AggregateRates AggregateBasis AggregateCoins AggregateDual

noncomputable def force {α : Type} (d : Bool) (f : Bool → α) := if d then f true else f false
theorem force_eq {α : Type} (d : Bool) (f : Bool → α) : force d f = f d := by cases d <;> rfl


noncomputable def partOf (g : GridProfile) :=
  Nat.sub (Nat.add (Nat.add g.n g.k) (if g.debt && g.i != 1 then 1 else 0))
     (if g.hitsIdx == 0 then 1 else 0)


noncomputable def lineAt (w : Kind) (d : Bool) (i : Nat) :=
  (gridCatalog w).filter fun g => d == g.debt && Nat.beq i g.i


theorem split_line (w : Kind) (d : Bool) (i : Nat) (v : Profile → Rat) :
    collect (Word.verified w) (fun r => if d = r.debt then if i = r.i then v r else 0 else 0) =
      collect (lineAt w d i) (fun g => v g.toProfile) := by
  rw [← gridCatalog_sound,sum_map]
  unfold lineAt
  rw [sum_filter]
  apply eq_sum
  intro g _
  unfold GridProfile.toProfile
  simp only [Bool.and_eq_true,beq_iff_eq,Nat.beq_eq]
  by_cases hd : d = g.debt <;> by_cases hi : i = g.i <;> simp only [hd,hi,true_and,false_and,if_true,if_false]


end AggregateFlow
end

end ShrincsGolfCandidate.M_69c5c9e117fe512c
