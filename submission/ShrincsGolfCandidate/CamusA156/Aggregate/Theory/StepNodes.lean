import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Overflow
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GateTables

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_5a0a278e1fc7e1e1
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5

open ShrincsGolfCandidate.M_45ad1de739daae36
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

noncomputable section
namespace AggregateStep
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateModel


noncomputable def factor (i : Nat) : Rat := (AggregateOverflow.scale i:Rat)

theorem size_bound {w : Kind} {r : Profile} (hr : r ∈ Word.verified w) :
    r.n + r.k ≤ 6 ∧ r.i ≤ r.n+r.k := by
  refine ⟨?_,verified_i w hr⟩
  rw [Word.verified_eq] at hr
  obtain ⟨a,h,_,_,rfl,_⟩ := Word.catalog_spec hr
  exact h

noncomputable def ratio (i n : Nat) := amount (AggregateOverflow.scale n) (AggregateOverflow.scale i)

theorem ratio_nn (i n : Nat) : 0 ≤ ratio i n := amt_nn _ (AggregateOverflow.scale_pos _)


end AggregateStep
end


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14500

noncomputable section
namespace AggregateStep
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateModel

noncomputable def divisorOf (u : Owner) := match u with
  | .u16 => 1
  | .u32 | .u64 => 2

theorem dv_pos (u : Owner) : 0 < divisorOf u := by cases u <;> decide

noncomputable def support (u : Owner) (n : Nat) := amount (divisorOf u ^ n) 1

theorem support_nn (u : Owner) (n : Nat) : 0 ≤ support u n :=
  amt_nn _ (Nat.pow_pos (dv_pos _))

theorem cancel (u : Owner) (n : Nat) :
    factor n * discount (width u) n = support u n := by
  have h : siteDen (width u) = 1020*divisorOf u := by cases u <;> rfl
  have he : siteDen (width u)^n = AggregateOverflow.scale n * divisorOf u ^ n := by
    rw [h,Nat.mul_pow]; rfl
  unfold factor discount support
  rw [he,AggregateBasis.put_cast,Nat.mul_one]
  have hu := amt_mul (AggregateOverflow.scale n) 1 (AggregateOverflow.scale_pos n)
    (Nat.pow_pos (dv_pos u) (n:=n))
  rw [Nat.mul_one,amt_self (AggregateOverflow.scale_pos n),Rat.one_mul] at hu
  exact hu.symm

theorem support_le (u : Owner) (n : Nat) : support u n ≤ support u (min 7 n) := by
  apply AggregateOverflow.cross (Nat.pow_pos (dv_pos u)) (Nat.pow_pos (dv_pos u))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (dv_pos u) (Nat.min_le_right ..))


end AggregateStep
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

noncomputable section
namespace AggregateStep
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateModel

structure Node where
  tick : Nat
  mass : Owner → Nat

noncomputable def Node.atBand (v : Node) (b : Band) := amount b.scale v.tick

noncomputable def Node.weight (v : Node) (t : Tier) (u : Owner) :=
  outside t u * (v.mass u:Rat)

noncomputable def Node.make (a b c : Tick) : Node :=
  ⟨a.x,fun u => match u with
    | .u16 => a.w
    | .u32 => b.w
    | .u64 => c.w⟩

noncomputable def nodes (d : Scheme) : List Node :=
  let pts := fun u => (d.rule u).all d.band.scale
  (pts .u16).zipWith (fun a bc => Node.make a bc.1 bc.2) ((pts .u32).zip (pts .u64))


end AggregateStep
end

end ShrincsGolfCandidate.M_5a0a278e1fc7e1e1
