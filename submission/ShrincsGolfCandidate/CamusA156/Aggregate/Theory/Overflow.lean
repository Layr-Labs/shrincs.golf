import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band4Hits
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

noncomputable section
namespace AggregateOverflow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid

noncomputable def base : Nat := 2^128
noncomputable def scale (i : Nat) := Nat.pow 1020 i
noncomputable def thinning (n : Nat) := Nat.pow 2 (Nat.sub n 6)

namespace Accelerated
private theorem collect_push (f : Nat → Nat) (xs : List Nat) (i : Nat) :
    collect (xs ++ [i]) f = collect xs f + f i := by
  induction xs with
  | nil => simp [collect]
  | cons j ys ih =>
    change f j + collect (ys ++ [i]) f = (f j + collect ys f) + _
    rw [ih, Nat.add_assoc]

noncomputable def total (k : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j a => Nat.add a (f j)) k

theorem total_spec (k : Nat) (f : Nat → Nat) :
    total k f = collect (List.range k) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, collect_push, ← ih]
    rfl

noncomputable def weighted (w : Kind) (q n i : Nat) : Nat :=
  total (Nat.add (min i (Nat.sub q n)) 1) fun l =>
    bindN (Nat.sub i l) fun h => Nat.mul (liveNames w n h) (newNames w q n l)

theorem weighted_spec : weighted = highNum := by
  funext w q n i
  unfold weighted highNum
  rw [total_spec]
  rfl
end Accelerated

end AggregateOverflow
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 17000
set_option exponentiation.threshold 4100

noncomputable section
namespace AggregateOverflow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateBasis AggregateRates AggregateModel

theorem cross {x y a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : x*b ≤ y*a) :
    amount a x ≤ amount b y := by
  have hl := amt_mul x b ha hb
  have hr := amt_mul y a hb ha
  rw [amt_self hb,Rat.mul_one] at hl
  rw [amt_self ha,Rat.mul_one,Nat.mul_comm b a] at hr
  rw [hl,hr]
  exact amount_mono (Nat.mul_pos ha hb) h

theorem base_pos : 0 < base := Nat.two_pow_pos _
theorem scale_pos (i : Nat) : 0 < scale i := Nat.pow_pos (by decide : 0 < 1020)
theorem thinning_pos (n : Nat) : 0 < thinning n := Nat.two_pow_pos _

noncomputable def share (n : Nat) := amount (thinning n) 1

theorem share_nn (n : Nat) : 0 ≤ share n := amt_nn _ (thinning_pos n)

theorem rescale (i n : Nat) (a b : Rat) :
    (scale i:Rat) * (a*b) = (amount (scale n) (scale i) * a) * ((scale n:Rat)*b) := by
  have he := erase_den (scale i) (scale n) (scale_pos n)
  rw [← he]
  grind


theorem geometric : collect (List.range' 7 73) share ≤ 1 := by decide +kernel

theorem collapse (f : Nat → Rat) (hf : 0 ≤ f 7) :
    collect (active 79) (fun n => share n * f (min 7 n)) ≤ collect (List.range 8) f := by
  have hl : collect (List.range 7) (fun n => share n * f (min 7 n)) = collect (List.range 7) f := by
    apply eq_sum
    intro n hn
    have ht := List.mem_range.mp hn
    have ho : thinning n = 1 := by unfold thinning; rw [show Nat.sub n 6 = 0 by change n-6 = 0; omega] <;> rfl
    unfold share
    rw [ho,amt_self (by decide : 0 < 1),Rat.one_mul,Nat.min_eq_right (by omega : n ≤ 7)]
  have hr : collect (List.range' 7 73) (fun n => share n * f (min 7 n)) =
      collect (List.range' 7 73) share * f 7 := by
    rw [← sum_right]
    apply eq_sum
    intro n hn
    have ht := List.mem_range'.mp hn
    rw [Nat.min_eq_left (by omega : 7 ≤ n)]
  rw [show active 79 = List.range 7 ++ List.range' 7 73 by decide +kernel,
    show List.range 8 = List.range 7 ++ [7] by decide, sum_append,sum_append,hl,hr]
  have hx := Rat.mul_le_mul_of_nonneg_right geometric hf
  rw [Rat.one_mul] at hx
  change _ ≤ _ + (f 7 + 0)
  rw [Rat.add_zero]
  exact rat_add_le_add_ws Rat.le_refl hx


end AggregateOverflow
end

end ShrincsGolfCandidate.M_45ad1de739daae36
