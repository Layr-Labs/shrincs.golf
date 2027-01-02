import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Overflow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.StepNodes
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_2daee235e8c9e93f
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5

open ShrincsGolfCandidate.M_e6561a166a4c7055

open ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_5a0a278e1fc7e1e1

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateCoins
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateMoment AggregateDual

/-- All amounts in the finite evaluation use a common dyadic unit. -/
structure Pays (x : Rat) (a : Nat) : Prop where
  pos : 0 ≤ x
  le : x ≤ amount Q192 a

noncomputable def ceil (a b : Nat) := Nat.div (Nat.sub (Nat.add a b) 1) b
noncomputable def liftQ (d a : Nat) := ceil (Nat.mul a Q192) d
noncomputable def product (a b : Nat) := ceil (Nat.mul a b) Q192
noncomputable def part (d w a : Nat) := Nat.add (ceil (Nat.mul w a) d) 1
noncomputable def mix (d w v a b : Nat) := Nat.add (ceil (Nat.add (Nat.mul w a) (Nat.mul v b)) d) 1

theorem qpos : 0 < Q192 := Nat.two_pow_pos 192

theorem round_le {d : Nat} (hd : 0 < d) (a : Nat) :
    amount (d*Q192) a ≤ amount Q192 (ceil a d) := by
  have h := Rat.mul_le_mul_of_nonneg_right (divCeil_ge_rat (a:=a) hd) (amt_nn 1 qpos)
  change amount d a * amount Q192 1 ≤ (ceil a d:Rat) * amount Q192 1 at h
  rw [amt_mul _ _ hd qpos,AggregateBasis.put_cast,Nat.mul_one,Nat.mul_one] at h
  exact h

theorem rounded_amount {a d : Nat} (hd : 0 < d) : Pays (amount d a) (liftQ d a) :=
  ⟨amt_nn _ hd,amount_up _ hd qpos⟩

variable {x y : Rat} {a b : Nat}
theorem Pays.raise (h : Pays x a) (ha : a ≤ b) : Pays x b :=
  ⟨h.pos,Rat.le_trans h.le (amount_mono qpos ha)⟩

theorem eq_le {x y : Rat} (e : x = y) : x ≤ y := e ▸ Rat.le_refl
theorem exactQ (a : Nat) : Pays (amount Q192 a) a := ⟨amt_nn _ qpos,Rat.le_refl⟩
theorem zero : Pays 0 0 := ⟨Rat.le_refl,eq_le (amt_zero _).symm⟩
theorem one : Pays 1 Q192 := ⟨by decide,eq_le (amt_self qpos).symm⟩
theorem nat (n : Nat) : Pays (n:Rat) (Nat.mul n Q192) := by
  have ht := AggregateBasis.put_cast n Q192 Q192
  rw [amt_self qpos,Rat.mul_one] at ht
  exact ⟨Rat.natCast_nonneg,eq_le ht⟩

theorem Pays.add (h : Pays x a) (k : Pays y b) : Pays (x+y) (Nat.add a b) := by
  refine ⟨Rat.add_nonneg h.pos k.pos,?_⟩
  rw [show Nat.add a b = a+b from rfl,amt_add]
  exact rat_add_le_add_ws h.le k.le

theorem safe_mul {x y a b : Rat} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ≤ a) (k : y ≤ b) :
    x*y ≤ a*b := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left k hx)
      (Rat.mul_le_mul_of_nonneg_right h hb)

theorem Pays.mul (h : Pays x a) (k : Pays y b) : Pays (x*y) (product a b) := by
  refine ⟨Rat.mul_nonneg h.pos k.pos,Rat.le_trans (safe_mul h.pos (amt_nn _ qpos) h.le k.le) ?_⟩
  rw [amt_mul _ _ qpos qpos]
  exact round_le qpos _

theorem Pays.weight (h : Pays x a) {d : Nat} (hd : 0 < d) (w : Nat) :
    Pays (amount d w*x) (ceil (Nat.mul w a) d) := by
  refine ⟨Rat.mul_nonneg (amt_nn w hd) h.pos,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h.le (amt_nn w hd)) ?_⟩
  rw [amt_mul _ _ hd qpos]
  exact round_le hd _


noncomputable def total {A : Type} (xs : List A) (f : A → Nat) :=
  xs.foldr (fun x y => Nat.add (f x) y) 0

theorem add_up {A : Type} {xs : List A} {f : A → Rat} {g : A → Nat}
    (h : ∀ x ∈ xs, Pays (f x) (g x)) : Pays (collect xs f) (total xs g) := by
  induction xs with
  | nil => exact zero
  | cons a xs ih => exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end AggregateCoins
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateCoins
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1 A156.RowsClosed.Calendar8.Grid
open AggregateMoment AggregateRates AggregateCurve AggregateBasis AggregateStep

theorem hundred : 0 < 100 := by decide

noncomputable def free (b : Band) (z used : Nat) :=
  Nat.add (Nat.mul (Nat.sub b.shift used) 100) z

theorem point (b : Band) (z d : Nat) :
    available b d (amount b.scale z) = amount 100 (free b z d) := by
  change (↑(b.shift-d) : Rat) + amount 100 b.scale * amount b.scale z =
    amount 100 ((b.shift-d)*100+z)
  rw [amt_add,← put_cast,amt_self hundred,Rat.mul_one]
  rw [← show (b.scale:Rat) * amount 100 1 = amount 100 b.scale from by
    rw [put_cast,Nat.mul_one]]
  rw [Rat.mul_comm _ (amount 100 1),Rat.mul_assoc,erase_den _ _ b.scale_pos,
    Rat.mul_comm,put_cast,Nat.mul_one]

noncomputable def monomial (z n a : Nat) :=
  ceil (Nat.mul (Nat.pow z n) a) (Nat.pow 100 n)

noncomputable def eval (p : Series) (z : Nat) := total p fun t => monomial z t.1 t.2

theorem eval_ok (p : Series) (z : Nat) :
    Pays (AggregateCurve.value p (amount 100 z)) (eval p z) := by
  refine add_up fun t _ => ?_
  rw [pow_amount hundred]
  exact (exactQ _).weight (Nat.pow_pos hundred) _

theorem along_ok (p : Series) (b : Band) (z : Nat) :
    Pays (along p b (amount b.scale z)) (eval p z) := by
  unfold along
  rw [point,show free b z b.shift = z from by simp [free]]
  exact eval_ok ..


end AggregateCoins
end

set_option maxRecDepth 15000
set_option exponentiation.threshold 2500

noncomputable section
namespace AggregateCoins
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.Calendar8.Grid
open AggregateMoment AggregateCurve AggregateStep AggregateGrade

noncomputable def C : Nat := 2^22*Y0*2^160
noncomputable def startWeight (u : Owner) := u.fullPos*zNum*u.slot*exR u 0

theorem pre_weight (u : Owner) :
    AggregateDual.share u * AggregateKernel.damp u = amount C (startWeight u) := by
  cases u <;> decide +kernel

noncomputable def weightN (v : Node) (t : Tier) (u : Owner) :=
  liftQ (Nat.mul C (divisor t)) (Nat.mul (v.mass u) (startWeight u))

theorem weight_ok (v : Node) (t : Tier) (u : Owner) :
    Pays (v.weight t u) (weightN v t u) := by
  have hc : 0 < C := by decide
  unfold Node.weight outside
  rw [pre_weight,amt_mul _ _ hc (divisor_pos t),Nat.mul_one,Rat.mul_comm,AggregateBasis.put_cast]
  exact rounded_amount (Nat.mul_pos hc (divisor_pos t))


end AggregateCoins
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateCoins
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1 A156.RowsClosed.Calendar8.Grid
open AggregateMoment AggregateRates AggregateStep


theorem nil_mem : ([]:Tag) ∈ tags := by decide +kernel

end AggregateCoins
end

end ShrincsGolfCandidate.M_2daee235e8c9e93f
