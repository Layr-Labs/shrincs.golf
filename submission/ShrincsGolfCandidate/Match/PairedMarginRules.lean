import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedClassRates
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Compare the conditional payment to the certified diagonal entries.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
open Pair54.Flow (force)
variable {B H : Sheet}

def shifted (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  force (if d=2 then c else e) fun a =>
  force (if d=2 then e else c) fun b =>
    Fixed.crop (rankDen*rankDen)
      (activeCost n fun i j => activeCost m fun x k =>
        Nat.mul (charge d F c e i j x k) (charge d F a b x k i j))

theorem shifted_eq (d : Fin 4) (F : Table) (n m c e : ℕ) :
    shifted d F n m c e = levy d F n m c e := by
  rw [shifted,Live.Radix.force_eq,Live.Radix.force_eq,levy,pairs]
  apply congrArg (Fixed.crop _)
  rw [activeCost_eq]
  apply congrArg (unitPrice _ _ _ _)
  funext i j
  rw [activeCost_eq]
  apply congrArg (unitPrice _ _ _ _)
  funext x k
  rw [charge_eq,charge_eq]
  rfl

def baseline (H : Sheet) (d : Fin 4) (n m c e : ℕ) :=
  force (c + if d=2 then m else 0) fun x =>
  force ((if d=2 then c else e) + (if d=2 then n else 0)) fun y =>
    Ridge.root H 16 false n m x y

theorem baseline_eq (A : Ridge.Valid q B H) (d : Fin 4) (n m c e : ℕ) (h : n+m+c+e=q) :
    baseline H d n m c e = previous q d (Board.rate q B 16 false) n m c e := by
  simp only [baseline,Live.Radix.force_eq,previous]
  exact Ridge.root_eq (.inl rfl) A false _ _ _ _ (by split <;> omega) (by split <;> omega)

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Choose the relevant total ranges and retain a proven lower bound.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
variable {B H : Sheet}

def selected (L K n m : ℕ) :=
  n≠0 ∧ m≠0 ∧ 7<max n m ∧ max n m≤L ∧ min n m≤K

instance (L K n m : ℕ) : Decidable (selected L K n m) := by
  unfold selected
  infer_instance

def earned (H : Sheet) (F : Table) (L K : ℕ) (d : Fin 4) (n m c e : ℕ) :=
  if selected L K n m then
    (if d=2 then 3 else 4) * (baseline H d n m c e - shifted d F n m c e)
  else 0

theorem earned_le (A : Ridge.Valid q B H) (L K : ℕ) (d : Fin 4) (n m c e : ℕ) (h : n+m+c+e=q) :
    earned H (Board.rate q B 16 false) L K d n m c e ≤
      gap q d (Board.rate q B 16 false) n m c e := by
  rw [earned]
  split
  next v =>
    unfold selected at v
    rw [gap,if_neg (by omega : ¬(n=0 ∨ m=0)),if_neg (by omega : ¬(n≤7 ∧ m≤7)),baseline_eq A d n m c e h,shifted_eq]
  exact Nat.zero_le _

def subtotal (q : ℕ) (B H : Sheet) (L K : ℕ) (d : Fin 4) :=
  Parts.quad (if d=2 then Parts.parallel 16 else Parts.separate 16) q
    (earned H (Board.rate q B 16 false) L K d)

theorem subtotal_le (A : Ridge.Valid q B H) (L K : ℕ) :
    112 * subtotal q B H L K 2 + 128 * subtotal q B H L K 3 ≤
      rebate q 16 (Board.rate q B 16 false) := by
  refine le_trans ?_ (regained_le q _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Parts.quad_le (earned_le A L K 2)))
    (Nat.mul_le_mul_left _ (Parts.quad_le (earned_le A L K 3)))

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect the two root populations and residual classes for a one-sided credit calculation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open First.Parts (Quad)
open Projection.Reflect (flip_split)

def color (d : Fin 4) := if d=2 then Parts.parallel 16 else Parts.separate 16

def reverse (d : Fin 4) (f : Quad) : Quad :=
  fun i j c e => f j i (if d=2 then c else e) (if d=2 then e else c)

theorem quad_reverse (q : ℕ) (d : Fin 4) (f : Quad) :
    Parts.quad (color d) q (reverse d f) = Parts.quad (color d) q f := by
  have E : color d 1=color d 0 := by unfold color; split <;> rfl
  unfold Parts.quad Parts.charges
  simp only [E]
  apply congrArg (Parts.split 1 1 q)
  funext k l
  let g (i j : ℕ) := Parts.split (color d 2) (color d 3) l (f i j)
  refine Eq.trans ?_ (flip_split (color d 0) k g)
  apply congrArg (Parts.split _ _ _)
  funext i j
  unfold g reverse
  by_cases a : d=2
  · simp only [if_pos a]
  have C : color d 3 = color d 2 := by rw [color,if_neg a]; rfl
  simp only [if_neg a,C]
  exact flip_split _ _ (f j i)

theorem twice_le {d : Fin 4} {f g : Quad}
    (h : ∀ i j c e, i+j+c+e=q → f i j c e + reverse d f i j c e ≤ g i j c e) :
    2 * Parts.quad (color d) q f ≤ Parts.quad (color d) q g := by
  rw [two_mul]
  have E := Parts.quad_le (p:=color d)
    (f:=fun i j c e => f i j c e + reverse d f i j c e) h
  rw [Parts.quad_add,quad_reverse] at E
  exact E

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Exchange the two weighted active means by finite sum linearity.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Rounded (area)

theorem price_roll (n m : ℕ) (g : ℕ → Amount) :
    unitPrice 16 false n 0 (fun i j => Fixed.roll m fun k => g k i j) =
      Fixed.roll m (fun k => unitPrice 16 false n 0 (g k)) := by
  simp only [unitPrice,area,Fixed.roll_eq,mul_sum]
  rw [sum_comm (s:=range m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem price_scale (n k : ℕ) (g : Amount) :
    unitPrice 16 false n 0 (fun i j => k * g i j) = k * unitPrice 16 false n 0 g := by
  simp only [unitPrice,area,Fixed.roll_eq,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]

theorem price_swap (n m : ℕ) (f : First.Parts.Quad) :
    unitPrice 16 false n 0 (fun i j => unitPrice 16 false m 0 (f i j)) =
      unitPrice 16 false m 0 (fun x k => unitPrice 16 false n 0 (fun i j => f i j x k)) := by
  have E (a : Amount) : unitPrice 16 false m 0 a =
      Fixed.roll (m+1) (fun x => Fixed.roll (m+1-x)
        (fun k => rankCost 16 false false 1 m 0 x k * a x k)) := rfl
  simp only [E]
  rw [price_roll n (m+1) (fun x i j => Fixed.roll (m+1-x)
    (fun k => rankCost 16 false false 1 m 0 x k * f i j x k))]
  apply congrArg (Fixed.roll _)
  funext x
  rw [price_roll n (m+1-x) (fun k i j => rankCost 16 false false 1 m 0 x k * f i j x k)]
  apply congrArg (Fixed.roll _)
  funext k
  exact price_scale n _ (fun i j => f i j x k)

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect both the new ceiling and the diagonal comparator exactly.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)

theorem shifted_turn (d : Fin 4) (F : Table) (n m c e : ℕ) :
    shifted d F n m c e =
      shifted d F m n (if d=2 then c else e) (if d=2 then e else c) := by
  rw [shifted_eq,shifted_eq,levy,levy]
  apply congrArg (Fixed.crop _)
  let a := if d=2 then c else e
  let b := if d=2 then e else c
  have E : (if d=2 then a else b) = c := by by_cases h : d=2 <;> simp [a,b,h]
  have K : (if d=2 then b else a) = e := by by_cases h : d=2 <;> simp [a,b,h]
  refine Eq.trans (price_swap n m (fun i j x k =>
    cost d F c e i j x k * cost d F a b x k i j)) ?_
  unfold pairs
  rw [E,K]
  apply congrArg (unitPrice _ _ _ _)
  funext x k
  apply congrArg (unitPrice _ _ _ _)
  funext i j
  rw [mul_comm]

theorem baseline_turn (H : Sheet) (d : Fin 4) (n m c e : ℕ) :
    baseline H d n m c e =
      baseline H d m n (if d=2 then c else e) (if d=2 then e else c) := by
  by_cases a : d=2 <;> simp only [baseline,Live.Radix.force_eq,Ridge.root,a,if_true,if_false] <;>
    rw [mul_comm]

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the exact twofold symmetry to disjoint intervals of active pairs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open First.Parts (Quad)
open Invoice.Fast (Sheet)

def code (n m : ℕ) := (m-8)*6+n

def gate (lo hi n m : ℕ) : Bool :=
  Nat.blt n m && Nat.ble lo (code n m) && Nat.blt (code n m) hi

theorem gate_iff (lo hi n m : ℕ) :
    gate lo hi n m = true ↔ n<m ∧ lo≤code n m ∧ code n m<hi := by
  simp [gate,and_assoc]

def slice (lo hi : ℕ) (f : Quad) : Quad :=
  fun i j c e => cond (gate lo hi i j) (f i j c e) 0

def income (q : ℕ) (d : Fin 4) (f : Quad) (lo hi : ℕ) :=
  2 * Parts.quad (color d) q (slice lo hi f)

theorem income_le (q : ℕ) (d : Fin 4) (f : Quad) (lo hi : ℕ)
    (s : ∀ i j c e, reverse d f i j c e = f i j c e) :
    income q d f lo hi ≤ Parts.quad (color d) q f := by
  refine twice_le fun i j c e _ => ?_
  have S := s i j c e
  unfold reverse at S ⊢
  simp only [slice,S,cond_eq_ite,gate_iff]
  split_ifs <;> omega

theorem earned_swap (H : Sheet) (F : Table) (L K : ℕ) (d : Fin 4) (i j c e : ℕ) :
    reverse d (earned H F L K d) i j c e = earned H F L K d i j c e := by
  have E : selected L K j i ↔ selected L K i j := by unfold selected; omega
  rw [reverse,earned,earned,←shifted_turn,←baseline_turn]
  simp only [E]

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Omit zero-weight sections before computing the residual sum.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open First.Parts (Quad)
open Pair54.Flow (force)

def transfer (d : Fin 4) (f : Quad) (lo hi n m : ℕ) :=
  let p := color d
  Parts.split (p 0) (p 1) n fun i j =>
    cond (gate lo hi i j) (Parts.split (p 2) (p 3) m (f i j)) 0

def tally (q : ℕ) (d : Fin 4) (f : Quad) (lo hi : ℕ) :=
  2 * Parts.split 1 1 q (transfer d f lo hi)

theorem tally_eq (q : ℕ) (d : Fin 4) (f : Quad) (lo hi : ℕ) :
    tally q d f lo hi = income q d f lo hi := by
  unfold tally income Parts.quad Parts.charges
  apply congrArg (2*·)
  apply congrArg (Parts.split _ _ _)
  funext n m
  unfold transfer
  apply congrArg (Parts.split _ _ _)
  funext i j
  unfold slice
  cases gate lo hi i j
  · simp [Parts.split_sum]
  rfl

theorem income_add (q : ℕ) (d : Fin 4) (f : Quad) {lo m hi : ℕ}
    (a : lo≤m) (b : m≤hi) :
    income q d f lo m + income q d f m hi = income q d f lo hi := by
  unfold income
  rw [←mul_add,←Parts.quad_add]
  apply congrArg (2*·)
  apply congrArg (Parts.quad _ _)
  funext i j c e
  simp only [slice,cond_eq_ite,gate_iff]
  split_ifs <;> omega

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine independently checked lower bounds on adjacent intervals.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
open First.Parts (Quad)

def mass (d : Fin 4) := if d=2 then 112 else 128

def unit (q : ℕ) := 16 * (64^q * Fixed.two)

structure Ledger (q : ℕ) (d : Fin 4) (f : Quad) (lo hi v : ℕ) : Prop where
  order : lo ≤ hi
  bound : v * unit q ≤ mass d * income q d f lo hi * 2^196

variable {f : Quad} {lo hi mid v w : ℕ}

theorem Ledger.check (a : lo≤hi)
    (b : v * unit q ≤ mass d * tally q d f lo hi * 2^196) :
    Ledger q d f lo hi v := by
  rw [tally_eq] at b
  exact ⟨a,b⟩

theorem Ledger.add (A : Ledger q d f lo mid v) (B : Ledger q d f mid hi w) :
    Ledger q d f lo hi (v+w) := by
  refine ⟨A.order.trans B.order,?_⟩
  rw [add_mul,←income_add q d f A.order B.order,mul_add,add_mul]
  exact Nat.add_le_add A.bound B.bound

theorem Ledger.le (A : Ledger q d f lo hi v)
    (s : ∀ i j c e, reverse d f i j c e = f i j c e) :
    v * unit q ≤ mass d * Parts.quad (color d) q f * 2^196 :=
  A.bound.trans <| Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ (income_le q d f lo hi s)

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Settle both classes using the proved payment table.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Margin
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
variable {B H : Sheet} {lo hi lo' hi' v w L K : ℕ}

def task (q : ℕ) (B H : Sheet) (L K : ℕ) (d : Fin 4) :=
  earned H (Board.rate q B 16 false) L K d

theorem finish (A : Ridge.Valid q B H)
    (P : Ledger q 2 (task q B H L K 2) lo hi v)
    (Q : Ledger q 3 (task q B H L K 3) lo' hi' w) :
    (v+w) * (16 * (64^q * Fixed.two)) ≤ rebate q 16 (Board.rate q B 16 false) * 2^196 := by
  have E := P.le (earned_swap _ _ _ _ _)
  have D := Q.le (earned_swap _ _ _ _ _)
  rw [add_mul]
  refine le_trans (Nat.add_le_add E D) ?_
  rw [←add_mul]
  exact Nat.mul_le_mul_right _ (subtotal_le A L K)

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
