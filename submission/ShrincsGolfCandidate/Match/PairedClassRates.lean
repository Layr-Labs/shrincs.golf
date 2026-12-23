import ShrincsGolfCandidate.Match.PairedClass
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntryPrice
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Multiply by one passive stride using only three shifts.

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

namespace Projection.Fast
open Pair54.Flow (force)

def shift (z : Bool) (k v : ℕ) :=
  cond z (v <<< (Nat.mul 896 k)) v

theorem shift_eq (z : Bool) (k v : ℕ) : shift z k v = v * mark z k := by
  cases z <;> simp only [shift,mark,word,cond_false,cond_true,Nat.mul_eq,
    Nat.shiftLeft_eq,one_mul,mul_one]

def advance (z : Bool) (W : ℕ) (l : Bool) (C D v : ℕ) :=
  force v fun x =>
  cond (Nat.beq x 0) 0 <|
    Nat.add (Nat.mul (12*(C+D)) x) (shift z (Nat.mul W W)
      (Nat.add (Nat.add (shift z 1 (Nat.mul C x)) (shift z W (Nat.mul (if l then C else D) x)))
        (Nat.mul (if l then 2*C+4*D else 3*(C+D)) x)))

theorem advance_eq (z : Bool) (W : ℕ) (l : Bool) (C D v : ℕ) :
    advance z W l C D v = v * stride z W l C D := by
  simp only [advance,Live.Radix.force_eq,Nat.beq_eq,cond_eq_ite,Nat.mul_eq,
    Nat.add_eq,shift_eq,stride]
  split
  next h => rw [h,zero_mul]
  cases z <;> simp only [mark,cond_true,cond_false,sq,word_add] <;> ring

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect passive powers from highest degree to lowest in a single sweep.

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

namespace Projection.Fast

def horner (q : ℕ) (u f : ℕ → ℕ) :=
  Nat.rec (motive:= fun _ => ℕ) (f 0) (fun i a => Nat.add (u a) (f (i+1))) q

theorem horner_eq (q : ℕ) (u f : ℕ → ℕ) (S : ℕ) (h : ∀ a, u a = a*S) :
    horner q u f = ∑ i ∈ range (q+1), f i * S^(q-i) := by
  induction q with
  | zero => simp [horner]
  | succ q ih =>
    change u (horner q u f) + f (q+1) = _
    rw [h,ih,sum_mul,sum_range_succ _ (q+1),Nat.sub_self,pow_zero,mul_one]
    refine congrArg (· + f (q+1)) (sum_congr rfl fun i hi => ?_)
    have := mem_range.mp hi
    rw [mul_assoc,←pow_succ,show q-i+1=q+1-i by omega]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Exclude loads above fourteen by support before the active split.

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

namespace Projection.Fast
open Pair54.Flow (force)

def drive (q : ℕ) (p : Pop) (u : ℕ → ℕ) (g : Amount) :=
  horner q u fun k =>
    cond (Nat.ble k 14) (force k fun i => Nat.mul (Pair54.Flow.choose q i)
      (First.Parts.split (p 0) (p 1) i g)) 0

theorem drive_eq (q : ℕ) (p : Pop) (u : ℕ → ℕ) (g : Amount) (S : ℕ)
    (h : ∀ a, u a = a*S) (e : ∀ n m, 14<n+m → g n m=0) :
    drive q p u g = fold q p (fun n m f => g n m * S^f) := by
  simp only [drive,horner_eq _ _ _ S h,Live.Radix.force_eq,Nat.mul_eq,
    Live.Radix.choose_eq,cond_eq_ite,Nat.ble_eq,fold,First.Parts.split_sum,
    one_pow,one_mul]
  refine sum_congr rfl fun k _ => ?_
  split
  · rw [mul_assoc]
    simp only [sum_mul,mul_assoc]
  next hk =>
    rw [zero_mul]
    have E : ∀ n ∈ range (k+1), g n (k-n) = 0 := by
      intro n hn
      have := mem_range.mp hn
      exact e _ _ (by omega)
    symm
    rw [mul_eq_zero]
    right
    refine sum_eq_zero fun n hn => ?_
    rw [E n hn,zero_mul,mul_zero,mul_zero]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Factor active offsets into one polynomial for each direct side.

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

namespace Projection.Fast

theorem distribute (l : List ℕ) (u : ℕ) (f : ℕ → ℕ) :
    u*(l.map f).sum = (l.map fun i => u*f i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem distribute_right (l : List ℕ) (u : ℕ) (f : ℕ → ℕ) :
    (l.map f).sum*u = (l.map fun i => f i*u).sum := by
  simp only [mul_comm _ u,distribute]

def axis (z : Bool) (W : ℕ) (d : Fin 4) (K r n x : ℕ) :=
  ((row r n x).map fun u =>
    shift z (K * First.otherHit d (mirror u) + W^2 * pos u) (single r n x u)).sum

def joint (z : Bool) (W : ℕ) (d : Fin 4) (r n m x y : ℕ) :=
  Nat.mul (axis z W d W r n x) (axis z W d 1 r m y)

theorem mark_add (z : Bool) (i j : ℕ) : mark z (i+j) = mark z i * mark z j := by
  cases z <;> simp only [mark,cond_false,cond_true,one_mul,word_add]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Prove the two active factors and the repeated direct row agree with their original offsets.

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

namespace Projection.Fast

theorem joint_eq (z : Bool) (W : ℕ) (d : Fin 4) (r n m x y : ℕ) :
    joint z W d r n m x y = active z W (pair d r n m x y) := by
  rw [joint,Nat.mul_eq,axis,axis,distribute_right,active,pair]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [distribute,distribute]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  have E :
      address W (pos u+pos v) (First.otherHit d (mirror v)) (First.otherHit d (mirror u)) =
        (W * First.otherHit d (mirror u) + W^2 * pos u) +
        (1 * First.otherHit d (mirror v) + W^2 * pos v) := by
    unfold address
    ring
  rw [E,mark_add,shift_eq,shift_eq]
  ring

def repeatLine (z : Bool) (W n x y : ℕ) :=
  ((row 17 n x).map fun u =>
    if mirror u = y then shift z (W^2 * (pos u-y)) (own n x u) else 0).sum

theorem repeat_eq (z : Bool) (W n x y : ℕ) :
    repeatLine z W n x y = active z W (same n x y) := by
  simp only [repeatLine,active,same,address,mul_zero,add_zero,zero_add,shift_eq]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Pack direct profiles and absorb their denominator factors before advancing the passive recurrence.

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

namespace Projection.Fast

def bundle (z : Bool) (W : ℕ) (d : Fin 4) (x y n m : ℕ) :=
  if live d n m x y then
    Nat.mul (booster (n+m)) <|
      if d=0 then repeatLine z W n x y
      else if d=2 then joint z W d 4 n m x y + 2*joint z W d 8 n m x y
      else joint z W d 0 n m x y + joint z W d 4 n m x y + 2*joint z W d 8 n m x y
  else 0

theorem bundle_eq (z : Bool) (W : ℕ) (d : Fin 4) (x y n m : ℕ) :
    bundle z W d x y n m = booster (n+m) * active z W (profile d n m x y) := by
  by_cases a : live d n m x y = true
  · by_cases b : d=0
    · simp only [bundle,profile,a,if_true,if_pos b,repeat_eq,Nat.mul_eq]
    simp only [bundle,profile,a,if_true,if_neg b,joint_eq,Nat.mul_eq,active,common]
  simp only [bundle,profile,if_neg a,active,mul_zero]

theorem bundle_late (z : Bool) (W : ℕ) (d : Fin 4) (x y n m : ℕ) (e : 14<n+m) :
    bundle z W d x y n m = 0 := by
  have E : allowed d n m = false := by
    unfold allowed
    rw [decide_eq_false_iff_not]
    split_ifs <;> omega
  simp only [bundle,live,E,Bool.false_and,Bool.false_eq_true,if_false]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Translate the whole active column to a Horner evaluation.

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

namespace Projection.Fast
open Pair54.Flow (force)

def entry (q U : ℕ) (d : Fin 4) (z : Bool) (x y : ℕ) :=
  force (q+1-x-y) fun W =>
  force (color U d 2) fun C =>
  force (color U d 3) fun D =>
  drive q (color U d) (advance z W (lane d) C D) (bundle z W d x y)

theorem entry_eq (q U : ℕ) (d : Fin 4) (z : Bool) (x y : ℕ) :
    entry q U d z x y = atoms q U d z x y := by
  simp only [entry,Live.Radix.force_eq]
  rw [drive_eq _ _ _ _ _ (advance_eq _ _ _ _ _) (bundle_late _ _ _ _ _)]
  simp only [atoms,weight,volume,bundle_eq,mul_assoc]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read each digit by a single right shift and mask.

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

namespace Projection.Fast
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def product (q U : ℕ) (M : Sheet) (T : Computed.Book) (z : Bool) (x y : ℕ) :=
  tri (fun d => force (entry q U d z x y) fun a =>
    First.Parts.unit a (bars q U M T d z x y))

theorem product_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) (z : Bool) (x y : ℕ) :
    product q U M T z x y = columns q U M T z x y := by
  simp only [product,columns,Live.Radix.force_eq,First.Parts.unit_eq,entry_eq]

theorem field_eq (v j : ℕ) : Live.End.field 896 v j = read j v := by
  rw [read,word_eq,word_eq,pow_succ,Nat.mod_mul_right_div_self,Live.End.field_eq,radix]

def cell (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  Nat.add (Live.End.field 896 (product q U M T true x y) (target (q+1-x-y)))
    (tri (fun d => entry q U d false x y * multiplicity U d))

theorem cell_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :
    cell q U M T x y = price q U M T x y := by
  simp only [cell,price,dust,field_eq,product_eq,entry_eq,Nat.add_eq]

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check the mass bound and add the sixty-four direct pairs.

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

namespace Projection.Fast
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def total (q U : ℕ) (M : Sheet) (T : Computed.Book) :=
  Nat.add (Fixed.roll 8 fun x => Fixed.roll 8 fun y =>
    force x fun i => force y fun j => cell q U M T i j) (tri (owed q U))

def fits (q U : ℕ) (M : Sheet) (T : Computed.Book) :=
  Fixed.all 8 fun x => Fixed.all 8 fun y =>
    force x fun i => force y fun j => Nat.ble (product q U M T false i j + 1) radix

theorem total_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    total q U M T = quote q U M T := by
  simp only [total,quote,Fixed.roll_eq,Live.Radix.force_eq,Nat.add_eq,cell_eq]

theorem fits_true {M : Sheet} {T : Computed.Book} (h : fits q U M T = true) :
    Fits q U M T := by
  intro x hx y hy
  let m := fun a b => force a fun i => force b fun j =>
    Nat.ble (product q U M T false i j + 1) radix
  have K := Fixed.all_true (p:=m x) (n:=8) (i:=y)
    (Fixed.all_true (p:=fun a => Fixed.all 8 (m a)) (n:=8) (i:=x) h hx) hy
  unfold m at K
  simp only [Live.Radix.force_eq,product_eq,Nat.ble_eq] at K
  exact K

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Turn certified packed sums into the requested scaled joint ceiling.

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

namespace Projection.Fast
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

def denominator (q U : ℕ) := unit q * (U * (64^q * Fixed.two))

theorem ceiling {M : Sheet} {T : Computed.Book} {w : ℕ} (hu : U=16 ∨ U=32)
    (h : fits q U M T = true)
    (a : total q U M T * 2^196 ≤ w * denominator q U) :
    jointPrice q U M T * 2^196 ≤ w * (U*(64^q * Fixed.two)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<unit q by unfold unit; positivity)
  rw [←mul_assoc]
  have H := Nat.mul_le_mul_right (2^196) (quote_le hu (fits_true h))
  rw [←total_eq] at H
  exact H.trans (by simpa only [denominator,mul_left_comm w (unit q)] using a)

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Index direct pairs by intervals while preserving their total.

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

namespace Projection.Fast

def point (g : ℕ → ℕ → ℕ) (k : ℕ) := g (k/8) (k%8)

theorem index (x y : ℕ) (h : y<8) :
    (8*x+y)/8=x ∧ (8*x+y)%8=y := by omega

theorem point_eq (g : ℕ → ℕ → ℕ) (x y : ℕ) (h : y<8) :
    point g (8*x+y) = g x y := by
  simp only [point,(index x y h).1,(index x y h).2]

theorem points (g : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ range (8*n), point g k) =
      ∑ x ∈ range n, ∑ y ∈ range 8, g x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ n]
    refine congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)
    exact point_eq g n y (mem_range.mp hy)

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine independently checked intervals of a fixed-point sum.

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

namespace Projection.Fast
open Pair54.Flow (force)

structure Page where
  value : ℕ → ℕ
  guard : ℕ → Bool
  scale : ℕ

namespace Page

def amount (P : Page) (i n : ℕ) :=
  Fixed.roll n fun j => force (Nat.add i j) P.value

def fits (P : Page) (i n : ℕ) :=
  Fixed.all n fun j => force (Nat.add i j) P.guard

def initialSum (P : Page) (k : ℕ) := (∑ j ∈ range k, P.value j) * 2^196

theorem initialSum_add (P : Page) (i n : ℕ) :
    P.initialSum (i+n) = P.initialSum i + P.amount i n * 2^196 := by
  simp only [initialSum,amount,Fixed.roll_eq,Live.Radix.force_eq,Nat.add_eq,sum_range_add,add_mul]

theorem good {P : Page} {i n : ℕ} (H : P.fits i n = true) :
    ∀ j, i≤j → j < i+n → P.guard j = true := by
  intro j hj h
  unfold fits at H
  have K := Fixed.all_true (n:=n) (i:=j-i) (p:=fun k => force (Nat.add i k) P.guard)
    H (by omega)
  simpa only [Live.Radix.force_eq,Nat.add_eq,Nat.add_sub_of_le hj] using K

end Page
end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Concatenate adjacent certificates and add their integer upper bounds.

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

namespace Projection.Fast.Page

structure Paid (P : Page) (i j w : ℕ) : Prop where
  good : ∀ a, i≤a → a<j → P.guard a = true
  le : P.initialSum j ≤ P.initialSum i + w*P.scale

variable {P : Page} {i j k v w : ℕ}

theorem Paid.add (H : P.Paid i j v) (K : P.Paid j k w) :
    P.Paid i k (v+w) := by
  constructor
  · intro a ha e
    by_cases b : a<j
    · exact H.good a ha b
    exact K.good a (by omega) e
  have B := H.le
  have A := K.le
  rw [add_mul]
  omega

theorem check {n : ℕ} (H : P.fits i n = true)
    (K : P.amount i n * 2^196 ≤ w*P.scale) : P.Paid i (i+n) w := by
  refine ⟨good H,?_⟩
  rw [initialSum_add]
  exact Nat.add_le_add le_rfl K

theorem Paid.initial (H : P.Paid 0 k w) : P.initialSum k ≤ w*P.scale := by
  have E : P.initialSum 0 = 0 := by simp [initialSum]
  simpa only [E,zero_add] using H.le

end Projection.Fast.Page

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the split intervals back into the complete direct-pair projection.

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

namespace Projection.Fast
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def page (q U : ℕ) (M : Sheet) (T : Computed.Book) : Page where
  value k := force (k/8) fun x => force (k%8) fun y => cell q U M T x y
  guard k := force (k/8) fun x => force (k%8) fun y =>
    Nat.ble (product q U M T false x y + 1) radix
  scale := denominator q U

theorem page_total (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    (page q U M T).initialSum 64 + tri (owed q U) * 2^196 =
      quote q U M T * 2^196 := by
  have E := points (price q U M T) 8
  simp only [point] at E
  simp only [Page.initialSum,page,Live.Radix.force_eq,cell_eq,quote,add_mul]
  rw [←E] <;> rfl

theorem page_fits {M : Sheet} {T : Computed.Book} {w : ℕ}
    (H : (page q U M T).Paid 0 64 w) : Fits q U M T := by
  intro x hx y hy
  have K := H.good (8*x+y) (by omega) (by omega)
  simp only [page,Live.Radix.force_eq,product_eq,Nat.ble_eq,(index x y hy).1,
    (index x y hy).2] at K
  exact K

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Clear the denominator after all partial ceilings are paid.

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

namespace Projection.Fast
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

def surcharge (q U : ℕ) := tri (owed q U) * 2^196

theorem close {M : Sheet} {T : Computed.Book} {v w : ℕ} (hu : U=16 ∨ U=32)
    (H : (page q U M T).Paid 0 64 v)
    (K : v*denominator q U + surcharge q U ≤ w*denominator q U) :
    jointPrice q U M T * 2^196 ≤ w * (U*(64^q * Fixed.two)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<unit q by unfold unit; positivity)
  rw [←mul_assoc]
  have E := Nat.mul_le_mul_right (2^196) (quote_le hu (page_fits H))
  rw [←page_total] at E
  refine E.trans ((Nat.add_le_add H.initial le_rfl).trans ?_)
  simpa only [surcharge,page,denominator,mul_left_comm w (unit q)] using K

end Projection.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect both passive offsets after mixing the two residual populations.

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

namespace Projection.Reflect

def transpose (g : Signal) : Signal := fun i l r => g i r l
def exchange (g : First.Joined) : First.Joined := fun x l y r h => g y r x l h
def turn (g : Residue.Slots) : Residue.Slots := fun i j h => g j i h

theorem slab_eq (g : First.Joined) (x y : ℕ) :
    slab (exchange g) x y = transpose (slab g y x) := by
  funext i l r
  simp only [slab,exchange,transpose,show i-l-r=i-r-l by omega]

theorem draws_eq {l : Bool} {C D : ℕ} (a : (if l then C else D) = C)
    (g : Residue.Slots) (f : ℕ) :
    Mix.draws l C D (turn g) f = turn (Mix.draws l C D g f) := by
  induction f with
  | zero => rfl
  | succ f ih =>
    have step (v : Residue.Slots) :
        Mix.draws l C D v (f+1) = Mix.step l C D (Mix.draws l C D v f) := by
      rw [Mix.draws,Function.iterate_succ_apply',←Mix.draws]
    rw [step,step,ih]
    funext i j h
    simp only [turn,Mix.step_eq,a]
    omega

theorem sides (U : ℕ) (d : Fin 4) :
    (if lane d then color U d 2 else color U d 3) = color U d 2 := by
  fin_cases d <;> rfl

theorem fee_eq (U : ℕ) (d : Fin 4) (f : ℕ) (g : Signal) :
    fee (lane d) (color U d 2) (color U d 3) f (transpose g) =
      transpose (fee (lane d) (color U d 2) (color U d 3) f g) := by
  funext i a b
  have E : pull (transpose g) i a b = turn (pull g i b a) := rfl
  unfold fee
  rw [E,draws_eq (sides U d)]
  rfl

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Expand the repeated class in eight one-dimensional basis functions.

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

namespace Projection.Reflect

def basis (k : ℕ) : Signal := fun i _ _ => if k=i then 1 else 0

def meet (n x y k : ℕ) := same n x y (basis k)

theorem expand_one (n x y u : ℕ) (g : Signal) :
    (if mirror u = y then own n x u * g (pos u-y) 0 0 else 0) =
      ∑ k ∈ range 8, (if mirror u = y then
        own n x u * basis k (pos u-y) 0 0 else 0) * g k 0 0 := by
  by_cases a : mirror u = y
  · have h : pos u-y ∈ range 8 := by rw [mem_range,pos]; omega
    simp [a,basis,h]
  simp [a]

theorem same_eq (n x y : ℕ) (g : Signal) :
    same n x y g = ∑ k ∈ range 8, meet n x y k * g k 0 0 := by
  unfold meet same
  induction row 17 n x with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih]
    rw [expand_one n x y u g]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify the exact reflection law on the small repeated-profile table.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection.Reflect

def table (n : ℕ) :=
  (List.range (n+1)).all fun x => (List.range (n+1)).all fun y =>
    (List.range 8).all fun k =>
    Nat.beq (meet n x y k) (meet n y x k)

set_option maxRecDepth 30000 in
theorem table_ok (n : ℕ) (h : 0<n) (e : n≤7) : table n = true := by
  interval_cases n <;> decide +kernel

theorem same_turn {n x y : ℕ} (a : 0<n) (b : n≤7) (h : x≤n) (e : y≤n) (g : Signal) :
    same n x y (transpose g) = same n y x g := by
  have E := table_ok n a b
  simp only [table,List.all_eq_true,List.mem_range,Nat.beq_eq] at E
  rw [same_eq,same_eq]
  refine sum_congr rfl fun k hk => ?_
  rw [E x (by omega) y (by omega) k (mem_range.mp hk)]
  rfl

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Interchange the two independent active lists before weighting.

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

namespace Projection.Reflect

theorem commute (L R : List ℕ) (g : ℕ → ℕ → ℕ) :
    (L.map fun i => (R.map (g i)).sum).sum =
      (R.map fun j => (L.map fun i => g i j).sum).sum := by
  induction L with
  | nil => induction R <;> simp_all
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have A (f h : ℕ → ℕ) :
        (R.map f).sum + (R.map h).sum = (R.map fun i => f i + h i).sum := by
      clear ih
      induction R with
      | nil => simp
      | cons j r ih =>
        simp only [List.map_cons,List.sum_cons]
        omega
    exact A _ _

theorem pair_turn (d : Fin 4) (z n m x y : ℕ) (g : Signal) :
    pair d z n m x y (transpose g) = pair d z m n y x g := by
  simp only [pair,transpose,Fast.distribute]
  rw [commute _ _ (fun u v => single z n x u * (single z m y v *
    g (pos u+pos v) (First.otherHit d (mirror u)) (First.otherHit d (mirror v))))]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [add_comm (pos u),mul_left_comm]

theorem common_turn (d : Fin 4) (n m x y : ℕ) (g : Signal) :
    common d n m x y (transpose g) = common d m n y x g := by
  simp only [common,pair_turn]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect every supported map including disabled active counts.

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

namespace Projection.Reflect

theorem live_same (n m x y : ℕ) :
    live 0 n m x y = live 0 n m y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [live,allowed,Bool.and_eq_true,decide_eq_true_eq,if_true]
  omega

theorem live_side {d : Fin 4} (h : d≠0) (n m x y : ℕ) :
    live d n m x y = live d m n y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [live,allowed,Bool.and_eq_true,decide_eq_true_eq,if_neg h]
  omega

theorem profile_same (n m x y : ℕ) (g : Signal) :
    profile 0 n m x y (transpose g) = profile 0 n m y x g := by
  simp only [profile,if_true,←live_same n m x y]
  split
  next b =>
    simp only [live,allowed,Bool.and_eq_true,decide_eq_true_eq,if_true] at b
    exact same_turn b.1.1 b.1.2.1 b.2.1 b.2.2.1 g
  rfl

theorem profile_side {d : Fin 4} (h : d≠0) (n m x y : ℕ) (g : Signal) :
    profile d n m x y (transpose g) = profile d m n y x g := by
  simp only [profile,if_neg h,←live_side h n m x y]
  split
  · exact common_turn _ _ _ _ _ _
  rfl

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect the active split when both direct populations have equal size.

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

namespace Projection.Reflect

theorem flip_split (a n : ℕ) (g : Amount) :
    First.Parts.split a a n (fun i j => g j i) = First.Parts.split a a n g := by
  induction n generalizing g with
  | zero => rw [First.Parts.split_zero,First.Parts.split_zero]
  | succ n ih =>
    rw [First.Parts.split_step,First.Parts.split_step,
      ih (fun i j => g i (j+1)),ih (fun i j => g (i+1) j),add_comm]

theorem flip_fold (q : ℕ) (p : Pop) (e : p 1=p 0) (g : Three) :
    fold q p (fun n m f => g m n f) = fold q p g := by
  simp only [fold,e]
  apply congrArg (First.Parts.split 1 1 q)
  funext k f
  exact flip_split _ _ (fun n m => g n m f)

theorem equal_active (U : ℕ) {d : Fin 4} (h : d≠0) : color U d 1=color U d 0 := by
  simp only [color,if_neg h,Ridge.pair]
  split <;> rfl

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect a full joint fee across both the population and the path offsets.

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

namespace Projection.Reflect

def integrate (q U : ℕ) (d : Fin 4) (x y : ℕ) (g : ℕ → Signal) :=
  fold q (color U d) fun n m f => booster (n+m) * profile d n m x y (g f)

theorem integrate_flip (q U : ℕ) (d : Fin 4) (x y : ℕ) (g : ℕ → Signal) :
    integrate q U d x y (fun f => transpose (g f)) = integrate q U d y x g := by
  by_cases a : d=0
  · subst d
    simp only [integrate,profile_same]
  unfold integrate
  simp only [profile_side a]
  rw [←flip_fold q (color U d) (equal_active _ a)
    (fun n m f => booster (n+m) * profile d n m y x (g f))]
  refine fold_eq fun n m f _ => ?_
  rw [add_comm n m]

theorem actual_turn (q U : ℕ) (d : Fin 4) (g : First.Joined) (x y : ℕ) :
    actual q U d (exchange g) x y = actual q U d g y x := by
  change integrate q U d x y (fun f =>
    fee (lane d) (color U d 2) (color U d 3) f (slab (exchange g) x y)) =
    integrate q U d y x (fun f => fee (lane d) (color U d 2) (color U d 3) f (slab g y x))
  simp only [slab_eq,fee_eq]
  exact integrate_flip _ _ _ _ _ _

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. The mass bound and the rounding term are independent of direct-pair orientation.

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

namespace Projection.Reflect

def fixed (U : ℕ) (d : Fin 4) (f : ℕ) : Signal :=
  fun _ _ _ => (16*(color U d 2+color U d 3))^f

theorem atoms_eq (q U : ℕ) (d : Fin 4) (x y : ℕ) :
    atoms q U d false x y = integrate q U d x y (fixed U d) := by
  unfold atoms integrate
  refine fold_eq fun n m f _ => ?_
  rw [weight,volume_mass (profile_ok d n m x y)]
  have E := (profile_ok d n m x y).maps_right
    ((16*(color U d 2+color U d 3))^f) (fun _ _ _ => 1)
  simp only [one_mul] at E
  rw [←E]
  rfl

theorem atoms_turn (q U : ℕ) (d : Fin 4) (x y : ℕ) :
    atoms q U d false y x = atoms q U d false x y := by
  rw [atoms_eq,atoms_eq]
  exact integrate_flip q U d y x (fixed U d)

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect root tags and direct counts simultaneously.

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

namespace Projection.Reflect
open First.Parts (blend box)
open Invoice.Fast (Sheet)

theorem blend_flip (U : ℕ) (d : Fin 4) (g : Hue) :
    blend U d (fun s t => g t s) = blend U d g := by
  by_cases a : U=16
  · simp only [blend,if_pos a]
    split_ifs <;> omega
  simp only [blend,if_neg a]

theorem term_flip (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (x y : ℕ) :
    blend U d (fun s t => actual q U d (exchange (box q U M T t s)) x y) =
      term q U M T d y x := by
  simp only [term,actual_turn]
  exact blend_flip U d (fun s t => actual q U d (box q U M T s t) y x)

theorem dust_flip (q U : ℕ) (d : Fin 4) (x y : ℕ) :
    dust q U d y x = dust q U d x y := by
  rw [dust,dust,atoms_turn q U d x y]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Transpose the sparse correction while preserving its exact conditional value.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)

def correction (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) :=
  if 0 < x ∧ 0 < y ∧ x ≤ 3 ∧ y ≤ 3 ∧ x+y ≤ 5 ∧ x+y+i ≤ 18 then
    Tape.grid z W (i+1) (fun l r => Tape.cut q U M T t s y x i r l)
  else 0

theorem correction_eq (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) (e : i < W) :
    correction z W q U M T s t x y i = ∑ l ∈ range (i+1), ∑ r ∈ range (i+1),
      Tape.cut q U M T t s y x i r l * Tape.base z ^ (W-1-l + W*(W-1-r)) := by
  unfold correction
  split
  · apply Tape.grid_eq _ _ _ _ e
    intro l r h
    unfold Tape.cut
    split <;> omega
  · symm
    refine sum_eq_zero fun l _ => sum_eq_zero fun r _ => ?_
    have hc : Tape.cut q U M T t s y x i r l = 0 := by
      unfold Tape.cut Computed.depth
      split <;> omega
    rw [hc,zero_mul]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover the reversed terminal slice with the original profile product.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)

def slice (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) :=
  Nat.sub (Tape.tensor z W q U M s t x y i) (correction z W q U M T s t x y i)

theorem outer_eq (q U : ℕ) (M : Sheet) (s t : Bool) (x y i l r : ℕ) :
    Tape.outer q U M s t x y i l r = Tape.outer q U M t s y x i r l := by
  rw [Tape.outer,Tape.outer,Nat.mul_eq,Nat.mul_eq,mul_comm]

theorem slice_eq (z : Bool) (W q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool)
    (x y i : ℕ) (e : i < W) :
    slice z W q U M T s t x y i = ∑ l ∈ range (i+1), ∑ r ∈ range (i+1),
      Tape.raw q U M T t s y x i r l * Tape.base z ^ (W-1-l + W*(W-1-r)) := by
  rw [slice,Nat.sub_eq,Tape.tensor_eq _ _ _ _ _ _ _ _ _ _ e,
    correction_eq _ _ _ _ _ _ _ _ _ _ _ e]
  simp only [outer_eq q U M s t x y i,←Tape.raw_cut q U M T t s y x i,
    add_mul,sum_add_distrib,Nat.add_sub_cancel]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read the reversed endpoint sequence at the original stride.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def right (z : Bool) (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) :=
  force (q+1-x-y) fun W => Tape.scan z (Nat.mul W W) W (slice z W q U M T s t x y)

theorem right_eq (z : Bool) (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) :
    right z q U M T s t x y = packed z (q+1-x-y)
      (fun i l r => Tape.raw q U M T t s y x i r l) := by
  simp only [right,Live.Radix.force_eq,Nat.mul_eq,←sq,Tape.scan_eq,packed]
  refine sum_congr rfl fun i hi => ?_
  have e := mem_range.mp hi
  rw [slice_eq _ _ _ _ _ _ _ _ _ _ _ e,sum_mul]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_assoc,←pow_add,Tape.places _ _ _ _ e (Nat.le_of_lt_succ (mem_range.mp hl))
    (Nat.le_of_lt_succ (mem_range.mp hr))]
  cases z <;> simp [Tape.base,mark,word_eq,radix,offset,target,address]

theorem right_covers (q U : ℕ) (M : Sheet) (T : Computed.Book)
    (s t : Bool) (x y : ℕ) :
    Covers (q+1-x-y) (slab (exchange (First.Parts.box q U M T t s)) x y)
      (fun z => right z q U M T s t x y) := by
  refine covered (fun z => right_eq z _ _ _ _ _ _ _ _) ?_
  intro i l r h e
  rw [slab_eq]
  exact Tape.raw_eq q U M T t s y x i r l (by omega) (by omega)

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the two terminal slices before shifting the tape.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open Pair54.Flow (force)
open First.Parts (blend)

def backward (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (z : Bool) (x y : ℕ) :=
  blend U d (fun s t => right z q U M T s t x y)

theorem right_paid (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (x y : ℕ) :
    Paid (target (q+1-x-y)) (atoms q U d false x y * backward q U M T d false x y)
      (atoms q U d true x y * backward q U M T d true x y) (term q U M T d y x) := by
  have a := blend_ok U d
  rw [backward,backward,←a.maps_mul,←a.maps_mul,←term_flip q U M T d x y]
  exact a.paid fun s t => atoms_paid q U d _ (right_covers q U M T s t x y)

def linked (z : Bool) (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) :=
  force (q+1-x-y) fun W => Tape.scan z (Nat.mul W W) W fun i =>
    Nat.add (Tape.slab z W q U M T s t x y i) (slice z W q U M T s t x y i)

theorem linked_eq (z : Bool) (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) :
    linked z q U M T s t x y = Tape.tape z q U M T s t x y + right z q U M T s t x y := by
  simp only [linked,Tape.tape,right,Live.Radix.force_eq,Tape.scan_eq,
    Nat.add_eq,add_mul,sum_add_distrib]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Pair strictly off-diagonal entries while keeping the diagonal single.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open First.Parts (blend)

def combined (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (z : Bool) (x y : ℕ) :=
  if x < y then blend U d (fun s t => linked z q U M T s t x y)
  else bars q U M T d z x y

def joint (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (x y : ℕ) :=
  term q U M T d x y + (if x < y then term q U M T d y x else 0)

theorem combined_paid (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (x y : ℕ) :
    Paid (target (q+1-x-y)) (atoms q U d false x y * combined q U M T d false x y)
      (atoms q U d true x y * combined q U M T d true x y) (joint q U M T d x y) := by
  by_cases a : x<y
  · simp only [combined,if_pos a,linked_eq,(blend_ok U d).maps_add,joint,mul_add]
    exact plus (term_paid q U M T d x y) (right_paid q U M T d x y)
  simpa only [combined,if_neg a,joint,add_zero] using term_paid q U M T d x y

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Extract both orientations using one multiplication for each population.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def product (q U : ℕ) (M : Sheet) (T : Computed.Book) (z : Bool) (x y : ℕ) :=
  tri (fun d => force (Fast.entry q U d z x y) fun a =>
    First.Parts.unit a (combined q U M T d z x y))

def price (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  Nat.add (Live.End.field 896 (product q U M T true x y) (target (q+1-x-y)))
    ((if x < y then 2 else 1) *
      tri (fun d => Fast.entry q U d false x y * multiplicity U d))

theorem product_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) (z : Bool) (x y : ℕ) :
    product q U M T z x y = tri (fun d =>
      atoms q U d z x y * combined q U M T d z x y) := by
  simp only [product,Fast.entry_eq,Live.Radix.force_eq,First.Parts.unit_eq]

theorem paid (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ)
    (h : product q U M T false x y < radix) :
    tri (fun d => joint q U M T d x y) ≤ read (target (q+1-x-y)) (product q U M T true x y) := by
  simp only [product_eq] at h ⊢
  exact read_le (plus (plus (combined_paid q U M T 0 x y) (combined_paid q U M T 2 x y))
    (combined_paid q U M T 3 x y)) h

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Pay the same error once per ordered pair, using a common reflected product.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)

def combinedCost (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  tri (fun d => term q U M T d x y + dust q U d x y)

def double (g : ℕ → ℕ → ℕ) (x y : ℕ) :=
  (if x≤y then g x y else 0) + (if x<y then g y x else 0)

def charge (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  if x≤y then price q U M T x y else 0

def guard (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  if x≤y then Nat.ble (product q U M T false x y + 1) radix else true

theorem double_le (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ)
    (h : guard q U M T x y = true) :
    double (combinedCost q U M T) x y ≤ charge q U M T x y := by
  by_cases a : x≤y
  · rw [guard,if_pos a,Nat.ble_eq] at h
    have H := paid q U M T x y h
    simp only [double,combinedCost,charge,if_pos a,price,Nat.add_eq,Fast.field_eq,
      Fast.entry_eq,dust,tri,joint,atoms_turn q U _ x y] at H ⊢
    split_ifs at * <;> omega
  simp only [double,charge,if_neg a,if_neg (show ¬ x<y by omega),add_zero,le_refl]

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Account for the triangular sum of paired entries and the common rounding allowance.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

theorem double_sum (g : ℕ → ℕ → ℕ) :
    (∑ x ∈ range 8, ∑ y ∈ range 8, double g x y) =
      ∑ x ∈ range 8, ∑ y ∈ range 8, g x y := by
  have E := sum_comm (s:=range 8) (t:=range 8)
    (f:=fun x y => if x<y then g y x else 0)
  simp only [double,sum_add_distrib]
  rw [E,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> omega

theorem projected (hu : U=16 ∨ U=32) (q : ℕ) (M : Sheet) (T : Computed.Book) :
    unit q * jointPrice q U M T ≤
      (∑ x ∈ range 8, ∑ y ∈ range 8, double (combinedCost q U M T) x y) + tri (owed q U) := by
  rw [joint_eq hu,mul_add,mul_add,double_sum]
  refine (Nat.add_le_add (Nat.add_le_add (tinted_le q U M T 0) (tinted_le q U M T 2))
    (tinted_le q U M T 3)).trans ?_
  simp only [combinedCost,tri,sum_add_distrib]
  omega

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check all reflected digits with the interval ledger.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open Pair54.Flow (force)

def page (q U : ℕ) (M : Sheet) (T : Computed.Book) : Fast.Page where
  value k := force (k/8) fun x => force (k%8) fun y => charge q U M T x y
  guard k := force (k/8) fun x => force (k%8) fun y => guard q U M T x y
  scale := Fast.denominator q U

theorem page_total (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    (page q U M T).initialSum 64 =
      (∑ x ∈ range 8, ∑ y ∈ range 8, charge q U M T x y) * 2^196 := by
  have E := Fast.points (charge q U M T) 8
  simp only [Fast.point] at E
  simp only [Fast.Page.initialSum,page,Live.Radix.force_eq]
  rw [←E] <;> rfl

theorem page_guard {M : Sheet} {T : Computed.Book} {w : ℕ}
    (H : (page q U M T).Paid 0 64 w) :
    ∀ x < 8, ∀ y < 8, guard q U M T x y = true := by
  intro x hx y hy
  have K := H.good (8*x+y) (by omega) (by omega)
  simpa only [page,Live.Radix.force_eq,(Fast.index x y hy).1,(Fast.index x y hy).2] using K

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Lift all pointwise reflected checks to the exact joint-price sum.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

theorem covered_total (hu : U=16 ∨ U=32) {M : Sheet} {T : Computed.Book} {w : ℕ}
    (H : (page q U M T).Paid 0 64 w) :
    unit q * jointPrice q U M T * 2^196 ≤
      w*Fast.denominator q U + Fast.surcharge q U := by
  have E := sum_le_sum (s:=range 8) (fun x hx =>
    sum_le_sum (s:=range 8) (fun y hy => double_le q U M T x y
      (page_guard H x (mem_range.mp hx) y (mem_range.mp hy))))
  have K := Nat.mul_le_mul_right (2^196)
    ((projected hu q M T).trans (Nat.add_le_add E le_rfl))
  rw [add_mul,←page_total] at K
  exact K.trans (Nat.add_le_add H.initial le_rfl)

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Return the same price inequality with only the upper triangle evaluated.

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

namespace Projection.Reflect
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

theorem close {M : Sheet} {T : Computed.Book} {v w : ℕ} (hu : U=16 ∨ U=32)
    (H : (page q U M T).Paid 0 64 v)
    (K : v*Fast.denominator q U + Fast.surcharge q U ≤ w*Fast.denominator q U) :
    jointPrice q U M T * 2^196 ≤ w * (U*(64^q * Fixed.two)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<unit q by unfold unit; positivity)
  rw [←mul_assoc]
  exact (covered_total hu H).trans
    (by simpa only [Fast.denominator,mul_left_comm w (unit q)] using K)

end Projection.Reflect

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine the five independently checked opening prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet Card)

theorem sides_charge {q U V h f j : ℕ} {B H M : Sheet} {T : Computed.Book}
    (hu : Pair54.Lane.Route U) (hv : V=16 ∨ V=32) (rel : U=V ∨ U=64 ∧ V=32)
    (D : Ridge.Valid q B H) (Z : Sheet)
    (a : Ridge.wide q V H * 2^196 ≤ h * (V * (64^q * Fixed.two)))
    (b : Ridge.narrow q V B * 2^196 ≤ f * (V * (64^q * Fixed.two)))
    (c : jointPrice q V M T * 2^196 ≤ j * (V * (64^q * Fixed.two))) :
    sides U q (Board.amend q U Z M B T) * 2^196 ≤
      ((if U=64 then 2 else 1)*(h+f+j)) * (U * (64^q * Fixed.two)) := by
  have K : (basePrice q V B + jointPrice q V M T) * 2^196 ≤
      (h+f+j) * (V * (64^q * Fixed.two)) := by
    rw [Ridge.base_eq hv D,Nat.add_mul,Nat.add_mul,
      Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add a b) c
  rw [sides_eq hu]
  rcases rel with rfl|⟨rfl,rfl⟩
  · rw [if_neg (show U ≠ 64 by omega),one_mul]
    exact K
  · rw [base_scale,joint_scale,← Nat.mul_add, Nat.mul_assoc, if_pos rfl]
    refine (Nat.mul_le_mul_left 4 K).trans_eq ?_
    ring

theorem finish {q U V h f j i y w : ℕ} [NeZero U] {B H M Z S : Sheet} {T : Computed.Book}
    (hu : Pair54.Lane.Route U) (hv : V=16 ∨ V=32) (rel : U=V ∨ U=64 ∧ V=32)
    (E : Card.Earned q 6 Z) (A : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (R : Board.Valid q M B T) (D : Ridge.Valid q B H) (L : Rated.Plan.Signed q M S)
    (ai : Rated.Plan.subtotal U q S * 2^196 ≤ i * (U * (64^q * Fixed.two)))
    (ay : group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤
        y * (U * (64^q * Fixed.two)))
    (ah : Ridge.wide q V H * 2^196 ≤ h * (V * (64^q * Fixed.two)))
    (af : Ridge.narrow q V B * 2^196 ≤ f * (V * (64^q * Fixed.two)))
    (aj : jointPrice q V M T * 2^196 ≤ j * (V * (64^q * Fixed.two)))
    (budget : i+y+((if U=64 then 2 else 1)*(h+f+j)) ≤ w) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [Rated.Plan.subtotal_eq hu L Z T] at ai
  exact check hu (Board.paid hu (Rated.listed_ok E A J U) R) ai ay
    (sides_charge hu hv rel D Z ah af aj) budget

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
