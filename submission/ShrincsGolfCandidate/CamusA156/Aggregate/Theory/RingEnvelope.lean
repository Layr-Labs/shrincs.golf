import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_7bbd2524688565f9
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4

/-- Every history either has a repair or is still waiting for the first one. -/
noncomputable def Split (x : Cell Rat) := x .f = x .nh + x .anyRepair
noncomputable def Divided (x : Table Rat) := ∀ b t i, Split (x b t i)

theorem split_zero : Split zero := (Rat.zero_add 0).symm

theorem split_merge {x y : Cell Rat} (a : Split x) (b : Split y) : Split (merge x y) := by
  unfold Split at *
  simp only [merge,a,b]
  grind

theorem split_gather {ι : Type} {xs : List ι} {f : ι → Cell Rat} (h : ∀ i, Split (f i)) :
    Split (gather xs f) := by
  induction xs with
  | nil => exact split_zero
  | cons i is ih => exact split_merge (h i) ih

theorem columns0 (w t d b : Rat) (x : Cell Rat) :
    columns w t d b x 0 = cell (w*x .f) (w*x .nh) (w*x .anyRepair) (w*x .mixed) (w*x .deep)
           (t*x .compact) (t*x .clean) (b*x .f) := rfl

theorem columns1 (w t d b : Rat) (x : Cell Rat) :
    columns w t d b x 1 = cell (w*x .f) 0 (w*x .f) (w*(x .mixed+x .deep)) 0
           (t*(x .compact+x .clean)) 0 (b*x .f) := rfl

theorem columns2 (w t d b : Rat) (x : Cell Rat) :
    columns w t d b x 2 = cell (w*x .f) 0 (w*x .f) (w*x .anyRepair) (d*x .nh) 0 0 (b*x .f) := rfl

theorem columns3 (w t d b : Rat) (x : Cell Rat) (k : Nat) :
    columns w t d b x (k+3) = cell (w*x .f) 0 (w*x .f) (w*x .f) 0 0 0 (b*x .f) := rfl

theorem split_line {x : Cell Rat} (h : Split x) (w t d b : Rat) (k : Nat) :
    Split (columns w t d b x k) := by
  unfold Split at *
  match k with
  | 0 | 1 | 2 | _ + 3 => simp only [columns0,columns1,columns2,columns3,cell,h,Rat.mul_add,Rat.zero_add]

theorem split_initial : Divided initial := by
  intro b t i
  unfold initial
  split
  · exact (Rat.add_zero 1).symm
  · exact split_zero

theorem split_step {x : Table Rat} (h : Divided x) (c : Catalog) (u q j : Nat) :
    Divided (step c u q x j) := by
  intro b t i
  unfold step
  apply split_merge
  · unfold high
    split
    · exact (Rat.zero_add _).symm
    · exact split_zero
  · unfold ordinary
    apply split_gather
    intro t'
    apply split_gather
    intro r
    unfold bill
    apply split_gather
    intro f
    split
    · exact split_line (h _ _ _) _ _ _ _ _
    · exact split_zero

theorem split_run (c : Catalog) (u q : Nat) : Divided (run c u q) := by
  have fold (js : List Nat) {x : Table Rat} (h : Divided x) :
      Divided (js.foldl (step c u q) x) := by
    induction js generalizing x with
    | nil => exact h
    | cons j js ih => exact ih (split_step h c u q j)
  exact fold dates split_initial
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.Window
open AggregateDual (all all_add all_left all_pick all_eq)

/-- First is used only by the last forward step. Mixed and deep have
identical continuations and hence share a price. -/
inductive Slot
  | fresh | repaired | broad | compact | clean | first
abbrev Price := Slot → Rat
abbrev Field := Bool → Tag → Nat → Price

noncomputable def prices (u p m c l b : Rat) : Price
  | .fresh => u
  | .repaired => p
  | .broad => m
  | .compact => c
  | .clean => l
  | .first => b

noncomputable def Price.eval (d : Price) (x : Cell Rat) :=
  d .fresh * x .nh + d .repaired * x .anyRepair +
    d .broad * (x .mixed + x .deep) +
    d .compact * x .compact + d .clean * x .clean + d .first * x .first

noncomputable def Price.start (d : Price) := d .fresh + d .clean
noncomputable def Price.restart (d : Price) := d .repaired + d .broad + d .first
noncomputable def Price.blank : Price := fun _ => 0
noncomputable def Price.sum {A : Type} (xs : List A) (f : A → Price) : Price :=
  fun k => collect xs fun i => f i k
noncomputable def Price.plus (c d : Price) : Price := fun k => c k + d k
noncomputable def Price.scale (k : Rat) (c : Price) : Price := fun i => k * c i

noncomputable def plus (D E : Field) : Field := fun b t n => (D b t n).plus (E b t n)
noncomputable def scale (k : Rat) (D : Field) : Field := fun b t n => (D b t n).scale k
noncomputable def value (q : Nat) (D : Field) (x : Table Rat) :=
  all q fun b t n => (D b t n).eval (x b t n)

variable {A : Type}
theorem Price.eval_add (d c : Price) (x : Cell Rat) :
    (d.plus c).eval x = d.eval x + c.eval x := by
  unfold eval Price.plus
  grind
theorem Price.eval_scale (k : Rat) (c : Price) (x : Cell Rat) :
    (c.scale k).eval x = k * c.eval x := by
  simp only [eval,Price.scale]
  grind
theorem Price.eval_blank (x : Cell Rat) : blank.eval x = 0 := by
  simp only [eval,blank]
  grind
theorem Price.eval_zero (d : Price) : d.eval zero = 0 := by
  simp only [Price.eval,zero]
  grind
theorem Price.eval_merge (d : Price) (x y : Cell Rat) :
    d.eval (merge x y) = d.eval x + d.eval y := by
  simp only [eval,merge]
  grind
theorem Price.eval_sum (xs : List A) (f : A → Price) (x : Cell Rat) :
    (Price.sum xs f).eval x = collect xs (fun i => (f i).eval x) := by
  induction xs with
  | nil => exact eval_blank x
  | cons i is ih =>
    change ((f i).plus (Price.sum is f)).eval x = (f i).eval x + collect is (fun j => (f j).eval x)
    rw [eval_add,ih]

theorem Price.eval_gather (d : Price) (xs : List A) (f : A → Cell Rat) :
    d.eval (gather xs f) = collect xs (fun i => d.eval (f i)) := by
  induction xs with
  | nil => exact eval_zero _
  | cons i is ih =>
    change d.eval (merge (f i) (gather is f)) = d.eval (f i) + collect is (fun j => d.eval (f j))
    rw [eval_merge,ih]

theorem value_add (q : Nat) (D E : Field) (x : Table Rat) :
    value q (plus D E) x = value q D x + value q E x := by
  simp only [value,plus,Price.eval_add,all_add]
theorem value_scale (q : Nat) (k : Rat) (D : Field) (x : Table Rat) :
    value q (scale k D) x = k * value q D x := by
  simp only [value,scale,Price.eval_scale,all_left]
theorem value_merge (q : Nat) (D : Field) (x y : Table Rat) :
    value q D (fun b t n => merge (x b t n) (y b t n)) = value q D x + value q D y := by
  simp only [value,Price.eval_merge,all_add]

theorem value_initial (q : Nat) (D : Field) :
    value q D initial = (D false [0,0,0,0] 0).start := by
  refine Eq.trans (all_eq (g:=fun b t n => if b = false then if t = [0,0,0,0] then
    if n = 0 then (D b t n).start else 0 else 0 else 0) ?_) ?_
  · intro b t _ n _
    unfold initial
    by_cases h : b = false ∧ t = [0,0,0,0] ∧ n = 0
    · rw [if_pos h,if_pos h.1,if_pos h.2.1,if_pos h.2.2]
      let d := D b t n
      change d.eval seed = d.start
      simp only [Price.eval,seed,cell,Price.start]
      grind
    · rw [if_neg h,Price.eval_zero]
      split <;> first | rfl | skip
      split <;> first | rfl | skip
      split <;> first | rfl | grind
  · exact all_pick q false [0,0,0,0] 0 (by decide +kernel) (Nat.zero_le _)
      (fun b t n => (D b t n).start)

/-- Transpose the four column operators. All the coefficients are positive
or zero. No ordering between the ordinary and deep fees is required. -/
noncomputable def pull (w t a b : Rat) (d : Price) : Nat → Price
  | 0 => prices (w*d .fresh + b*d .first) (w*d .repaired + b*d .first)
      (w*d .broad) (t*d .compact) (t*d .clean) 0
  | 1 => prices (w*d .repaired + b*d .first) (w*d .repaired + b*d .first)
      (w*d .broad) (t*d .compact) (t*d .compact) 0
  | 2 => prices (w*d .repaired + a*d .broad + b*d .first)
      (w*(d .repaired+d .broad) + b*d .first) 0 0 0 0
  | _ => prices (w*(d .repaired+d .broad) + b*d .first)
      (w*(d .repaired+d .broad) + b*d .first) 0 0 0 0

theorem pull_eval (w t a b : Rat) (d : Price) (k : Nat) (x : Cell Rat) (hx : Split x) :
    (pull w t a b d k).eval x = d.eval (columns w t a b x k) := by
  unfold Split at hx
  match k with
  | 0 | 1 | 2 | _ + 3 =>
    simp only [Price.eval,pull,prices,columns0,columns1,columns2,columns3,cell,hx]
    grind

noncomputable def pullLine (j q : Nat) (s : Basis) (t : Tag) (r : Profile) (f : Line) (d : Price) : Price :=
  let a := dot (released s q t r f) (s.coeff q r)
  let w := a * amount Q192 f.amount
  pull w (w * invTilt (pinDegree r f)) (a * amount Q192 f.deep)
    (firstWeight j r.first w) d f.role

theorem pullLine_eval (j q : Nat) (s : Basis) (t : Tag) (r : Profile) (f : Line)
    (d : Price) (x : Cell Rat) (hx : Split x) :
    (pullLine j q s t r f d).eval x = d.eval (price j q s t r f x) :=
  pull_eval _ _ _ _ _ _ _ hx
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4

open AggregateDual (accept acc_limit use_iff all all_swap all_pick all_eq eq_sum
  sum_filter sum_swap sum_if zero_sum select_sum supported step_supported)

noncomputable def takeRow (w : Kind) (j q : Nat) (D : Field) (r : Profile) (t : Tag) :=
  if accept j q r then Price.sum (fees j q t r) fun f =>
    pullLine j q (basis w) t r f (D r.inc (target t r.k f.key) r.n)
  else Price.blank

noncomputable def ordinaryBack (w : Kind) (j q : Nat) (rs : List Profile) (D : Field) : Field :=
  fun b t n => Price.sum rs fun r =>
    if b = r.debt then if n = r.i then takeRow w j q D r t else Price.blank else Price.blank

noncomputable def outBill (w : Kind) (j q : Nat) (x : Table Rat) (D : Field)
    (r : Profile) (t : Tag) (b : Bool) (d : Tag) (n : Nat) :=
  if useRow j q b n r then (D b d n).eval (bill w j q t d r x) else 0

theorem select_bill (w : Kind) (j q : Nat) (x : Table Rat) (D : Field)
    (r : Profile) (t : Tag) (ht : t ∈ tags) (hdiv : Divided x) :
    all q (outBill w j q x D r t) = (takeRow w j q D r t).eval (x r.debt t r.i) := by
  by_cases h : accept j q r
  · let act := fun (f : Line) (b : Bool) (d : Tag) (n : Nat) =>
      (D b d n).eval (price j q (basis w) t r f (x r.debt t r.i))
    let one := fun (b : Bool) (d : Tag) (n : Nat) (f : Line) =>
      if b = r.inc then if d = target t r.k f.key then if n = r.n then act f b d n else 0
        else 0 else 0
    have eq : all q (outBill w j q x D r t) =
        all q (fun b d n => collect (fees j q t r) (one b d n)) := by
      apply all_eq
      intro b d _ n _
      unfold outBill
      simp only [use_iff]
      by_cases k : b = r.inc ∧ n = r.n
      · rw [if_pos ⟨h,k⟩]
        unfold bill
        rw [Price.eval_gather]
        apply eq_sum
        intro f _
        unfold one act
        rw [if_pos k.1, if_pos k.2]
        by_cases kd : target t r.k f.key = d
        · rw [if_pos kd, if_pos kd.symm]
        · rw [if_neg kd, if_neg (Ne.symm kd),Price.eval_zero]
      · rw [if_neg (fun e => k e.2)]
        refine Eq.symm (Eq.trans (eq_sum (g:=fun _ => 0) ?_) (zero_sum _))
        intro f _
        unfold one
        split <;> first | rfl | skip
        split <;> first | rfl | skip
        split <;> first | rfl | grind
    rw [eq,all_swap,takeRow,if_pos h,Price.eval_sum]
    apply eq_sum
    intro f _
    have dest := mem_tags_iff.mpr (target_valid (mem_tags_iff.mp ht) r.k f.key)
    exact (all_pick q r.inc _ r.n dest (acc_limit h) (act f)).trans (pullLine_eval _ _ _ _ _ _ _ _ (hdiv _ _ _)).symm
  · have z : all q (outBill w j q x D r t) = all q (fun _ _ _ => 0) := by
      apply all_eq
      intro b d _ n _
      unfold outBill
      simp only [use_iff]
      rw [if_neg (fun e => h e.1)]
    rw [z,takeRow,if_neg h,Price.eval_blank]
    simp only [all,zero_sum]

theorem forward (w : Kind) (j q : Nat) (rs : List Profile) (x : Table Rat) (D : Field) (hdiv : Divided x) :
    value q D (ordinary w j q rs x) =
      collect tags fun t => collect rs fun r => (takeRow w j q D r t).eval (x r.debt t r.i) := by
  unfold value ordinary
  simp only [Price.eval_gather,sum_filter]
  rw [all_swap]
  apply eq_sum
  intro t ht
  rw [all_swap]
  apply eq_sum
  intro r _
  exact select_bill w j q x D r t ht hdiv

theorem backward (w : Kind) (j q : Nat) (rs : List Profile) (x : Table Rat) (D : Field)
    (hx : supported q x) :
    value q (ordinaryBack w j q rs D) x =
      collect tags fun t => collect rs fun r => (takeRow w j q D r t).eval (x r.debt t r.i) := by
  unfold value ordinaryBack
  simp only [Price.eval_sum]
  rw [all_swap,sum_swap tags rs]
  apply eq_sum
  intro r _
  unfold all
  rw [sum_swap _ tags]
  apply eq_sum
  intro t _
  have one (b : Bool) (n : Nat) :
      (if b = r.debt then if n = r.i then takeRow w j q D r t else Price.blank else
        Price.blank).eval (x b t n) =
        if b = r.debt then if n = r.i then (takeRow w j q D r t).eval (x b t n) else 0 else 0 := by
    split <;> first | exact Price.eval_blank _ | skip
    split <;> first | rfl | exact Price.eval_blank _
  simp only [one,sum_if]
  have hmem : r.debt ∈ [false,true] := by cases r.debt <;> decide
  rw [select_sum _ (by decide) r.debt hmem]
  by_cases hi : r.i ≤ q
  · exact select_sum _ List.nodup_range _ (List.mem_range.mpr (Nat.lt_succ_of_le hi)) _
  · rw [hx _ _ _ (by omega : q < r.i),Price.eval_zero]
    refine Eq.trans (eq_sum (g:=fun _ => 0) ?_) (zero_sum _)
    intro n hn
    have : n < q+1 := List.mem_range.mp hn
    rw [if_neg (by omega : n ≠ r.i)]

theorem ordinary_exact (w : Kind) (j q : Nat) (rs : List Profile) (x : Table Rat) (D : Field)
    (hx : supported q x) (hdiv : Divided x) :
    value q D (ordinary w j q rs x) = value q (ordinaryBack w j q rs D) x :=
  (forward w j q rs x D hdiv).trans (backward w j q rs x D hx).symm
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.Window

open AggregateDual (active all sum_swap sum_left sum_right zero_sum eq_sum select_sum tags_nd supported step_supported)

noncomputable def reset (j q : Nat) (D : Field) (n : Nat) : Rat :=
  let free := D false [] n
  let debt := D true [] n
  free.restart +
    (if j = 0 then 0 else amount Q192 (prior j q) * debt.restart)

noncomputable def highBack (w : Kind) (j q : Nat) (D : Field) : Field :=
  fun b _ i =>
    if b then Price.blank else
    let p := collect (active q) fun n => overflow w q n i * reset j q D n
    prices p p 0 0 0 0

theorem eval_high (d : Price) (z : Rat) :
    d.eval (highCell z) = z*d.restart := by
  simp only [Price.eval,Price.restart,highCell,cell]
  grind

theorem only_empty (w : Kind) (j q : Nat) (D : Field) (x : Table Rat)
    (b : Bool) (n : Nat) (_hn : n ≤ q) :
    collect tags (fun t => (D b t n).eval (high w j q x b t n)) =
      (D b [] n).eval (high w j q x b [] n) := by
  refine Eq.trans ?_ (select_sum tags tags_nd [] (by decide +kernel)
    (fun t => (D b t n).eval (high w j q x b t n)))
  apply eq_sum
  intro t _
  by_cases ht : t = []
  · rw [if_pos ht]
  unfold high
  rw [if_neg ht,if_neg (fun h => ht h.1),Price.eval_zero]

theorem two_charges (w : Kind) (j q : Nat) (D : Field) (x : Table Rat)
    (n : Nat) (hn : n ≤ q) :
    collect [false,true] (fun b =>
      collect tags (fun t => (D b t n).eval (high w j q x b t n))) =
    overflowPay w q n x * reset j q D n := by
  simp only [only_empty w j q D x _ n hn]
  change (D false [] n).eval (high w j q x false [] n) +
    ((D true [] n).eval (high w j q x true [] n) + 0) = _
  unfold high
  by_cases hj : j = 0
  · simp only [hj,hn,ne_eq,not_true_eq_false,false_or,Bool.true_eq_false,
      and_true,and_false,if_true,if_false,Bool.false_eq_true,Price.eval_zero,eval_high,reset,Rat.add_zero]
  simp only [hj,hn,ne_eq,not_false_eq_true,true_or,and_true,Bool.false_eq_true,if_true,if_false,
    eval_high,reset,Rat.add_zero]
  grind

theorem high_forward (w : Kind) (j q : Nat) (D : Field) (x : Table Rat) :
    value q D (high w j q x) =
    collect (active q) fun n => overflowPay w q n x * reset j q D n := by
  unfold value all
  simp only [sum_swap tags (active q)]
  rw [sum_swap _ (active q)]
  apply eq_sum
  intro n hn
  exact two_charges w j q D x n (Nat.le_of_lt_succ (List.mem_range.mp hn))

theorem high_backward (w : Kind) (j q : Nat) (D : Field) (x : Table Rat) (hdiv : Divided x) :
    value q (highBack w j q D) x =
    collect (active q) fun n => overflowPay w q n x * reset j q D n := by
  let cost := fun t i => (highBack w j q D false t i).eval (x false t i)
  have act (t : Tag) (i : Nat) :
      cost t i = collect (active q) (fun n =>
        x false t i .f * overflow w q n i * reset j q D n) := by
    have eval (p : Rat) : (prices p p 0 0 0 0).eval (x false t i) = x false t i .f * p := by
      have split := hdiv false t i
      unfold Split at split
      simp only [Price.eval,prices,split]
      grind
    change (prices _ _ _ _ _ _).eval _ = _
    rw [eval,← sum_left]
    exact eq_sum fun n _ => (Rat.mul_assoc ..).symm
  unfold value all
  change collect tags (fun t => collect (active q) (fun i => cost t i)) +
    (collect tags (fun t => collect (active q) (fun i => Price.blank.eval (x true t i))) + 0) = _
  simp only [act,Price.eval_blank,zero_sum,Rat.add_zero]
  rw [sum_swap tags (active q)]
  simp only [sum_swap tags (active q),sum_right]
  rw [sum_swap (active q) (active q)]
  simp only [sum_right]
  rfl

theorem high_exact (w : Kind) (j q : Nat) (x : Table Rat) (D : Field) (hdiv : Divided x) :
    value q D (high w j q x) = value q (highBack w j q D) x :=
  (high_forward w j q D x).trans (high_backward w j q D x hdiv).symm

noncomputable def back (c : Catalog) (u q j : Nat) (D : Field) : Field :=
  let w := kind u j
  plus (highBack w j q D) (ordinaryBack w j q (c w) D)

theorem back_exact (c : Catalog) (u q j : Nat) (D : Field) (x : Table Rat)
    (hx : supported q x) (hdiv : Divided x) : value q D (step c u q x j) = value q (back c u q j D) x := by
  unfold step back
  rw [value_merge,value_add,ordinary_exact _ _ _ _ _ D hx hdiv,high_exact _ _ _ _ _ hdiv]

theorem sweep_exact (c : Catalog) (u q : Nat) (js : List Nat) (D : Field)
    (x : Table Rat) (hx : supported q x) (hdiv : Divided x) :
    value q D (js.foldl (step c u q) x) = value q (js.foldr (back c u q) D) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons,List.foldr_cons,ih _ (step_supported q c u j x) (split_step hdiv _ _ _ _),
      back_exact _ _ _ _ _ _ hx hdiv]
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4

open AggregateDual (cap all sum_flatmap active eq_sum cut sum_map sum_add sum_right zero_sum)

noncomputable def rootPrice (u q : Nat) (c : RootFee) (s : Start) : Price :=
  let r := quoteAt c u q s
  let a := collect (List.range 6) fun i => amount (massDen u q) (paths u q s * r.left i)
  let b := collect (List.range 6) fun i => amount (massDen u q) (paths u q s * surcharge r i)
  prices a a (directWeight u q c s) (compactWeight u q c s) 0 b

noncomputable def terminal (u q : Nat) (c : RootFee) : Field := fun b t n =>
  if b then Price.blank else
  if n ≤ cap t q then rootPrice u q c ⟨n,t⟩ else Price.blank

theorem root_eval (u q : Nat) (c : RootFee) (s : Start) (y : Cell Rat) (hy : Split y) :
    (rootPrice u q c s).eval y = directWeight u q c s * (y .mixed + y .deep) +
      compactWeight u q c s * y .compact + chargeMiss u q s (quoteAt c u q s) y := by
  unfold chargeMiss
  simp only [rootPrice,prices,Price.eval,sum_add,sum_right]
  unfold Split at hy
  grind

theorem terminal_exact (u q : Nat) (c : RootFee) (x : Table Rat) (hd : Divided x) :
    value q (terminal u q c) x = (broad u q c x + compact u q c x) + roots u q c x := by
  let v := fun s : Start => (rootPrice u q c s).eval (x false s.tag s.n)
  have split : collect (starts q) v = (broad u q c x + compact u q c x) + roots u q c x := by
    unfold broad compact roots
    have at_s (s : Start) := root_eval u q c s _ (hd false s.tag s.n)
    simp only [v,at_s,sum_add]
  rw [← split,starts,sum_flatmap]
  unfold value all
  change collect tags (fun t => collect (active q)
      (fun i => (terminal u q c false t i).eval (x false t i))) +
    (collect tags (fun t => collect (active q)
      (fun i => Price.blank.eval (x true t i))) + 0) = _
  simp only [Price.eval_blank,zero_sum,Rat.add_zero,sum_map]
  apply eq_sum
  intro t _
  change _ = collect (active (cap t q)) (fun n => v ⟨n,t⟩)
  rw [← cut (q:=q) (m:=cap t q) (by unfold cap; split <;> omega)]
  apply eq_sum
  intro i _
  unfold terminal
  by_cases h : i ≤ cap t q
  · simp only [Bool.false_eq_true,if_false,if_pos h,v]
  simp only [Bool.false_eq_true,if_false,if_neg h,Price.eval_blank]

theorem total_le (u q : Nat) (c : RootFee) (x : Table Rat) (hd : Divided x) :
    total u q c x ≤ value q (terminal u q c) x := by
  unfold total
  rw [terminal_exact _ _ _ _ hd,Rat.add_le_add_right,Rat.min_def]
  split
  · assumption
  · exact Rat.le_refl
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.C4 A156.Sampling A156.Tail A156.Accepted
open A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4
open AggregateKernel AggregateShift
open AggregateDual (common before tailBill mult common_prefix mult_nn gather_charge before_supported initial_supported)

noncomputable def entry (c : Catalog) (p : RootFee) (t : Tier) (u : Owner) (q : Nat) : Field :=
  let k := max 5 q
  scale (mult t u q) (back c (width u) k 0 (terminal (width u) k p))

abbrev Series := Nat → Field

noncomputable def mix (c : Catalog) (p : RootFee) (t : Tier) : Series := fun q =>
  plus (plus (entry c p t .u16 q) (entry c p t .u32 q)) (entry c p t .u64 q)

noncomputable def propagate (c : Catalog) (j : Nat) (E : Series) : Series := fun q =>
  back c 32 (max 5 q) j (E q)

noncomputable def readout (t : Tier) (E : Series) : Rat :=
  sumRange (fun q => (E q false [0,0,0,0] 0).start) 80 + tailBill t

noncomputable def estimate (c : Catalog) (p : RootFee) (t : Tier) : Rat :=
  readout t (common.foldr (propagate c) (mix c p t))

theorem entry_le (c : Catalog) (p : RootFee) (t : Tier) (u : Owner) (q : Nat) :
    mult t u q * A156.RowsClosed.Calendar8.law c p u (max 5 q) ≤ value (max 5 q) (entry c p t u q) (before c (max 5 q)) := by
  have hb : Divided (before c (max 5 q)) := by
    have p (js : List Nat) {x : Table Rat} (h : Divided x) :
        Divided (js.foldl (step c 32 (max 5 q)) x) := by
      induction js generalizing x with
      | nil => exact h
      | cons j js ih => exact ih (split_step h _ _ _ _)
    exact p common split_initial
  unfold A156.RowsClosed.Calendar8.law entry
  rw [value_scale,← back_exact _ _ _ _ _ _ (before_supported c _) hb,← common_prefix]
  exact Rat.mul_le_mul_of_nonneg_left (total_le _ _ _ _ (split_run _ _ _)) (mult_nn ..)

theorem shared_read (c : Catalog) (q : Nat) (E : Series) :
    (common.foldr (propagate c) E q false [0,0,0,0] 0).start =
      value (max 5 q) (E q) (before c (max 5 q)) := by
  have at_q (js : List Nat) :
      js.foldr (propagate c) E q = js.foldr (back c 32 (max 5 q)) (E q) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldr_cons,propagate,ih]
  unfold before
  rw [sweep_exact _ _ _ _ _ _ (initial_supported _) split_initial,value_initial,at_q]

theorem estimate_leads (c : Catalog) (p : RootFee) (t : Tier) :
    charge t (padded (A156.RowsClosed.Calendar8.law c p)) ≤ estimate c p t := by
  rw [gather_charge,estimate,readout,Rat.add_le_add_right]
  apply sumRange_le
  intro q _
  rw [shared_read,mix,value_add,value_add]
  have a := entry_le c p t .u16 q
  have b := entry_le c p t .u32 q
  have d := entry_le c p t .u64 q
  grind
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1

open AggregateDual (mono_sum active accept acc_limit common)

noncomputable def Price.Above (d e : Price) : Prop :=
  ∀ i, d i ≤ e i

noncomputable def Above (q : Nat) (D E : Field) : Prop :=
  ∀ b t, t ∈ tags → ∀ i, i ≤ q → (D b t i).Above (E b t i)

noncomputable def Major (D E : Series) : Prop := ∀ q, q < 80 → Above (max 5 q) (D q) (E q)

theorem Price.Above.refl (a : Price) : Above a a := fun _ => Rat.le_refl

theorem Price.Above.trans {a b c : Price} (h : Above a b) (k : Above b c) : Above a c :=
  fun i => Rat.le_trans (h i) (k i)

theorem Price.Above.plus {a b c d : Price} (h : Above a b) (k : Above c d) :
    Above (a.plus c) (b.plus d) :=
  fun i => rat_add_le_add_ws (h i) (k i)

theorem Price.Above.scale {a b : Price} {w : Rat} (h : Above a b) (hw : 0 ≤ w) :
    Above (a.scale w) (b.scale w) :=
  fun i => Rat.mul_le_mul_of_nonneg_left (h i) hw

theorem Price.Above.sum {A : Type} {xs : List A} {f g : A → Price}
    (h : ∀ i ∈ xs, Above (f i) (g i)) : Above (Price.sum xs f) (Price.sum xs g) :=
  fun k => mono_sum (fun i hi => h i hi k)

theorem Price.Above.start {d e : Price} (h : d.Above e) : d.start ≤ e.start :=
  rat_add_le_add_ws (h .fresh) (h .clean)
theorem Price.Above.restart {d e : Price} (h : d.Above e) : d.restart ≤ e.restart :=
  rat_add_le_add_ws (rat_add_le_add_ws (h .repaired) (h .broad)) (h .first)

theorem pull_le {d e : Price} (h : d.Above e) {w t a b : Rat}
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Nat) :
    (pull w t a b d k).Above (pull w t a b e k) := by
  have f := Rat.mul_le_mul_of_nonneg_left (h .first) hb
  have fresh := rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_left (h .fresh) hw) f
  have repaired := Rat.mul_le_mul_of_nonneg_left (h .repaired) hw
  have paid := rat_add_le_add_ws repaired f
  have broad := Rat.mul_le_mul_of_nonneg_left (h .broad) hw
  have deep := rat_add_le_add_ws (rat_add_le_add_ws repaired
    (Rat.mul_le_mul_of_nonneg_left (h .broad) ha)) f
  have mixed := rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add_ws (h .repaired) (h .broad)) hw) f
  have pin := Rat.mul_le_mul_of_nonneg_left (h .compact) ht
  have clean := Rat.mul_le_mul_of_nonneg_left (h .clean) ht
  intro i
  match k with
  | 0 =>
    cases i
    · exact fresh
    · exact paid
    · exact broad
    · exact pin
    · exact clean
    · exact Rat.le_refl
  | 1 =>
    cases i
    · exact paid
    · exact paid
    · exact broad
    · exact pin
    · exact pin
    · exact Rat.le_refl
  | 2 =>
    cases i
    · exact deep
    · exact mixed
    all_goals exact Rat.le_refl
  | _ + 3 =>
    cases i
    · exact mixed
    · exact mixed
    all_goals exact Rat.le_refl

theorem pull_mono {d e : Price} (h : d.Above e) (j q : Nat) (w : Kind)
    (t : Tag) (r : Profile) (f : Line) :
    (pullLine j q (basis w) t r f d).Above (pullLine j q (basis w) t r f e) := by
  have hz : 0 < (released (basis w) q t r f).den := release_pos ..
  have hb := dot_bound hz (Basis.coeff_pos (basis_good w) q r)
  have hw := hb.mul (factor_bound f.amount)
  exact pull_le h hw.nonneg (hw.mul (inv_bound _)).nonneg
    (hb.mul (factor_bound _)).nonneg (first_bound hw _ _).nonneg _

theorem ordinary_mono {q : Nat} {D E : Field} (h : Above q D E) (w : Kind) (j : Nat)
    (rs : List Profile) : Above q (ordinaryBack w j q rs D) (ordinaryBack w j q rs E) := by
  intro b t ht i _
  apply Price.Above.sum
  intro r _
  by_cases hb : b = r.debt
  · simp only [if_pos hb]
    by_cases hi : i = r.i
    · simp only [if_pos hi,takeRow]
      by_cases hu : accept j q r
      · simp only [if_pos hu]
        apply Price.Above.sum
        intro f _
        apply pull_mono
        exact h _ _ (mem_tags_iff.mpr (target_valid (mem_tags_iff.mp ht) _ _)) _ (acc_limit hu)
      rw [if_neg hu,if_neg hu]
      exact .refl _
    rw [if_neg hi,if_neg hi]
    exact .refl _
  rw [if_neg hb,if_neg hb]
  exact .refl _

theorem reset_mono {q : Nat} {D E : Field} (h : Above q D E) (j n : Nat) (hn : n ≤ q) :
    reset j q D n ≤ reset j q E n := by
  have here (b : Bool) := h b [] (by decide +kernel) n hn
  unfold reset
  apply rat_add_le_add_ws (here false).restart
  split
  · exact Rat.le_refl
  exact Rat.mul_le_mul_of_nonneg_left ((here true).restart)
    (factor_bound _).nonneg

theorem high_mono {q : Nat} {D E : Field} (h : Above q D E) (w : Kind) (j : Nat) :
    Above q (highBack w j q D) (highBack w j q E) := by
  intro b t _ i _
  cases b with
  | true => exact .refl _
  | false =>
    have hx : collect (active q) (fun n => overflow w q n i * reset j q D n) ≤
        collect (active q) (fun n => overflow w q n i * reset j q E n) :=
      mono_sum fun n hn => Rat.mul_le_mul_of_nonneg_left
        (reset_mono h j n (Nat.le_of_lt_succ (List.mem_range.mp hn)))
        (overflow_bound w q n i).nonneg
    intro k
    cases k <;> first | exact hx | exact Rat.le_refl

theorem back_mono {q : Nat} {D E : Field} (h : Above q D E) (c : Catalog) (u j : Nat) :
    Above q (back c u q j D) (back c u q j E) :=
  fun b t ht i hi => (high_mono h _ j b t ht i hi).plus (ordinary_mono h _ j _ b t ht i hi)

theorem Major.refl (E : Series) : Major E E := fun _ _ _ _ _ _ _ => .refl _
theorem Major.trans {D E F : Series} (h : Major D E) (k : Major E F) : Major D F :=
  fun q hq b t ht i hi => (h q hq b t ht i hi).trans (k q hq b t ht i hi)

theorem Major.push {D E : Series} (h : Major D E) (c : Catalog) (j : Nat) :
    Major (propagate c j D) (propagate c j E) :=
  fun q hq => back_mono (h q hq) c 32 j

theorem Major.total {D E : Series} (h : Major D E) (t : Tier) :
    readout t D ≤ readout t E := by
  rw [readout,readout,Rat.add_le_add_right]
  exact sumRange_le fun q hq => (h q hq false [0,0,0,0] (by decide +kernel) 0 (Nat.zero_le _)).start

/-- Only one scalar readout is needed. Each bound on the state may pool
successor tags and use a common majorant for any number of coefficients. -/
theorem envelope {c : Catalog} {p : RootFee} {t : Tier} (E : Nat → Series)
    (h₀ : Major (mix c p t) (E 0))
    (h : ∀ j ∈ common, Major (propagate c j (E (j-3))) (E j)) :
    AggregateKernel.charge t (AggregateShift.padded (A156.RowsClosed.Calendar8.law c p)) ≤
      readout t (E 36) := by
  have aux (k : Nat) (hk : k ≤ 12) :
      Major (((List.range k).reverse.map (fun i => 3*(i+1))).foldr (propagate c) (mix c p t))
        (E (3*k)) := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.map_cons,List.foldr_cons]
      have hm : 3*(k+1) ∈ common := by
        unfold common
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      exact ((ih (by omega)).push _ _).trans
        (by simpa only [show 3*(k+1)-3 = 3*k by omega] using h _ hm)
  exact Rat.le_trans (estimate_leads c p t) ((aux 12 (Nat.le_refl _)).total t)
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.C4 A156.RowsClosed.Calendar8 A156.C4Gates
open A156.RowsClosed.RootCharge

open AggregateDual (common)
theorem single (t : Tier) (h : estimate Word.verified rootFee t ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks t.massFloor t.alloc :=
  AggregateCalendar.finish t (Rat.le_trans (estimate_leads ..) h)

theorem sufficient (t : Tier) (E : Nat → Series)
    (start : Major (mix Word.verified rootFee t) (E 0))
    (advance : ∀ j ∈ common, Major (propagate Word.verified j (E (j-3))) (E j))
    (finish : readout t (E 36) ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks t.massFloor t.alloc :=
  AggregateCalendar.finish t (Rat.le_trans (envelope E start advance) finish)
end AggregateRing
end

end ShrincsGolfCandidate.M_06c729b1d916a1af
