import ShrincsGolfCandidate.Match.PairedOffset
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedClassRates
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Condition the opposite offset on the active same-residue total.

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
variable {d : Fin 4} {y : Spot}

theorem seen (a : Marks q) (v : Row q) (p : toward false y) (e : y≠0) :
    hits (active a) y v ≤ extra false a v := by
  apply total_mono
  intro i hi
  refine ⟨hi.1,?_⟩
  rw [hi.2]
  exact ⟨by simpa only [toward,near,Fin.val_zero,Nat.zero_mod,eq_comm] using p,e⟩

theorem marked (hy : y ∈ adjacent d) (a : Marks q) (v : Row q) :
    otherHit d (marks a y v 2) ≤ otherHit d (extra false a v) ∧
    otherHit d (marks a y v 2) + otherSide d (marks a y v 2) (marks a y v 3) =
      inner a v + extra false a v := by
  obtain ⟨p,h⟩ := adjacent_toward hy
  simp only [marks,listener_eq,Matrix.cons_val_two,Matrix.cons_val_three]
  refine ⟨?_,symmetry p d a v⟩
  by_cases b : d=2
  · rw [otherHit,otherHit,if_pos b,if_pos b]
    exact seen a v p (h (by simp [parallel,b]))
  rw [otherHit,otherHit,if_neg b,if_neg b]

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound the second moment after conditioning on opposite active counts.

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

def moment (N : Table) (c e x f i : ℕ) :=
  back (fun a b => N x a b ^ 2) c e i (f-i)

def cost (d : Fin 4) (N : Table) (c e x h y k : ℕ) :=
  Invoice.Fast.root (Computed.maxTo (moment N c e x (h+y+k)) (otherHit d k))

theorem offset_ok (hy : y ∈ adjacent d) (N : Table) (c e : ℕ) (a b : Marks q) (v w : Row q) :
    gathered false c e (fun i j => offsets d (readTable N) (marks a y v) (marks b y w) i j ^ 2) ≤
      Fixed.val Fixed.one (cost d N c e (inner a v) (extra false a v)
        (inner b w) (extra false b w)) ^ 2 := by
  obtain ⟨le,k⟩ := marked hy b w
  have E : extra false a v + inner b w + extra false b w - otherHit d (marks b y w 2) =
      extra false a v + otherSide d (marks b y w 2) (marks b y w 3) := by omega
  rw [cost,Invoice.Fast.root_eq,sq,Fixed.double]
  refine le_trans ?_ (Fixed.mono _ (Fixed.root_sq _))
  refine le_trans ?_ (Fixed.mono _ (Pocket.le_maxTo _ le))
  rw [moment,E]
  refine back_ok _ _ _ _ _ _ fun i j => ?_
  simp only [offsets,readTable,sq,Fixed.double]
  rw [marks,listener_eq]
  exact le_rfl

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply Cauchy after fixing both active sets.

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

variable {F G : Table}

theorem projected (h : relation d a b) (hd : 1 < d)
    (H : separate false U s t q 2 (readTable F) (readTable G))
    (hy : y ∈ adjacent d) (v w : Row q) :
    umean (Row q) (post U s t a b y v w) ≤
      Fixed.val Fixed.two
      (cost d F (total (localC a b)) (total (localD a b))
        (inner a v) (extra false a v) (inner b w) (extra false b w) *
       cost d G (total (localC b a)) (total (localD b a))
        (inner b w) (extra false b w) (inner a v) (extra false a v)) := by
  let f := offsets d (readTable F) (marks a y v) (marks b y w)
  let g := offsets d (readTable G) (marks b y w) (marks a y v)
  rw [←Fixed.double]
  refine le_trans ?_ (beside (r:=false) (x:=0) (y:=y) (f:=f) (g:=g)
    (local_disjoint a b) (local_disjoint b a) (Fixed.nn _ _) (Fixed.nn _ _)
    (offset_ok hy _ _ _ a b v w) (offset_ok hy _ _ _ b a w v))
  refine umean_mono fun z => ?_
  have E := later h 0 0 y.val (fun i => (deal a b v (translate y q w) z i).1.val)
  rw [adjacent_ok hd hy] at E
  obtain ⟨R,S⟩ := exposed h hd (readTable F) (readTable G) y v w z
  exact (H _ _ E).trans_eq (congrArg₂ (· * ·) R S)

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the active ticket means on both sides of the conditional bound.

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

variable {F G : Table}

def pairs (d : Fin 4) (F G : Table) (n m c e : ℕ) :=
  unitPrice 16 false n 0 fun i j => unitPrice 16 false m 0 fun x k =>
    cost d F c e i j x k * cost d G (if d=2 then c else e) (if d=2 then e else c) x k i j

theorem unit_eq (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :
    unitPrice U s x b g = unitPrice 16 false x b g := rfl

theorem pairs_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 2 (readTable F) (readTable G))
    (hy : y ∈ adjacent d) :
    grant false U s t a b False y ≤ Fixed.val meetDen (pairs d F G
      (population a 0) (population b 0) (total (localC a b)) (total (localD a b))) := by
  obtain ⟨hc,he⟩ := thirds h hd hdv
  rw [grant_deal h hd,pairs,←ha]
  refine le_trans ?_ (unitPrice_ok U s a _ _)
  refine umean_mono fun v => ?_
  rw [ha,←hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unitPrice_ok U t b _ _)
    (ticket_nn _ _ _ _ _ _))
  rw [←umean_mul_left]
  refine umean_mono fun w => ?_
  rw [←mul_assoc]
  have E := projected h hd H hy v w
  rw [hc,he] at E
  exact mul_le_mul_of_nonneg_left E
    (mul_nonneg (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _))

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Replace the former high-load fee by the smaller of two valid bounds.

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

def levy (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  Fixed.crop (rankDen*rankDen) (pairs d F F n m c e)

theorem levy_ok {F : Table} (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 2 (readTable F) (readTable F)) :
    ∑ y ∈ adjacent d, grant false U s t a b False y ≤
      Fixed.val Fixed.two ((if d=2 then 3 else 4) * levy d F
        (population a 0) (population b 0) (total (localC a b)) (total (localD a b))) := by
  refine le_trans (sum_le_sum fun y hy => pairs_ok h hd hdv ha hb H hy) ?_
  rw [sum_const,nsmul_eq_mul,adjacent_size,meetDen,←Nat.mul_assoc]
  rw [←Fixed.scale]
  exact mul_le_mul_of_nonneg_left (Fixed.rounded (by decide : 0<rankDen*rankDen) _ _) (by positivity)

def previous (q : ℕ) (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  legs q 16 false false F F n m (c + (if d=2 then m else 0))
    ((if d=2 then c else e) + (if d=2 then n else 0))

def gap (q : ℕ) (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then 0 else
    (if d=2 then 3 else 4) * (previous q d F n m c e - levy d F n m c e)

theorem subtract {a b k : ℕ} {f : ℚ} (h : f ≤ Fixed.val Fixed.two (k*a))
    (e : f ≤ Fixed.val Fixed.two (k*b)) :
    f + Fixed.val Fixed.two (k*(a-b)) ≤ Fixed.val Fixed.two (k*a) := by
  by_cases z : b≤a
  · refine (add_le_add e (le_refl _)).trans_eq ?_
    rw [←Fixed.add,←Nat.left_distrib,Nat.add_sub_of_le z]
  rw [Nat.sub_eq_zero_of_le (by omega : a≤b),mul_zero,Fixed.zero,add_zero]
  exact h

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover the conditional improvement on the high-count adjacent terms.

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

theorem low_ok {F : Table} {g : Joined}
    (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 2 (readTable F) (readTable F)) (J : covers q U s t g) :
    (∑ y ∈ adjacent d, grant false U s t a b False y) +
      Fixed.val Fixed.two (gap q d F (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) ≤
      Fixed.val Fixed.two (zoneLow q U s t d F F g (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) := by
  have K := zoneLow_ok h hd hdv ha hb H J
  rw [gap]
  split
  · rw [Fixed.zero,add_zero]; exact K
  next e =>
    split
    · rw [Fixed.zero,add_zero]; exact K
    next k =>
      rw [zoneLow,if_neg e,if_neg k,Parts.legs_eq] at K ⊢
      exact subtract K (levy_ok h hd hdv ha hb H)

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Carry the credit through the flat active counts.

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

theorem side_le {W : Prices} {F : Table} (V : Paid q U W) (N : ∀ s, W.near s=F) (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (s t : Bool) :
    sidePart d U s t a b + Fixed.val Fixed.two
      (gap q d F (total (active a)) (total (active b)) (total (localC a b)) (total (localD a b))) ≤ Fixed.val Fixed.two
      (fee q U W s t d (total (active a)) (total (active b))
        (total (localC a b)) (total (localD a b))) := by
  have E : relation d (flat a) (flat b) := by
    have e := flat_relation h
    rw [promote,if_neg hd.not_ge] at e
    exact e
  have C : localC (flat a) (flat b) = localC a b := by
    funext i
    apply propext
    unfold localC residual low flat promote
    split_ifs <;> omega
  have D : localD (flat a) (flat b) = localD a b := by
    funext i
    apply propext
    unfold localD residual outside flat promote
    split_ifs <;> omega
  have T := V.near s t
  rw [N,N] at T
  have K := add_le_add
    (low_ok E hd (flat_divided hdv) (flat_zero a) (flat_zero b) T (V.joint s t))
    (zonePrice_ok E hd (flat_divided hdv) (flat_zero a) (flat_zero b) (V.far s t) (V.inc s) (V.inc t))
  rw [flat_size,flat_size,C,D,←Fixed.add,←active_size,←active_size] at K
  rw [fee,N,N,sidePart,add_right_comm]
  exact le_trans (add_le_add (add_le_add
    (sum_le_sum fun y _ => grant_flat U s t a b False y (by simp)) (le_refl _))
    (sum_le_sum fun y _ => grant_flat U s t a b False y (by simp))) K

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bind the offsets to the original root classes.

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

variable {W : Prices} {F : Table}

def credit2 (q : ℕ) (F : Table) (x b c n m e : ℕ) :=
  gap q 2 F (x+b) (n+m) (c-(n+m)) (q-x-b-c)

def credit3 (q : ℕ) (F : Table) (x b c n m e : ℕ) :=
  gap q 3 F (x+b) (n+m) c e

theorem lower_ok (V : Paid q U W) (N : ∀ s, W.near s=F) (s t : Bool) (h : relation 2 a b) :
    heads U s t a b False + Fixed.val Fixed.two
      (credit2 q F (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) ≤ Fixed.val Fixed.two
      (lower q U W s t (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) := by
  obtain ⟨C,D⟩ := sizes h (by decide)
  rw [if_pos rfl,active_size] at C
  rw [if_neg (by decide : (2:Fin 4)≠3),Nat.sub_zero] at D
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have J := meetPrice_ok (V.shared s t) h
  have K := side_le V N h (by decide)
    (fun _ e => ((by decide : (2:Fin 4) ≠ 3) e).elim) s t
  rw [active_size,active_size,C,D] at K
  rw [C,D,meetDen,←mul_assoc] at J
  rw [heads_2,lower,credit2,add_assoc]
  rw [show q-population a 0-population a 1-population a 2 = population a 3 by omega,Fixed.add]
  exact add_le_add (J.trans (Fixed.rounded (by decide : 0 < rankDen*rankDen) _ _)) K

theorem upper_ok (V : Paid q U W) (N : ∀ s, W.near s=F) (s t : Bool) (h : relation 3 a b) (hdv : divided 3 a b) :
    heads U s t a b False + Fixed.val Fixed.two
      (credit3 q F (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) ≤ Fixed.val Fixed.two
      (upper q U W s t (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) := by
  have C := (sizes h (by decide)).1
  have D := (sizes (flip h) (by decide)).1
  have L := (thirds h (by decide) hdv).1
  simp only [if_neg (by decide : (3:Fin 4) ≠ 2),Nat.sub_zero] at C D L
  have K := side_le V N h (by decide) hdv s t
  rw [active_size,active_size,C,←L,D] at K
  rw [heads_3]
  exact K

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Validate the credit for each canonical row.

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

def bonus (q : ℕ) (F : Table) : Root.Model := fun d _ _ =>
  if d=2 then credit2 q F else if d=3 then credit3 q F else fun _ _ _ _ _ _ => 0

theorem pointwise [NeZero U] {W : Prices} {F : Table}
    (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F)
    (e : Root.valid U d s t) (v : Fin q → Fin 64) :
    let a := beginAt (0 : Fin U) v
    let b := beginAt (rootAt U d) v
    heads U s t a b (d=0) + Fixed.val Fixed.two
      (Root.fetch (bonus q F d s t) (population a) (population b)) ≤ Fixed.val Fixed.two
      (Root.fetch (model q U W d s t) (population a) (population b)) := by
  dsimp only
  obtain ⟨H,D⟩ := canonical_pair hu d e.1 v
  by_cases k : d=2
  · subst d
    rw [show ((2:Fin 4)=0) = False by decide]
    exact lower_ok V N _ _ H
  by_cases l : d=3
  · subst d
    rw [show ((3:Fin 4)=0) = False by decide]
    exact upper_ok V N _ _ H D
  rw [Root.fetch,bonus,if_neg k,if_neg l,Fixed.zero,add_zero]
  exact First.pointwise hu V e v

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Accumulate the original and improved estimates on the same row law.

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

variable [NeZero U] {W : Prices} {F : Table}

theorem run_eq (hu : Pair54.Lane.Route U) (d : Fin 4) (e : d≠1 ∨ U=64) (s t : Bool)
    (q : ℕ) (M : Root.Model) :
    (umean (Fin q → Fin 64) fun v =>
      Fixed.val Fixed.two (Root.fetch (M d s t)
        (population (beginAt (0:Fin U) v)) (population (beginAt (rootAt U d) v)))) =
        Fixed.val (64^q*Fixed.two) (Root.run U q M d s t) := by
  let f (p u : Pop) := Fixed.val Fixed.two (Root.fetch (M d s t) p u)
  have E := Root.seed_eq hu (0:Fin U) (rootAt U d) d (rootAt_dist hu d e) f q 0 0
  simp only [zero_add] at E
  exact E.trans (Root.accumulation _ _ _ _ _ _)

theorem canonical_bound (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F)
    (e : Root.valid U d s t) :
    canonical U q d s t + Fixed.val (64^q*Fixed.two) (Root.run U q (bonus q F) d s t) ≤
      Fixed.val (64^q*Fixed.two) (Root.run U q (model q U W) d s t) := by
  rw [←run_eq hu d e.1,←run_eq hu d e.1,canonical,←umean_add]
  exact umean_mono (pointwise hu V N e)

def rebate (q U : ℕ) (F : Table) := Root.collect U (Root.run U q (bonus q F))

theorem certificate (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) :
    products U q + Fixed.val (U*(64^q*Fixed.two)) (rebate q U F) ≤
      Fixed.val (U*(64^q*Fixed.two)) (gross q U W) := by
  rw [canonical_eq hu,gross,rebate,←Root.collected hu,←Root.collected hu,byRoot,byRoot,byRoot,
      ←umean_add]
  refine umean_mono fun x => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have e := Root.admissible hu x y
  rw [norm_root]
  exact canonical_bound hu V N ⟨e.1,fun k => congrArg (First.tagAt U) (e.2 k)⟩

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Deduct a lower bound for the recovered amount in a complete gross comparison.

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

open Invoice.Fast (Card Sheet)
open First.Parts (sides group meeting gross_eq)
open Rated (listed)
variable {M B Z S : Sheet} {T : Computed.Book} [NeZero U]

theorem complete {W : Prices} {F : Table} (hu : Pair54.Lane.Route U) (V : Paid q U W)
    (N : ∀ s, W.near s=F) {w : ℕ}
    (h : gross q U W * 2^196 ≤ w * (U*(64^q*Fixed.two)) + rebate q U F * 2^196) :
    products U q ≤ (w:ℚ)/2^196 := by
  apply le_of_add_le_add_right
  refine (certificate hu V N).trans ?_
  have hU := NeZero.pos U
  have K := Fixed.two_pos
  have hp : (0:ℚ)<((U*(64^q*Fixed.two):ℕ):ℚ) := by positivity
  unfold Fixed.val
  rw [←sub_le_iff_le_add,←sub_div]
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℚ)<2^196),sub_mul,sub_le_iff_le_add]
  exact_mod_cast h

theorem check (hu : Pair54.Lane.Route U)
    (E : Card.Earned q 6 Z) (V : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (H : Board.Valid q M B T) (A : Rated.Plan.Signed q M S)
    {w x y z v : ℕ}
    (i : Rated.Plan.subtotal U q S * 2^196 ≤ x * (U*(64^q*Fixed.two)))
    (j : group U q 2 (meeting U (listed q U Z M T) q) * 2^196 ≤ y * (U*(64^q*Fixed.two)))
    (k : sides U q (Board.amend q U Z M B T) * 2^196 ≤ z * (U*(64^q*Fixed.two)))
    (l : v * (U*(64^q*Fixed.two)) ≤ rebate q U (Board.rate q B U false) * 2^196)
    (h : x+y+z ≤ w+v) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [Rated.Plan.subtotal_eq hu A Z T] at i
  apply complete hu (Board.paid hu (Rated.listed_ok E V J U) H)
    (F:=Board.rate q B U false) (fun _ => rfl)
  rw [gross_eq hu,add_mul,add_mul]
  refine (Nat.add_le_add (Nat.add_le_add i j) k).trans ?_
  rw [←add_mul,←add_mul]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul]
  exact Nat.add_le_add_left l _

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the distinct root classes for owner count sixteen.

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

open First.Parts (quad single2 single3)

def regained (q : ℕ) (F : Table) :=
  112*Parts.quad (First.Parts.parallel 16) q (gap q 2 F) +
  128*Parts.quad (First.Parts.separate 16) q (gap q 3 F)

theorem regained_le (q : ℕ) (F : Table) : regained q F ≤ rebate q 16 F := by
  let R := Root.run 16 q (bonus q F)
  have a (s t : Bool) : R 2 s t = Parts.quad (First.Parts.parallel 16) q (gap q 2 F) :=
    single2 16 q (gap q 2 F)
  have b (s t : Bool) : R 3 s t = Parts.quad (First.Parts.separate 16) q (gap q 3 F) :=
    single3 16 q (gap q 3 F)
  change regained q F ≤ Root.collect16 R
  rw [regained,Root.collect16]
  simp only [a,b]
  omega

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Share conditional moments and skip zero ticket probabilities.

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

open Pair54.Flow (force)
open First.Parts (unit unit_eq)
open Rounded (area)

def activeCost (n : ℕ) (g : Amount) :=
  area n fun x h => force x fun i => force h fun j =>
    Parts.unit (rankCost 16 false false 1 n 0 i j) (g i j)

theorem activeCost_eq (n : ℕ) (g : Amount) : activeCost n g = unitPrice 16 false n 0 g := by
  simp only [activeCost,Live.Radix.force_eq,Parts.unit_eq,unitPrice,Nat.add_zero]

def prepaid (N : Table) (c e x f i : ℕ) :=
  force i fun b => force (Nat.sub f b) fun j => back (fun a z => N x a z ^ 2) c e b j

def charge (d : Fin 4) (N : Table) (c e x h y k : ℕ) :=
  force x fun a => force (Nat.add (Nat.add h y) k) fun f =>
    force (otherHit d k) fun j =>
      force (Computed.maxTo (prepaid N c e a f) j) Invoice.Fast.root

theorem charge_eq (d : Fin 4) (N : Table) (c e x h y k : ℕ) :
    charge d N c e x h y k = cost d N c e x h y k := rfl

end Margin

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Subtract only the credit proved for this load and population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet Card)

theorem finish_rebate {q U V h f j i y w v : ℕ} [NeZero U] {B H M Z S : Sheet} {T : Computed.Book}
    (hu : Pair54.Lane.Route U) (hv : V=16 ∨ V=32) (rel : U=V ∨ U=64 ∧ V=32)
    (E : Card.Earned q 6 Z) (A : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (R : Board.Valid q M B T) (D : Ridge.Valid q B H) (L : Rated.Plan.Signed q M S)
    (ai : Rated.Plan.subtotal U q S * 2^196 ≤ i * (U * (64^q * Fixed.two)))
    (ay : group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤
        y * (U * (64^q * Fixed.two)))
    (ah : Ridge.wide q V H * 2^196 ≤ h * (V * (64^q * Fixed.two)))
    (af : Ridge.narrow q V B * 2^196 ≤ f * (V * (64^q * Fixed.two)))
    (aj : jointPrice q V M T * 2^196 ≤ j * (V * (64^q * Fixed.two)))
    (credit : v * (U * (64^q * Fixed.two)) ≤
        Margin.rebate q U (Board.rate q B U false) * 2^196)
    (budget : i+y+((if U=64 then 2 else 1)*(h+f+j)) ≤ w+v) :
    products U q ≤ (w:ℚ)/2^196 := by
  exact Margin.check hu E A J R L ai ay (sides_charge hu hv rel D Z ah af aj) credit budget

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
