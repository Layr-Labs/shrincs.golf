import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules
import ShrincsGolfCandidate.Match.PairedClassRates
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Control visits to a different residue by the remaining active population.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

theorem apart_counts (p : ¬toward false y) (a : Marks q) (v : Row q) :
    inner a v + extra false a v + (hits (active a) y v + side false (active a) y v)
      ≤ total (active a) := by
  have E : ¬near false 0 y := by simpa only [toward,near,Fin.val_zero,Nat.zero_mod] using p
  rw [inner,extra,side_plus,side_plus,lowHits,lowHits]
  rw [←total_split _ _ (by intro i h k; exact near_absent E _ h.2 k.2)]
  exact total_mono fun _ h => h.elim And.left And.left

def spare (n x h : ℕ) := n-x-h

theorem marked (p : ¬toward false y) (d : Fin 4) (a : Marks q) (v : Row q) :
    let r := spare (total (active a)) (inner a v) (extra false a v)
    otherHit d (marks a y v 2) ≤ otherHit d r ∧
    otherHit d (marks a y v 2) + otherSide d (marks a y v 2) (marks a y v 3) ≤ r := by
  have E := apart_counts p a v
  have K : marks a y v 2 = hits (active a) y v ∧ marks a y v 3 = side false (active a) y v := by
    rw [marks,listener_eq]
    exact ⟨rfl,rfl⟩
  simp only [K.1,K.2,otherHit,otherSide,spare]
  split <;> omega

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound the opposite residual shifts using monotonicity.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Pair54.Flow (force)

def moment (N : Table) (c e x f i : ℕ) :=
  force i fun b => force (Nat.sub f b) (back (N x) c e b)

def cost (d : Fin 4) (N : Table) (c e x h r : ℕ) :=
  force x fun a => force r fun k => force (Nat.add h k) fun f =>
    Computed.maxTo (moment N c e a f) (otherHit d k)

theorem offset_ok (p : ¬toward false y) {N : Table} (H : monotone (readTable N))
    (c e : ℕ) (a b : Marks q) (v w : Row q) :
    gathered false c e (offsets d (readTable N) (marks a y v) (marks b y w)) ≤
      Fixed.val Fixed.one (cost d N c e (inner a v) (extra false a v)
        (spare (total (active b)) (inner b w) (extra false b w))) := by
  obtain ⟨le,k⟩ := marked p d b w
  simp only [cost,Live.Radix.force_eq,Nat.add_eq]
  refine le_trans ?_ (Fixed.mono _ (Pocket.le_maxTo _ le))
  simp only [moment,Live.Radix.force_eq,Nat.sub_eq]
  refine back_ok _ _ _ _ _ _ fun i j => ?_
  rw [offsets]
  have E : marks a y v 0 = inner a v ∧ marks a y v 1 = extra false a v := by
    rw [marks,listener_eq]
    exact ⟨rfl,rfl⟩
  rw [E.1,E.2]
  exact H _ _ _ _ _ le_rfl (by omega)

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Condition the different-residue products on both active rows.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

variable {F G : Table}

theorem projected (h : relation d a b) (hd : 1 < d)
    (H : separate false U s t q 3 (readTable F) (readTable G))
    (hf : monotone (readTable F)) (hg : monotone (readTable G))
    {y : Spot} (p : ¬toward false y) (v w : Row q) :
    umean (Row q) (post U s t a b y v w) ≤
      Fixed.val Fixed.two
      (cost d F (total (localC a b)) (total (localD a b)) (inner a v) (extra false a v)
        (spare (total (active b)) (inner b w) (extra false b w)) *
       cost d G (total (localC b a)) (total (localD b a)) (inner b w) (extra false b w)
        (spare (total (active a)) (inner a v) (extra false a v))) := by
  let f := offsets d (readTable F) (marks a y v) (marks b y w)
  let g := offsets d (readTable G) (marks b y w) (marks a y v)
  have e : ¬near false 0 y := by simpa only [toward,near,Fin.val_zero,Nat.zero_mod] using p
  have K := apart e (local_disjoint a b) (local_disjoint b a)
    (show increasing f from monotone_offsets hf _ _ _)
    (show increasing g from monotone_offsets hg _ _ _)
  rw [←Fixed.double]
  refine le_trans ?_ (K.trans (mul_le_mul (offset_ok p hf _ _ a b v w) (offset_ok p hg _ _ b a w v)
    (back_nn (fun _ _ => Fixed.nn _ _) _ _) (Fixed.nn _ _)))
  refine umean_mono fun z => ?_
  have Y : y ≠ 0 := by intro E; apply p; simp [toward,E]
  have E := after h Y false (deal a b v (translate y q w) z)
  rw [meets,if_neg p] at E
  obtain ⟨R,S⟩ := exposed h hd (readTable F) (readTable G) y v w z
  exact (H _ _ E).trans_eq (congrArg₂ (· * ·) R S)

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Take both active rank means with the residual shift.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

variable {F G : Table}

def pairs (d : Fin 4) (F G : Table) (n m c e : ℕ) :=
  unitPrice 16 false n 0 fun i j => unitPrice 16 false m 0 fun x k =>
    cost d F c e i j (spare m x k) *
    cost d G (if d=2 then c else e) (if d=2 then e else c) x k (spare n i j)

theorem unit_eq (U : ℕ) (s : Bool) (x b : ℕ) (g : Amount) :
    unitPrice U s x b g = unitPrice 16 false x b g := rfl

theorem pairs_ok (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 3 (readTable F) (readTable G))
    (hf : monotone (readTable F)) (hg : monotone (readTable G))
    (p : ¬toward false y) :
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
  have E := projected h hd H hf hg p v w
  rw [hc,he,active_size,active_size,ha,hb,add_zero,add_zero] at E
  exact mul_le_mul_of_nonneg_left E
    (mul_nonneg (ticket_nn _ _ _ _ _ _) (ticket_nn _ _ _ _ _ _))

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the twelve different-residue terms with common bounds.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

def levy (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  Fixed.crop (rankDen*rankDen) (pairs d F F n m c e)

theorem levy_ok {F : Table} (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 3 (readTable F) (readTable F)) (hf : monotone (readTable F)) :
    ∑ y ∈ zone false false, grant false U s t a b False y ≤
      Fixed.val Fixed.two (12 * levy d F
        (population a 0) (population b 0) (total (localC a b)) (total (localD a b))) := by
  refine le_trans (sum_le_sum fun y hy => pairs_ok h hd hdv ha hb H hf hf ((zone_high false y).mp hy)) ?_
  rw [sum_const,nsmul_eq_mul,←Rounded.size_eq,meetDen,←Nat.mul_assoc]
  rw [←Fixed.scale]
  exact mul_le_mul_of_nonneg_left (Fixed.rounded (by decide : 0<rankDen*rankDen) _ _) (by positivity)

def previous (q : ℕ) (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  legs q 16 false false F F n m (c + (if d=2 then m else 0))
    ((if d=2 then c else e) + (if d=2 then n else 0))

def gap (q : ℕ) (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then 0 else
    12 * (previous q d F n m c e - levy d F n m c e)

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Account for the improvement on different-residue active rows.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

theorem apart_ok {F : Table}
    (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (ha : population a 1=0) (hb : population b 1=0)
    (H : separate false U s t q 3 (readTable F) (readTable F)) (hf : monotone (readTable F)) :
    (∑ y ∈ zone false false, grant false U s t a b False y) +
      Fixed.val Fixed.two (gap q d F (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) ≤
      Fixed.val Fixed.two (zonePrice q U s t d F F (population a 0) (population b 0)
        (total (localC a b)) (total (localD a b))) := by
  have K := zonePrice_ok h hd hdv ha hb H hf hf
  rw [gap]
  split
  · rw [Fixed.zero,add_zero]; exact K
  next e =>
    split
    · rw [Fixed.zero,add_zero]; exact K
    next k =>
      rw [zonePrice,if_neg e,if_neg k,Parts.legs_eq] at K ⊢
      exact Margin.subtract K (levy_ok h hd hdv ha hb H hf)

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine the adjacent and different-residue savings before averaging.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

theorem side_le {W : Prices} {F G : Table} (V : Paid q U W) (N : ∀ s, W.near s=F)
    (P : ∀ s, W.far s=G) (h : relation d a b) (hd : 1 < d) (hdv : divided d a b)
    (s t : Bool) :
    sidePart d U s t a b + Fixed.val Fixed.two
      (Margin.gap q d F (total (active a)) (total (active b)) (total (localC a b)) (total (localD a b))) +
      Fixed.val Fixed.two (gap q d G (total (active a)) (total (active b)) (total (localC a b)) (total (localD a b))) ≤ Fixed.val Fixed.two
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
  have Z := V.far s t
  have Y := V.inc s
  rw [P,P] at Z
  rw [P] at Y
  have K := add_le_add
    (Margin.low_ok E hd (flat_divided hdv) (flat_zero a) (flat_zero b) T (V.joint s t))
    (apart_ok E hd (flat_divided hdv) (flat_zero a) (flat_zero b) Z Y)
  rw [flat_size,flat_size,C,D,←Fixed.add,←active_size,←active_size] at K
  rw [fee,N,N,P,P,sidePart,add_right_comm (∑ y ∈ adjacent d, grant false U s t a b False y),add_assoc]
  exact le_trans (add_le_add (add_le_add
    (sum_le_sum fun y _ => grant_flat U s t a b False y (by simp)) (le_refl _))
    (add_le_add (sum_le_sum fun y _ => grant_flat U s t a b False y (by simp)) (le_refl _))) K

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine both credits for each root class.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

variable {W : Prices} {F G : Table}

def credit2 (q : ℕ) (F : Table) (x b c n m e : ℕ) :=
  gap q 2 F (x+b) (n+m) (c-(n+m)) (q-x-b-c)

def credit3 (q : ℕ) (F : Table) (x b c n m e : ℕ) :=
  gap q 3 F (x+b) (n+m) c e

theorem lower_ok (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) (s t : Bool) (h : relation 2 a b) :
    heads U s t a b False + Fixed.val Fixed.two
      (Margin.credit2 q F (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) +
      Fixed.val Fixed.two
      (credit2 q G (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) ≤ Fixed.val Fixed.two
      (lower q U W s t (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) := by
  obtain ⟨C,D⟩ := sizes h (by decide)
  rw [if_pos rfl,active_size] at C
  rw [if_neg (by decide : (2:Fin 4)≠3),Nat.sub_zero] at D
  have E := Live.population_load a
  rw [Live.load,Fin.sum_univ_four] at E
  have J := meetPrice_ok (V.shared s t) h
  have K := side_le V N P h (by decide)
    (fun _ e => ((by decide : (2:Fin 4) ≠ 3) e).elim) s t
  rw [active_size,active_size,C,D] at K
  rw [C,D,meetDen,←mul_assoc] at J
  rw [heads_2,lower,credit2,Margin.credit2,
    add_assoc (grant false U s t a b False 0) (sidePart 2 U s t a b),add_assoc (grant false U s t a b False 0)]
  rw [show q-population a 0-population a 1-population a 2 = population a 3 by omega,Fixed.add]
  exact add_le_add (J.trans (Fixed.rounded (by decide : 0 < rankDen*rankDen) _ _)) K

theorem upper_ok (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) (s t : Bool) (h : relation 3 a b) (hdv : divided 3 a b) :
    heads U s t a b False + Fixed.val Fixed.two
      (Margin.credit3 q F (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) +
      Fixed.val Fixed.two
      (credit3 q G (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) ≤ Fixed.val Fixed.two
      (upper q U W s t (population a 0) (population a 1) (population a 2)
        (population b 0) (population b 1) (population b 2)) := by
  have C := (sizes h (by decide)).1
  have D := (sizes (flip h) (by decide)).1
  have L := (thirds h (by decide) hdv).1
  simp only [if_neg (by decide : (3:Fin 4) ≠ 2),Nat.sub_zero] at C D L
  have K := side_le V N P h (by decide) hdv s t
  rw [active_size,active_size,C,←L,D] at K
  rw [heads_3]
  exact K

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify both credits on each canonical input.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

def bonus (q : ℕ) (F : Table) : Root.Model := fun d _ _ =>
  if d=2 then credit2 q F else if d=3 then credit3 q F else fun _ _ _ _ _ _ => 0

theorem pointwise [NeZero U] {W : Prices} {F G : Table}
    (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G)
    (e : Root.valid U d s t) (v : Fin q → Fin 64) :
    let a := beginAt (0 : Fin U) v
    let b := beginAt (rootAt U d) v
    heads U s t a b (d=0) + Fixed.val Fixed.two
      (Root.fetch (Margin.bonus q F d s t) (population a) (population b)) +
      Fixed.val Fixed.two (Root.fetch (bonus q G d s t) (population a) (population b)) ≤ Fixed.val Fixed.two
      (Root.fetch (model q U W d s t) (population a) (population b)) := by
  dsimp only
  obtain ⟨H,D⟩ := canonical_pair hu d e.1 v
  by_cases k : d=2
  · subst d
    rw [show ((2:Fin 4)=0) = False by decide]
    exact lower_ok V N P _ _ H
  by_cases l : d=3
  · subst d
    rw [show ((3:Fin 4)=0) = False by decide]
    exact upper_ok V N P _ _ H D
  rw [Root.fetch,Root.fetch,bonus,Margin.bonus,if_neg k,if_neg l,Fixed.zero,add_zero,
      if_neg k,if_neg l,Fixed.zero,add_zero]
  exact First.pointwise hu V e v

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Accumulate both independent improvements in the canonical row law.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

variable [NeZero U] {W : Prices} {F G : Table}

theorem canonical_bound (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G)
    (e : Root.valid U d s t) :
    canonical U q d s t + Fixed.val (64^q*Fixed.two) (Root.run U q (Margin.bonus q F) d s t) +
      Fixed.val (64^q*Fixed.two) (Root.run U q (bonus q G) d s t) ≤
      Fixed.val (64^q*Fixed.two) (Root.run U q (model q U W) d s t) := by
  rw [←Margin.run_eq hu d e.1,←Margin.run_eq hu d e.1,←Margin.run_eq hu d e.1,
      canonical,←umean_add,←umean_add]
  exact umean_mono (pointwise hu V N P e)

def rebate (q U : ℕ) (F : Table) := Root.collect U (Root.run U q (bonus q F))

theorem certificate (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) :
    products U q + Fixed.val (U*(64^q*Fixed.two)) (Margin.rebate q U F) +
      Fixed.val (U*(64^q*Fixed.two)) (rebate q U G) ≤
      Fixed.val (U*(64^q*Fixed.two)) (gross q U W) := by
  rw [canonical_eq hu,gross,rebate,Margin.rebate,←Root.collected hu,←Root.collected hu,
      ←Root.collected hu,byRoot,byRoot,byRoot,byRoot,←umean_add,←umean_add]
  refine umean_mono fun x => ?_
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have e := Root.admissible hu x y
  rw [norm_root]
  exact canonical_bound hu V N P ⟨e.1,fun k => congrArg (First.tagAt U) (e.2 k)⟩

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Settle distinct-root adjacent and different-residue credits together.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Card Sheet)
open First.Parts (sides group meeting gross_eq)
open Rated (listed)
variable {M B Z S : Sheet} {T : Computed.Book} [NeZero U]

theorem complete {W : Prices} {F G : Table} (hu : Pair54.Lane.Route U) (V : Paid q U W)
    (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) {w : ℕ}
    (h : gross q U W * 2^196 ≤ w * (U*(64^q*Fixed.two)) + Margin.rebate q U F * 2^196 + rebate q U G * 2^196) :
    products U q ≤ (w:ℚ)/2^196 := by
  apply le_of_add_le_add_right
  apply le_of_add_le_add_right
  refine (certificate hu V N P).trans ?_
  have hU := NeZero.pos U
  have K := Fixed.two_pos
  have hp : (0:ℚ)<((U*(64^q*Fixed.two):ℕ):ℚ) := by positivity
  unfold Fixed.val
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add,←sub_div,←sub_div]
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℚ)<2^196),sub_mul,sub_mul,sub_le_iff_le_add,
      sub_le_iff_le_add]
  exact_mod_cast h

theorem check (hu : Pair54.Lane.Route U)
    (E : Card.Earned q 6 Z) (V : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (H : Board.Valid q M B T) (A : Rated.Plan.Signed q M S)
    {w x y z v u : ℕ}
    (i : Rated.Plan.subtotal U q S * 2^196 ≤ x * (U*(64^q*Fixed.two)))
    (j : group U q 2 (meeting U (listed q U Z M T) q) * 2^196 ≤ y * (U*(64^q*Fixed.two)))
    (k : sides U q (Board.amend q U Z M B T) * 2^196 ≤ z * (U*(64^q*Fixed.two)))
    (l : v * (U*(64^q*Fixed.two)) ≤ Margin.rebate q U (Board.rate q B U false) * 2^196)
    (r : u * (U*(64^q*Fixed.two)) ≤ rebate q U (Board.rate q B U true) * 2^196)
    (h : x+y+z ≤ w+v+u) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [Rated.Plan.subtotal_eq hu A Z T] at i
  apply complete hu (Board.paid hu (Rated.listed_ok E V J U) H)
    (F:=Board.rate q B U false) (fun _ => rfl) (G:=Board.rate q B U true) (fun _ => rfl)
  rw [gross_eq hu,add_mul,add_mul]
  refine (Nat.add_le_add (Nat.add_le_add i j) k).trans ?_
  rw [←add_mul,←add_mul]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add_left l _) r

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the different-residue recovery for owner count sixteen.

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

namespace Distant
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

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Retain only the nonzero active pair terms of the shifted far price.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
open Margin (activeCost activeCost_eq)
open Pair54.Flow (force)
variable {B H : Sheet}

def shifted (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  force (if d=2 then c else e) fun a =>
  force (if d=2 then e else c) fun b =>
    Fixed.crop (rankDen*rankDen)
      (activeCost n fun i j => activeCost m fun x k =>
        Nat.mul (cost d F c e i j (spare m x k)) (cost d F a b x k (spare n i j)))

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
  rfl

def baseline (H : Sheet) (d : Fin 4) (n m c e : ℕ) :=
  force (c + if d=2 then m else 0) fun x =>
  force ((if d=2 then c else e) + (if d=2 then n else 0)) fun y =>
    Ridge.root H 16 true n m x y

theorem baseline_eq (A : Ridge.Valid q B H) (d : Fin 4) (n m c e : ℕ) (h : n+m+c+e=q) :
    baseline H d n m c e = previous q d (Board.rate q B 16 true) n m c e := by
  simp only [baseline,Live.Radix.force_eq,previous]
  exact Ridge.root_eq (.inl rfl) A true _ _ _ _ (by split <;> omega) (by split <;> omega)

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Compute a lower bound from any supported active subset.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
variable {B H : Sheet}

def earned (H : Sheet) (F : Table) (L K : ℕ) (d : Fin 4) (n m c e : ℕ) :=
  if Margin.selected L K n m then
    12 * (baseline H d n m c e - shifted d F n m c e)
  else 0

theorem earned_le (A : Ridge.Valid q B H) (L K : ℕ) (d : Fin 4) (n m c e : ℕ) (h : n+m+c+e=q) :
    earned H (Board.rate q B 16 true) L K d n m c e ≤
      gap q d (Board.rate q B 16 true) n m c e := by
  rw [earned]
  split
  next v =>
    unfold Margin.selected at v
    rw [gap,if_neg (by omega : ¬(n=0 ∨ m=0)),if_neg (by omega : ¬(n≤7 ∧ m≤7)),baseline_eq A d n m c e h,shifted_eq]
  exact Nat.zero_le _

def subtotal (q : ℕ) (B H : Sheet) (L K : ℕ) (d : Fin 4) :=
  Parts.quad (if d=2 then Parts.parallel 16 else Parts.separate 16) q
    (earned H (Board.rate q B 16 true) L K d)

theorem subtotal_le (A : Ridge.Valid q B H) (L K : ℕ) :
    112 * subtotal q B H L K 2 + 128 * subtotal q B H L K 3 ≤
      rebate q 16 (Board.rate q B 16 true) := by
  refine le_trans ?_ (regained_le q _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Parts.quad_le (earned_le A L K 2)))
    (Nat.mul_le_mul_left _ (Parts.quad_le (earned_le A L K 3)))

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reflect the residual counts and both far prices.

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

namespace Distant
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
  refine Eq.trans (Margin.price_swap n m (fun i j x k =>
    cost d F c e i j (spare m x k) * cost d F a b x k (spare n i j))) ?_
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

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the shared interval ledger to check the second recovery independently.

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

namespace Distant
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}

open Invoice.Fast (Sheet)
open Margin (Ledger)

theorem earned_swap (H : Sheet) (F : Table) (L K : ℕ) (d : Fin 4) (i j c e : ℕ) :
    Margin.reverse d (earned H F L K d) i j c e = earned H F L K d i j c e := by
  have E : Margin.selected L K j i ↔ Margin.selected L K i j := by unfold Margin.selected; omega
  rw [Margin.reverse,earned,earned,←shifted_turn,←baseline_turn]
  simp only [E]

variable {B H : Sheet} {lo hi lo' hi' v w L K : ℕ}

def task (q : ℕ) (B H : Sheet) (L K : ℕ) (d : Fin 4) :=
  earned H (Board.rate q B 16 true) L K d

theorem finish (A : Ridge.Valid q B H)
    (P : Ledger q 2 (task q B H L K 2) lo hi v)
    (Q : Ledger q 3 (task q B H L K 3) lo' hi' w) :
    (v+w) * (16 * (64^q * Fixed.two)) ≤ rebate q 16 (Board.rate q B 16 true) * 2^196 := by
  have E := P.le (earned_swap _ _ _ _ _)
  have D := Q.le (earned_swap _ _ _ _ _)
  rw [add_mul]
  refine le_trans (Nat.add_le_add E D) ?_
  rw [←add_mul]
  exact Nat.mul_le_mul_right _ (subtotal_le A L K)

end Distant

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Subtract the two independently proved credits for this load and population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

open Invoice.Fast (Sheet Card)

theorem finish_both {q U V h f j i y w v u : ℕ} [NeZero U] {B H M Z S : Sheet} {T : Computed.Book}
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
    (distant : u * (U * (64^q * Fixed.two)) ≤
        Distant.rebate q U (Board.rate q B U true) * 2^196)
    (budget : i+y+((if U=64 then 2 else 1)*(h+f+j)) ≤ w+v+u) :
    products U q ≤ (w:ℚ)/2^196 := by
  exact Distant.check hu E A J R L ai ay (sides_charge hu hv rel D Z ah af aj) credit distant budget

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
