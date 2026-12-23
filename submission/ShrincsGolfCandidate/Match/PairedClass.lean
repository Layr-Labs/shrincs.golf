import ShrincsGolfCandidate.Match.PairedProjection
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Track positive linear combinations of feasible active offsets.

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

namespace Projection

abbrev Measure := Signal → ℕ

inductive Supported (k : ℕ) : Measure → Prop where
  | empty : Supported k (fun _ => 0)
  | unit {i l r : ℕ} (a : l+r ≤ i) (b : i≤k) : Supported k (fun g => g i l r)
  | add {A B} (a : Supported k A) (b : Supported k B) :
      Supported k (fun g => A g + B g)
  | scale {A} (u : ℕ) (a : Supported k A) : Supported k (fun g => u*A g)

namespace Supported
variable {k : ℕ} {A : Measure}

theorem extend (a : Supported k A) {m : ℕ} (h : k≤m) : Supported m A := by
  induction a with
  | empty => exact empty
  | unit x y => exact unit x (y.trans h)
  | add _ _ u v => exact add u v
  | scale t _ u => exact scale t u

theorem mono (a : Supported k A) {f g : Signal}
    (h : ∀ i l r, l+r ≤ i → i≤k → f i l r ≤ g i l r) :
    A f ≤ A g := by
  induction a with
  | empty => exact le_rfl
  | unit x y => exact h _ _ _ x y
  | add _ _ u v => exact Nat.add_le_add u v
  | scale t _ u => exact Nat.mul_le_mul_left _ u

end Supported
end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Preserve supported combinations under bounded scans and sparse lists.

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

namespace Projection.Supported
variable {k : ℕ} {A : Measure}

theorem finite {ι : Type} [DecidableEq ι] (s : Finset ι) {H : ι → Measure}
    (h : ∀ a ∈ s, Supported k (H a)) : Supported k (fun f => ∑ a ∈ s, H a f) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (empty (k:=k))
  | @insert a s e ih =>
    simp only [sum_insert e]
    exact add (h _ (mem_insert_self _ _)) (ih fun b hb => h _ (mem_insert_of_mem hb))

theorem words (L : List ℕ) {H : ℕ → Measure}
    (p : ∀ u ∈ L, Supported k (H u)) :
    Supported k (fun f => (L.map fun u => H u f).sum) := by
  induction L with
  | nil => exact empty
  | cons u L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add (p _ List.mem_cons_self) (ih fun v h => p _ (List.mem_cons_of_mem _ h))

theorem iter (n : ℕ) {H : ℕ → Measure}
    (p : ∀ i<n, Supported k (H i)) :
    Supported k (fun f => Fixed.roll n fun i => H i f) := by
  simp only [Fixed.roll_eq]
  exact finite _ (H:=H) (fun i h => p _ (mem_range.mp h))

end Projection.Supported

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Commute the active measure with positive linear maps and finite sums.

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

namespace Projection.Supported
variable {k : ℕ} {A : Measure}

theorem maps_add (a : Supported k A) (f g : Signal) :
    A (fun i l r => f i l r + g i l r) = A f + A g := by
  induction a with
  | empty => exact (zero_add _).symm
  | unit => rfl
  | add _ _ u v => simp only [u,v]; omega
  | scale t _ u => simp only [u,mul_add]

theorem maps_mul (a : Supported k A) (t : ℕ) (f : Signal) :
    A (fun i l r => t*f i l r) = t*A f := by
  induction a with
  | empty => exact (mul_zero _).symm
  | unit => rfl
  | add _ _ u v => simp only [u,v,mul_add]
  | scale x _ u => simp only [u]; ring

theorem maps_sum (a : Supported k A) {ι : Type} (s : Finset ι) (f : ι → Signal) :
    A (fun i l r => ∑ z ∈ s, f z i l r) = ∑ z ∈ s, A (f z) := by
  induction a with
  | empty => simp only [sum_const_zero]
  | unit => rfl
  | add _ _ u v => simp only [u,v,sum_add_distrib]
  | scale x _ u => simp only [u,mul_sum]

end Projection.Supported

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Commute the active measure with a passive binomial sum and coefficient certificates.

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

namespace Projection.Supported
variable {k : ℕ} {A : Measure}

theorem maps_split (a : Supported k A) (C D f : ℕ) (g : ℕ → ℕ → Signal) :
    A (fun i l r => First.Parts.split C D f fun c e => g c e i l r) =
      First.Parts.split C D f (fun c e => A (g c e)) := by
  simp only [First.Parts.split_sum]
  rw [maps_sum a (range (f+1))
    (fun c i l r => f.choose c * (C^c * D^(f-c) * g c (f-c) i l r))]
  exact sum_congr rfl fun c _ => by rw [maps_mul a,maps_mul a]

theorem paid (a : Supported k A) {j : ℕ} {m v f : Signal}
    (H : ∀ i l r, l+r ≤ i → i≤k → Paid j (m i l r) (v i l r) (f i l r)) :
    Paid j (A m) (A v) (A f) := by
  induction a with
  | empty => exact zero _
  | unit e p => exact H _ _ _ e p
  | add _ _ u v => exact plus u v
  | scale t _ u => exact times t u

end Projection.Supported

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound the active average and its invoice rounding by a scalar volume.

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

namespace Projection
variable {k W : ℕ} {A : Measure} {g : Signal} {G : Curve}

def active (z : Bool) (W : ℕ) (A : Measure) :=
  A (fun i a b => mark z (address W i a b))

def volume (z : Bool) (W : ℕ) (l : Bool) (C D f : ℕ) (A : Measure) :=
  active z W A * stride z W l C D ^ f

theorem Supported.maps_right (a : Supported k A) (t : ℕ) (f : Signal) :
    A (fun i l r => f i l r * t) = A f * t := by
  simp only [mul_comm _ t,a.maps_mul]

theorem volume_eq (a : Supported k A) (z : Bool) (W : ℕ) (l : Bool) (C D f : ℕ) :
    A (kernel z W l C D f) = volume z W l C D f A := by
  unfold kernel volume active
  rw [a.maps_right]

theorem total_le (a : Supported k A) (W : ℕ) (l : Bool) (C D f : ℕ) (g : Signal) :
    16^f * A (cost l C D f g) ≤ A (fee l C D f g) + volume false W l C D f A := by
  rw [←volume_eq a,←a.maps_mul,←a.maps_add]
  exact a.mono fun i j u _ _ => cost_le W l C D f g i j u

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the coefficient certificate to an entire active population.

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

namespace Projection
variable {k W : ℕ} {A : Measure} {g : Signal} {G : Curve}

theorem paid_total (a : Supported k A) (H : Covers W g G) (l : Bool)
    (C D f : ℕ) (p : k+f < W) :
    Paid (target W) (volume false W l C D f A * G false)
      (volume true W l C D f A * G true) (A (fee l C D f g)) := by
  rw [←volume_eq a,←volume_eq a,←a.maps_right,←a.maps_right]
  exact a.paid fun i j u h e => fee_paid H l C D f i j u h (by omega)

theorem volume_mass (a : Supported k A) (W : ℕ) (l : Bool) (C D f : ℕ) :
    volume false W l C D f A = A (fun _ _ _ => 1) * (16*(C+D))^f := by
  simp only [volume,active,mark,cond_false,mass]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check direct and opposite labels on the profiles for a shared residue.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Projection

def pos (u : ℕ) := u%8
def mirror (u : ℕ) := u/8%8
def other (u : ℕ) := u/64%8

def row (z n x : ℕ) :=
  Book.sparse (if z=17 then Book.atlasF2 else Book.atlasF1) false n 0 z x

def own (n x u : ℕ) :=
  Invoice.Fast.root (Book.digit Book.atlasF2 false n 0 17 x (pos u) (mirror u) (other u) *
    Book.digit Book.atlasF2 false n 0 17 (mirror u) (other u) x (pos u))

def single (z n x u : ℕ) :=
  Book.digit Book.atlasF1 false n 0 z x (pos u) (mirror u) (other u)

def rangeCheck (n : ℕ) :=
  Fixed.all (n+1) fun x =>
    [0,4,8,17].all fun z => (row z n x).all fun u =>
      Nat.ble (x+pos u) n && (Nat.beq z 0 || Nat.ble (mirror u) (pos u))

set_option maxRecDepth 30000 in
theorem checked (n : ℕ) (e : 0<n) (p : n≤7) : rangeCheck n = true := by
  interval_cases n <;> decide +kernel

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Extract total-count and opposite-count constraints from the support checks.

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

namespace Projection

theorem row_le {n x z u : ℕ} (e : 0<n) (p : n≤7) (h : x≤n)
    (j : z ∈ [0,4,8,17]) (v : u ∈ row z n x) :
    x + pos u ≤ n ∧ (z=0 ∨ mirror u ≤ pos u) := by
  have E := checked n e p
  rw [rangeCheck] at E
  have B := Fixed.all_true E (Nat.lt_succ_of_le h)
  have D := List.all_eq_true.mp (List.all_eq_true.mp B z j) u v
  simpa only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] using D

theorem same_le {n x u : ℕ} (e : 0<n) (p : n≤7) (h : x≤n) (v : u ∈ row 17 n x) :
    x + pos u ≤ n ∧ mirror u ≤ pos u := by
  have E := row_le e p h (z:=17) (by decide) v
  exact ⟨E.1,E.2.resolve_left (by decide)⟩

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Define active measures at fixed direct counts and certify the coincident case.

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

namespace Projection

def same (n x y : ℕ) : Measure := fun g =>
  ((row 17 n x).map fun u =>
    if mirror u = y then own n x u * g (pos u-y) 0 0 else 0).sum

def pair (d : Fin 4) (z n m x y : ℕ) : Measure := fun g =>
  ((row z n x).map fun u => single z n x u *
    ((row z m y).map fun v => single z m y v *
      g (pos u+pos v) (First.otherHit d (mirror v)) (First.otherHit d (mirror u))).sum).sum

def common (d : Fin 4) (n m x y : ℕ) : Measure := fun g =>
  if d=2 then pair d 4 n m x y g + 2*pair d 8 n m x y g
  else pair d 0 n m x y g + pair d 4 n m x y g + 2*pair d 8 n m x y g

theorem same_ok {n x y : ℕ} (e : 0<n) (p : n≤7) (h : x≤n) :
    Supported (n-x-y) (same n x y) := by
  apply Supported.words _ (H:=fun u g =>
    if mirror u = y then own n x u * g (pos u-y) 0 0 else 0)
  intro u v
  obtain ⟨A,B⟩ := same_le e p h v
  by_cases t : mirror u = y
  · simp only [if_pos t]
    exact Supported.scale _ (Supported.unit (by omega) (by omega))
  simp only [if_neg t]
  exact Supported.empty

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check the two active supports jointly before applying a passive word.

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

namespace Projection
variable {n m x y z : ℕ} {d : Fin 4}

theorem pair_ok (en : 0<n) (pn : n≤7) (hx : x≤n) (em : 0<m) (pm : m≤7) (hy : y≤m)
    (j : z ∈ [0,4,8]) (e : d=2 → z≠0) :
    Supported (n+m-x-y) (pair d z n m x y) := by
  apply Supported.words _ (H:=fun u g => single z n x u *
    ((row z m y).map fun v => single z m y v *
      g (pos u+pos v) (First.otherHit d (mirror v)) (First.otherHit d (mirror u))).sum)
  intro u hu
  apply Supported.scale
  apply Supported.words _ (H:=fun v g => single z m y v *
    g (pos u+pos v) (First.otherHit d (mirror v)) (First.otherHit d (mirror u)))
  intro v hv
  have K : z ∈ [0,4,8,17] := by simp at j ⊢; tauto
  have A := row_le en pn hx K hu
  have B := row_le em pm hy K hv
  refine Supported.scale _ (Supported.unit ?_ (by omega))
  unfold First.otherHit
  split
  next b => have := e b; omega
  omega

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Assemble the supported common-residue measure and expose sparse word reads.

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

namespace Projection
variable {n m x y : ℕ}

theorem common_ok (d : Fin 4) (en : 0<n) (pn : n≤7) (hx : x≤n)
    (em : 0<m) (pm : m≤7) (hy : y≤m) :
    Supported (n+m-x-y) (common d n m x y) := by
  have E := pair_ok (d:=d) (z:=4) en pn hx em pm hy (by decide) (fun _ => by decide)
  have D := pair_ok (d:=d) (z:=8) en pn hx em pm hy (by decide) (fun _ => by decide)
  unfold common
  by_cases h : d=2
  · simp only [if_pos h]
    exact E.add (D.scale 2)
  simp only [if_neg h]
  have C := pair_ok (d:=d) (z:=0) en pn hx em pm hy (by decide) (fun u => (h u).elim)
  exact (C.add E).add (D.scale 2)

theorem read_words (x : ℕ) (g : First.Cells) (L : List ℕ) :
    Book.readWords x g L = (L.map fun u => g x (pos u) (mirror u) (other u)).sum := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [Book.readWords,Live.Radix.force_eq]
    rfl

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Expose first and paired sparse weights as ordinary multiplication.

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

namespace Projection

theorem weighted (x y : ℕ) : cond (Nat.beq x 0) 0 (Nat.mul x y) = x*y := by
  simp only [Nat.mul_eq,Bool.cond_eq_ite,Nat.beq_eq]
  split <;> simp_all only [zero_mul]

theorem visible (n : ℕ) {z : Spot} (p : z ∈ [0,4,8]) (g : First.Cells) :
    First.visible n z g =
      ∑ x ∈ range (n+1), ((row z.val n x).map fun u =>
        single z.val n x u * g x (pos u) (mirror u) (other u)).sum := by
  have E : Book.representative false z = z ∧ z.val≠17 := by
    revert z
    decide +kernel
  simp only [First.visible,E.1,Book.travel,Fixed.roll_eq,Nat.add_zero,read_words,
    Live.Radix.force_eq,weighted,single,row,if_neg E.2]

theorem symmetric (n : ℕ) (g : First.Cells) :
    Book.symmetric Book.atlasF2 false true n 0 g =
      ∑ x ∈ range (n+1), ((row 17 n x).map fun u =>
        own n x u * g x (pos u) (mirror u) (other u)).sum := by
  simp only [Book.symmetric,Book.travel,Fixed.roll_eq,Nat.add_zero,read_words,
    Live.Radix.force_eq,weighted,Book.label,cond_true,own,row,eq_self,if_true]
  rfl

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Commute the opposite active count through the first sparse scan.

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

namespace Projection

theorem swap_words (s : Finset ℕ) (L : List ℕ) (f : ℕ → ℕ → ℕ) :
    (L.map fun u => ∑ y ∈ s, f u y).sum = ∑ y ∈ s, (L.map fun u => f u y).sum := by
  induction L with
  | nil => simp
  | cons u L ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

abbrev Grid := ℕ → ℕ → Signal

def slab (g : First.Joined) : Grid :=
  fun x y i l r => g x l y r (i-l-r)

def invoice (l : Bool) (c e : ℕ) (g : Signal) : Signal :=
  fun i a b => Residue.invoice l c e (pull g i a b)

theorem close_scan {z : Spot} (p : z ∈ [0,4,8]) (d : Fin 4) (g : First.Joined) (n m c e : ℕ) :
    First.closeScan d g n m c e z =
      ∑ x ∈ range (n+1), ∑ y ∈ range (m+1),
        pair d z.val n m x y (invoice (First.parallel d) c e (slab g x y)) := by
  simp only [First.closeScan,First.separateScan,visible _ p,Live.Radix.force_eq,Nat.add_eq,
    mul_sum,swap_words,First.consistent,invoice,pair]
  rfl

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Sum the supported pair contributions before the outer ceiling.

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

namespace Projection

def series (n m : ℕ) (A : ℕ → ℕ → Measure) (l : Bool) (g : First.Joined)
    (c e : ℕ) :=
  ∑ x ∈ range (n+1), ∑ y ∈ range (m+1),
    A x y (invoice l c e (slab g x y))

theorem close_total (d : Fin 4) (g : First.Joined) (n m c e : ℕ) :
    First.closeFee d g n m c e =
      Fixed.crop (Book.rowDen 1 n 0*Book.rowDen 1 m 0)
        (series n m (common d n m) (First.parallel d) g c e) := by
  rw [First.closeFee,First.closeKey,
    close_scan (z:=0) (by decide),close_scan (z:=4) (by decide),close_scan (z:=8) (by decide)]
  unfold series common
  by_cases a : d=2
  · simp only [if_pos a,mul_sum,←sum_add_distrib]
    rfl
  simp only [if_neg a,mul_sum,←sum_add_distrib]
  rfl

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover the opposite direct count among coincident-label offsets.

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

namespace Projection

theorem same_shift (g : First.Joined) (c e x i y : ℕ) (h : y ≤ i) :
    Residue.invoice true c e (fun a b l => g x a y b (i+l-a-y-b)) =
      invoice true c e (slab g x y) (i-y) 0 0 := by
  unfold invoice
  apply congrArg (Residue.invoice true c e)
  funext a b l
  simp only [pull,slab,zero_add]
  rw [show i+l-a-y-b=i-y+l-a-b by omega]

theorem same_item {n x : ℕ} (e : 0<n) (p : n≤7) (h : x≤n)
    (g : First.Joined) (c d u : ℕ) (v : u ∈ row 17 n x) :
    own n x u * Residue.invoice true c d
      (fun a b l => g x a (mirror u) b (pos u+l-a-mirror u-b)) =
    ∑ y ∈ range (n+1), if mirror u = y then
      own n x u * invoice true c d (slab g x y) (pos u-y) 0 0 else 0 := by
  have K := same_le e p h v
  have S : mirror u ∈ range (n+1) := mem_range.mpr (by omega)
  rw [sum_ite_eq,if_pos S,same_shift g _ _ _ _ _ K.2]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Regroup coincident-label costs by both direct counts and discard infeasible pairs.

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

namespace Projection

theorem same_total {n : ℕ} (e : 0<n) (p : n≤7) (g : First.Joined) (c d : ℕ) :
    First.sameScan g n c d = Fixed.crop (Book.rowDen 2 n 0)
      (series n n (same n) true g c d) := by
  rw [First.sameScan,symmetric,series]
  apply congrArg (Fixed.crop _)
  refine sum_congr rfl fun x hx => ?_
  have h := Nat.lt_succ_iff.mp (mem_range.mp hx)
  unfold same
  rw [←swap_words]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  exact same_item e p h g c d u hu

theorem same_zero {n x y : ℕ} (e : 0<n) (p : n≤7) (h : x≤n) (j : n < x+y)
    (g : Signal) : same n x y g = 0 := by
  unfold same
  rw [Book.mapped_sum]
  apply sum_eq_zero
  intro u _
  obtain ⟨A,B⟩ := same_le e p h (List.get_mem _ u)
  rw [if_neg (by omega)]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use one active measure for coincident roots and both kinds of distinct roots.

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

namespace Projection

def allowed (d : Fin 4) (n m : ℕ) :=
  decide (0<n ∧ n≤7 ∧ (if d=0 then m=0 else 0<m ∧ m≤7))

def live (d : Fin 4) (n m x y : ℕ) :=
  allowed d n m && decide (x≤n ∧ y≤(if d=0 then n else m) ∧ x+y≤n+m)

def profile (d : Fin 4) (n m x y : ℕ) : Measure :=
  if live d n m x y then if d=0 then same n x y else common d n m x y
  else fun _ => 0

def lane (d : Fin 4) := if d=0 then true else First.parallel d

theorem profile_ok (d : Fin 4) (n m x y : ℕ) :
    Supported (n+m-x-y) (profile d n m x y) := by
  rw [profile]
  split
  next h =>
    simp only [live,allowed,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases b : d=0
    · simp only [if_pos b] at h ⊢
      rw [h.1.2.2,add_zero]
      exact same_ok h.1.1 h.1.2.1 h.2.1
    simp only [if_neg b] at h ⊢
    exact common_ok d h.1.1 h.1.2.1 h.2.1 h.1.2.2.1 h.1.2.2.2 h.2.2.1
  exact Supported.empty

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use one integer denominator for both first-leaf multiplicity rules.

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

namespace Projection

def denom (k : ℕ) := 16^k * 512^(k+2)

def charge (d : Fin 4) (g : First.Joined) (n m c e : ℕ) :=
  if d=0 then (if m=0 then First.Parts.selfBond g n c e else 0)
  else First.Parts.sideBond d g n m c e

def raw (d : Fin 4) (g : First.Joined) (n m c e : ℕ) :=
  series 7 7 (profile d n m) (lane d) g c e

theorem denom_pos (k : ℕ) : 0 < denom k := by unfold denom; positivity

theorem denom_one (n : ℕ) : denom n = Book.rowDen 2 n 0 := by
  simp only [denom,Book.rowDen,add_zero,add_comm n 2]

theorem denom_two (n m : ℕ) :
    denom (n+m) = Book.rowDen 1 n 0 * Book.rowDen 1 m 0 := by
  simp only [denom,Book.rowDen,add_zero,pow_add]
  ring

theorem disabled {d : Fin 4} {n m : ℕ} (a : allowed d n m = false)
    (g : First.Joined) (c e : ℕ) :
    raw d g n m c e = 0 ∧ charge d g n m c e = 0 := by
  constructor
  · simp only [raw,series,profile,live,a,Bool.false_and,Bool.false_eq_true,if_false,sum_const_zero]
  unfold allowed at a
  simp only [decide_eq_false_iff_not] at a
  unfold charge First.Parts.sideBond First.Parts.selfBond
  split_ifs at * <;> omega

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Restrict the common eight-by-eight sum to the legal direct counts.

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

namespace Projection

theorem extend_sum (f : ℕ → ℕ) {n : ℕ} (e : n≤7) :
    (∑ x ∈ range (7+1), if x≤n then f x else 0) = ∑ x ∈ range (n+1), f x := by
  rw [←sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem pair_sum (f : ℕ → ℕ → ℕ) {n m : ℕ} (hn : n≤7) (hm : m≤7) :
    (∑ x ∈ range (7+1), ∑ y ∈ range (7+1), if x≤n ∧ y≤m then f x y else 0) =
      ∑ x ∈ range (n+1), ∑ y ∈ range (m+1), f x y := by
  rw [←extend_sum (fun x => ∑ y ∈ range (m+1), f x y) hn]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : x≤n
  · simp only [a,true_and,if_true]
    exact extend_sum (f x) hm
  simp only [a,false_and,if_false,sum_const_zero]

theorem raw_sum {d : Fin 4} {n m : ℕ} (a : allowed d n m = true)
    (g : First.Joined) (c e : ℕ) :
    raw d g n m c e =
      ∑ x ∈ range (n+1), ∑ y ∈ range ((if d=0 then n else m)+1),
        profile d n m x y (invoice (lane d) c e (slab g x y)) := by
  have K := of_decide_eq_true a
  have D : (if d=0 then n else m) ≤ 7 := by split_ifs at * <;> omega
  rw [← pair_sum (fun x y => profile d n m x y (invoice (lane d) c e (slab g x y))) K.2.1 D]
  unfold raw series
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases b : x≤n ∧ y≤(if d=0 then n else m)
  · rw [if_pos b]
  rw [if_neg b]
  have B : ¬ (x≤n ∧ y≤(if d=0 then n else m) ∧ x+y≤n+m) :=
    fun h => b ⟨h.1,h.2.1⟩
  simp only [profile,live,a,Bool.true_and,decide_eq_true_eq,if_neg B]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reproduce the exact same-label common charge with the shared denominator.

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

namespace Projection

theorem same_raw {n : ℕ} (a : allowed 0 n 0 = true)
    (g : First.Joined) (c e : ℕ) :
    raw 0 g n 0 c e = series n n (same n) true g c e := by
  have K := of_decide_eq_true a
  rw [raw_sum a,if_pos rfl,lane,if_pos rfl,series]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have X := mem_range.mp hx
  have Y := mem_range.mp hy
  rw [profile]
  split
  · rw [if_pos rfl]
  next h =>
    simp only [live,a,Bool.true_and,decide_eq_true_eq,eq_self,if_true] at h
    exact (same_zero K.1 K.2.1 (by omega) (by omega) _).symm

theorem same_charge {n : ℕ} (a : allowed 0 n 0 = true)
    (g : First.Joined) (c e : ℕ) :
    charge 0 g n 0 c e = Fixed.crop (denom (n+0)) (raw 0 g n 0 c e) := by
  have K := of_decide_eq_true a
  rw [same_raw a,charge,if_pos rfl,if_pos rfl,First.Parts.selfBond,
    if_neg (by omega : n≠0),if_pos K.2.1,same_total K.1 K.2.1,add_zero,denom_one]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reproduce both distinct-label charges with the same denominator.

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

namespace Projection

theorem pair_raw {d : Fin 4} {n m : ℕ} (p : d≠0) (a : allowed d n m = true)
    (g : First.Joined) (c e : ℕ) :
    raw d g n m c e = series n m (common d n m) (First.parallel d) g c e := by
  rw [raw_sum a,if_neg p,lane,if_neg p,series]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have X := mem_range.mp hx
  have Y := mem_range.mp hy
  have H : live d n m x y = true := by
    simp only [live,a,Bool.true_and,decide_eq_true_eq,if_neg p]
    omega
  rw [profile,if_pos H,if_neg p]

theorem pair_charge {d : Fin 4} {n m : ℕ} (p : d≠0) (a : allowed d n m = true)
    (g : First.Joined) (c e : ℕ) :
    charge d g n m c e = Fixed.crop (denom (n+m)) (raw d g n m c e) := by
  have K := of_decide_eq_true a
  rw [if_neg p] at K
  rw [pair_raw p a,charge,if_neg p,First.Parts.sideBond,
    if_neg (by omega : ¬(n=0 ∨ m=0)),if_pos ⟨K.2.1,K.2.2.2⟩,close_total,denom_two]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the shared charge formula at all active counts including zero.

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

namespace Projection

theorem charge_eq (d : Fin 4) (g : First.Joined) (n m c e : ℕ) :
    charge d g n m c e = Fixed.crop (denom (n+m)) (raw d g n m c e) := by
  cases a : allowed d n m
  · obtain ⟨E,H⟩ := disabled a g c e
    rw [H,E,←mul_zero (denom (n+m)),Fixed.exact_crop (denom_pos _),mul_zero]
  by_cases h : d=0
  · subst d
    have H := of_decide_eq_true a
    have E : m=0 := by simpa only [eq_self,if_true] using H.2.2
    subst m
    exact same_charge a _ _ _
  exact pair_charge h a _ _ _

def color (U : ℕ) (d : Fin 4) : Pop :=
  if d=0 then ![First.Parts.copies U,0,Live.weights U 2,Live.weights U 3]
  else Ridge.pair U d

def combine (q U : ℕ) (d : Fin 4) (g : First.Joined) :=
  First.Parts.quad (color U d) q (charge d g)

theorem side_combine (q U : ℕ) (d : Fin 4) (h : d≠0) (g : First.Joined) :
    combine q U d g =
      First.Parts.quad (Ridge.pair U d) q (First.Parts.sideBond d g) := by
  have E : charge d g = First.Parts.sideBond d g := by
    funext n m c e
    rw [charge,if_neg h]
  rw [combine,color,if_neg h,E]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Fold a missing active class and commute the passive First.Parts.split with finite sums.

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

namespace Projection
open First.Parts (split_zero split_step)

theorem split_empty (a n : ℕ) (f : Amount) :
    First.Parts.split a 0 n f = a^n * f n 0 := by
  induction n generalizing f with
  | zero => simp [split_zero]
  | succ n ih =>
    rw [split_step,zero_mul,add_zero,ih,pow_succ',mul_assoc]

theorem same_combine (q U : ℕ) (g : First.Joined) :
    combine q U 0 g = First.Parts.solo (Live.weights U) q (First.Parts.selfBond g) := by
  unfold combine First.Parts.quad First.Parts.solo
  apply congrArg (First.Parts.split 1 1 q)
  funext n f
  simp only [First.Parts.charges,color,eq_self,if_true,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_succ,split_empty,charge,First.Parts.copies]
  rfl

theorem split_sum (C D f : ℕ) {ι : Type} (s : Finset ι) (g : ι → Amount) :
    First.Parts.split C D f (fun c e => ∑ a ∈ s, g a c e) = ∑ a ∈ s, First.Parts.split C D f (g a) := by
  simp only [First.Parts.split_sum,mul_sum]
  exact sum_comm

theorem split_const (C D f z : ℕ) :
    First.Parts.split C D f (fun _ _ => z) = (C+D)^f * z :=
  First.Parts.split_collapse C D f (fun _ => z)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover all three weighted terms of the small joint price.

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

namespace Projection
open Invoice.Fast (Sheet)
open First.Parts (blend box jointPrice remoteJoint localJoint repeats)

def tinted (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) :=
  blend U d fun s t => combine q U d (box q U M T s t)

theorem remote_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) {d : Fin 4} (e : d≠0) :
    tinted q U M T d = blend U d (remoteJoint q U M T d) := by
  simp only [tinted,side_combine q U d e]
  rfl

theorem local_eq (q U : ℕ) (M : Sheet) (T : Computed.Book) :
    tinted q U M T 0 = blend U 0
      (fun s t => First.Parts.solo (Live.weights U) q (First.Parts.selfBond (box q U M T s t))) := by
  simp only [tinted,same_combine]

theorem joint_eq (hu : U=16 ∨ U=32) (q : ℕ) (M : Sheet) (T : Computed.Book) :
    jointPrice q U M T =
      tinted q U M T 0 + tinted q U M T 2 + tinted q U M T 3 := by
  rw [jointPrice,local_eq,remote_eq _ _ _ _ (by decide : (2:Fin 4)≠0),
    remote_eq _ _ _ _ (by decide : (3:Fin 4)≠0)]
  rcases hu with rfl|rfl <;> rfl

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Retain the two active counts while summing all remaining labels.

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

namespace Projection
open First.Parts (split_add split_le)

abbrev Three := ℕ → ℕ → ℕ → ℕ

def fold (q : ℕ) (p : Pop) (g : Three) :=
  First.Parts.split 1 1 q fun k f => First.Parts.split (p 0) (p 1) k (fun n m => g n m f)

theorem fold_add (q : ℕ) (p : Pop) (g h : Three) :
    fold q p (fun n m f => g n m f + h n m f) = fold q p g + fold q p h := by
  simp only [fold,split_add]

theorem split_mul (a b k t : ℕ) (g : Amount) :
    First.Parts.split a b k (fun n m => t*g n m) = t*First.Parts.split a b k g := by
  simpa only [zero_mul,add_zero] using First.Parts.split_linear a b k t 0 g g

theorem fold_scale (q : ℕ) (p : Pop) (t : ℕ) (g : Three) :
    fold q p (fun n m f => t*g n m f) = t*fold q p g := by
  unfold fold
  simp only [split_mul]

theorem fold_le {q : ℕ} {p : Pop} {g h : Three} (K : ∀ n m f, n+m+f=q → g n m f ≤ h n m f) :
    fold q p g ≤ fold q p h := by
  unfold fold
  exact split_le fun k f e => split_le fun n m s => K n m f (by omega)

theorem fold_sum (q : ℕ) (p : Pop) {ι : Type} (s : Finset ι) (g : ι → Three) :
    fold q p (fun n m f => ∑ i ∈ s, g i n m f) = ∑ i ∈ s, fold q p (g i) := by
  simp only [fold,split_sum]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Commute the radix coefficient certificate through independent population folds.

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

namespace Projection
open First.Parts (split_add split_le)

def share (U : ℕ) (d : Fin 4) (g : First.Joined) (n m f : ℕ) :=
  First.Parts.split (color U d 2) (color U d 3) f (charge d g n m)

theorem combined (q U : ℕ) (d : Fin 4) (g : First.Joined) :
    combine q U d g = fold q (color U d) (share U d g) := rfl

theorem fold_eq {q : ℕ} {p : Pop} {g h : Three}
    (K : ∀ n m f, n+m+f=q → g n m f = h n m f) : fold q p g = fold q p h :=
  Nat.le_antisymm (fold_le fun i j l e => (K i j l e).le)
    (fold_le fun i j l e => (K i j l e).ge)

theorem paid_split {a b k j : ℕ} {m v g : Amount}
    (H : ∀ i l, i+l=k → Paid j (m i l) (v i l) (g i l)) :
    Paid j (First.Parts.split a b k m) (First.Parts.split a b k v) (First.Parts.split a b k g) := by
  simp only [First.Parts.split_sum]
  refine total _ fun i hi => times _ (times _ (H i (k-i) ?_))
  have := mem_range.mp hi
  omega

theorem paid_fold {q j : ℕ} {p : Pop} {m v g : Three}
    (H : ∀ i l f, i+l+f=q → Paid j (m i l f) (v i l f) (g i l f)) :
    Paid j (fold q p m) (fold q p v) (fold q p g) := by
  unfold fold
  exact paid_split fun _ _ e => paid_split fun i l h => H i l _ (by omega)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Move the rounding residue outside the passive polynomial.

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

namespace Projection
open First.Parts (split_add split_le)

def unit (q : ℕ) := 16^q * 512^16

def booster (k : ℕ) := 512^(14-k)

theorem unit_eq {q k f : ℕ} (e : k+f=q) (h : k≤14) :
    unit q = booster k * 16^f * denom k := by
  have E : 512^16 = 512^(14-k) * 512^(k+2) := by
    rw [←pow_add,show 14-k+(k+2)=16 by omega]
  rw [unit,booster,denom,E,←e,pow_add]
  ring

theorem upper_raw (d : Fin 4) (g : First.Joined) (n m C D f : ℕ) :
    denom (n+m) * First.Parts.split C D f (charge d g n m) ≤
      First.Parts.split C D f (raw d g n m) + (C+D)^f * denom (n+m) := by
  rw [←split_mul,←split_const,←split_add]
  refine split_le fun c e _ => ?_
  rw [charge_eq]
  exact Ranked.Strip.crop_bound _ _

theorem raw_eq (d : Fin 4) (g : First.Joined) (n m C D f : ℕ) :
    First.Parts.split C D f (raw d g n m) =
      ∑ x ∈ range 8, ∑ y ∈ range 8,
        profile d n m x y (cost (lane d) C D f (slab g x y)) := by
  change First.Parts.split C D f (fun c e => series 7 7 (profile d n m) (lane d) g c e) = _
  simp only [series,split_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact ((profile_ok d n m x y).maps_split C D f
    (fun c e => invoice (lane d) c e (slab g x y))).symm

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the passive error estimate coefficient by coefficient.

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

namespace Projection
variable (q U : ℕ) (d : Fin 4) (g : First.Joined)

def body (x y n m f : ℕ) :=
  profile d n m x y (fee (lane d) (color U d 2) (color U d 3) f (slab g x y))

def weight (z : Bool) (x y n m f : ℕ) :=
  volume z (q+1-x-y) (lane d) (color U d 2) (color U d 3) f (profile d n m x y)

def priced (n m f : ℕ) :=
  ∑ x ∈ range 8, ∑ y ∈ range 8, booster (n+m) *
    (body U d g x y n m f + weight q U d false x y n m f)

def allowance (_ _ f : ℕ) := unit q * (color U d 2 + color U d 3)^f

theorem credit (n m f : ℕ) :
    booster (n+m) * 16^f * First.Parts.split (color U d 2) (color U d 3) f (raw d g n m) ≤
      priced q U d g n m f := by
  simp only [raw_eq,priced,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (total_le (profile_ok d n m x y) _ _ _ _ _ _)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound an entire passive split with one final common rounding allowance.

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

namespace Projection
variable (q U : ℕ) (d : Fin 4) (g : First.Joined)

theorem inactive_share {n m : ℕ} (a : allowed d n m = false) (f : ℕ) :
    share U d g n m f = 0 := by
  have E : charge d g n m = fun _ _ => 0 :=
    funext fun c => funext fun e => (disabled a g c e).2
  rw [share,E,split_const,mul_zero]

theorem share_le (n m f : ℕ) (e : n+m+f=q) :
    unit q * share U d g n m f ≤ priced q U d g n m f + allowance q U d n m f := by
  cases a : allowed d n m
  · rw [inactive_share _ _ _ a,mul_zero]
    exact Nat.zero_le _
  have K := of_decide_eq_true a
  have h : n+m≤14 := by split_ifs at K <;> omega
  have H := Nat.mul_le_mul_left (booster (n+m)*16^f)
    (upper_raw d g n m (color U d 2) (color U d 3) f)
  rw [←mul_assoc,←unit_eq e h,mul_add] at H
  refine H.trans (Nat.add_le_add (credit _ _ _ _ _ _ _) ?_)
  rw [allowance,unit_eq e h]
  exact le_of_eq (by ring)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate direct counts before certifying bulk products.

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

namespace Projection
variable (q U : ℕ) (d : Fin 4) (g : First.Joined)

def actual (x y : ℕ) :=
  fold q (color U d) fun n m f => booster (n+m) * body U d g x y n m f

def atoms (z : Bool) (x y : ℕ) :=
  fold q (color U d) fun n m f => booster (n+m) * weight q U d z x y n m f

def rounding :=
  fold q (color U d) (allowance q U d)

theorem collect :
    fold q (color U d) (priced q U d g) =
      ∑ x ∈ range 8, ∑ y ∈ range 8,
        (actual q U d g x y + atoms q U d false x y) := by
  change fold q (color U d) (fun n m f => priced q U d g n m f) = _
  simp only [priced,mul_add,fold_sum,fold_add,actual,atoms]

theorem combine_le :
    unit q * combine q U d g ≤
      (∑ x ∈ range 8, ∑ y ∈ range 8,
        (actual q U d g x y + atoms q U d false x y)) + rounding q U d := by
  rw [combined,←fold_scale,←collect,rounding,←fold_add]
  exact fold_le (share_le q U d g)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the extraction law to one active pair with its entire passive complement.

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

namespace Projection
variable (q U : ℕ) (d : Fin 4) (g : First.Joined)
variable {x y : ℕ} {G : Curve}

theorem atom_paid (H : Covers (q+1-x-y) (slab g x y) G)
    (n m f : ℕ) (e : n+m+f=q) :
    Paid (target (q+1-x-y))
      (weight q U d false x y n m f * G false)
      (weight q U d true x y n m f * G true) (body U d g x y n m f) := by
  by_cases a : x+y≤n+m
  · exact paid_total (profile_ok d n m x y) H _ _ _ _ (by omega)
  have D : live d n m x y = false := by simp [live,a]
  simp only [weight,volume,active,body,profile,D,Bool.false_eq_true,if_false,zero_mul]
  exact zero _

theorem fold_right (q : ℕ) (p : Pop) (t : ℕ) (g : Three) :
    fold q p (fun n m f => g n m f*t) = fold q p g * t := by
  simp only [mul_comm _ t,fold_scale]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Preserve the extracted coefficient over both active counts.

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

namespace Projection
variable (q U : ℕ) (d : Fin 4) (g : First.Joined)
variable {x y : ℕ} {G : Curve}

theorem atoms_paid (H : Covers (q+1-x-y) (slab g x y) G) :
    Paid (target (q+1-x-y))
      (atoms q U d false x y * G false)
      (atoms q U d true x y * G true) (actual q U d g x y) := by
  rw [atoms,atoms,←fold_right,←fold_right,actual]
  refine paid_fold fun n m f e => ?_
  rw [mul_assoc,mul_assoc]
  exact times _ (atom_paid _ _ _ _ H n m f e)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use reversible terminal tables at the target coefficient.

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

namespace Projection
open Invoice.Fast (Sheet)
open First.Parts (box)

theorem tape_covers (q U : ℕ) (M : Sheet) (T : Computed.Book) (s t : Bool) (x y : ℕ) :
    Covers (q+1-x-y) (slab (box q U M T s t) x y)
      (fun z => Tape.tape z q U M T s t x y) := by
  refine covered (u:=Tape.raw q U M T s t x y) ?_ (Tape.raw_eq q U M T s t x y)
  intro z
  rw [Tape.tape_eq]
  cases z <;> simp only [packed,mark,word_eq,offset,target,address,radix,cond_false,
    cond_true,Bool.false_eq_true,if_false,if_true]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Express the four tag weights as a positive linear functional.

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

namespace Projection
open First.Parts (blend)

abbrev Hue := Bool → Bool → ℕ
abbrev Toner := Hue → ℕ

inductive Positive : Toner → Prop where
  | empty : Positive (fun _ => 0)
  | unit (s t : Bool) : Positive (fun g => g s t)
  | add {A B} : Positive A → Positive B → Positive (fun g => A g + B g)
  | scale (u : ℕ) {A} : Positive A → Positive (fun g => u*A g)

theorem blend_ok (U : ℕ) (d : Fin 4) : Positive (blend U d) := by
  change Positive (fun g => blend U d g)
  unfold blend
  by_cases a : U=16
  · simp only [if_pos a]
    by_cases b : d=0
    · simp only [if_pos b]
      exact .add (.scale 10 (.unit false false)) (.scale 6 (.unit true true))
    simp only [if_neg b]
    by_cases c : d=1
    · simp only [if_pos c]
      exact .empty
    simp only [if_neg c]
    by_cases d2 : d=2 <;> simp only [d2,if_false,if_true] <;>
      exact .add (.add (.add (.scale _ (.unit false false)) (.scale _ (.unit false true)))
        (.scale _ (.unit true false))) (.scale _ (.unit true true))
  simp only [if_neg a]
  exact .scale _ (.unit false false)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Commute positive tag means with integer arithmetic and sums.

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

namespace Projection.Positive
variable {A : Toner}

theorem maps_add (a : Positive A) (f g : Hue) :
    A (fun s t => f s t + g s t) = A f + A g := by
  induction a with
  | empty => rfl
  | unit => rfl
  | add _ _ u v => simp only [u,v]; omega
  | scale k _ u => simp only [u,mul_add]

theorem maps_mul (a : Positive A) (k : ℕ) (g : Hue) :
    A (fun s t => k*g s t) = k*A g := by
  induction a with
  | empty => exact (mul_zero _).symm
  | unit => rfl
  | add _ _ u v => simp only [u,v,mul_add]
  | scale l _ u => simp only [u,mul_left_comm l k]

theorem maps_sum (a : Positive A) {ι : Type} (r : Finset ι) (g : ι → Hue) :
    A (fun s t => ∑ i ∈ r, g i s t) = ∑ i ∈ r, A (g i) := by
  induction a with
  | empty => exact sum_const_zero.symm
  | unit => rfl
  | add _ _ u v => simp only [u,v,sum_add_distrib]
  | scale l _ u => simp only [u,mul_sum]

end Projection.Positive

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Preserve coefficient extraction under nonnegative tag multiplicities.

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

namespace Projection.Positive
variable {A : Toner}

theorem mono (a : Positive A) {f g : Hue} (H : ∀ s t, f s t ≤ g s t) : A f ≤ A g := by
  induction a with
  | empty => exact le_rfl
  | unit s t => exact H s t
  | add _ _ u v => exact Nat.add_le_add u v
  | scale k _ u => exact Nat.mul_le_mul_left k u

theorem maps_const (a : Positive A) (k : ℕ) :
    A (fun _ _ => k) = k*A (fun _ _ => 1) := by
  simpa only [mul_one] using a.maps_mul k (fun _ _ => 1)

theorem paid (a : Positive A) {j : ℕ} {m v g : Hue}
    (H : ∀ s t, Paid j (m s t) (v s t) (g s t)) :
    Paid j (A m) (A v) (A g) := by
  induction a with
  | empty => exact zero _
  | unit s t => exact H s t
  | add _ _ u v => exact plus u v
  | scale k _ u => exact times k u

end Projection.Positive

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine the terminal words within each weighted class.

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

namespace Projection
open Invoice.Fast (Sheet)
open First.Parts (blend box)

def bars (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (z : Bool) (x y : ℕ) :=
  blend U d (fun s t => Tape.tape z q U M T s t x y)

def term (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (x y : ℕ) :=
  blend U d (fun s t => actual q U d (box q U M T s t) x y)

def multiplicity (U : ℕ) (d : Fin 4) := blend U d (fun _ _ => 1)

def dust (q U : ℕ) (d : Fin 4) (x y : ℕ) :=
  atoms q U d false x y * multiplicity U d

theorem term_paid (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) (x y : ℕ) :
    Paid (target (q+1-x-y))
      (atoms q U d false x y * bars q U M T d false x y)
      (atoms q U d true x y * bars q U M T d true x y) (term q U M T d x y) := by
  have a := blend_ok U d
  rw [bars,bars,←a.maps_mul,←a.maps_mul,term]
  exact a.paid fun s t => atoms_paid q U d _ (tape_covers q U M T s t x y)

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use the blended tape in each class with explicit ceiling allowances.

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

namespace Projection
open Invoice.Fast (Sheet)
open First.Parts (blend box)

def owed (q U : ℕ) (d : Fin 4) :=
  rounding q U d * multiplicity U d

theorem tinted_le (q U : ℕ) (M : Sheet) (T : Computed.Book) (d : Fin 4) :
    unit q * tinted q U M T d ≤
      (∑ x ∈ range 8, ∑ y ∈ range 8,
        (term q U M T d x y + dust q U d x y)) + owed q U d := by
  have a := blend_ok U d
  rw [tinted,←a.maps_mul]
  have H := a.mono (f:=fun s t => unit q * combine q U d (box q U M T s t))
    (g:=fun s t => (∑ x ∈ range 8, ∑ y ∈ range 8,
      (actual q U d (box q U M T s t) x y + atoms q U d false x y)) + rounding q U d)
    (fun s t => combine_le q U d (box q U M T s t))
  refine H.trans (le_of_eq ?_)
  simp only [a.maps_add,a.maps_sum,term,dust,owed,multiplicity,
    a.maps_const (rounding q U d),a.maps_const (atoms q U d false _ _)]

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Read a shared digit covering the three joint classes.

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

namespace Projection
open Invoice.Fast (Sheet)

def tri (g : Fin 4 → ℕ) := g 0 + g 2 + g 3

def columns (q U : ℕ) (M : Sheet) (T : Computed.Book) (z : Bool) (x y : ℕ) :=
  tri (fun d => atoms q U d z x y * bars q U M T d z x y)

def price (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ) :=
  read (target (q+1-x-y)) (columns q U M T true x y) +
    tri (fun d => dust q U d x y)

theorem extracted (q U : ℕ) (M : Sheet) (T : Computed.Book) (x y : ℕ)
    (h : columns q U M T false x y < radix) :
    tri (fun d => term q U M T d x y + dust q U d x y) ≤ price q U M T x y := by
  have K : tri (fun d => term q U M T d x y) ≤
      read (target (q+1-x-y)) (columns q U M T true x y) :=
    read_le (plus (plus (term_paid q U M T 0 x y) (term_paid q U M T 2 x y))
      (term_paid q U M T 3 x y)) h
  unfold price
  simp only [tri] at K ⊢
  omega

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reduce every remaining joint price to sixty-four extracted digits.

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

namespace Projection
open Invoice.Fast (Sheet)
open First.Parts (jointPrice)

def quote (q U : ℕ) (M : Sheet) (T : Computed.Book) :=
  (∑ x ∈ range 8, ∑ y ∈ range 8, price q U M T x y) + tri (owed q U)

def Fits (q U : ℕ) (M : Sheet) (T : Computed.Book) :=
  ∀ x < 8, ∀ y < 8, columns q U M T false x y < radix

theorem quote_le (hu : U=16 ∨ U=32) {M : Sheet} {T : Computed.Book} (h : Fits q U M T) :
    unit q * jointPrice q U M T ≤ quote q U M T := by
  rw [joint_eq hu,mul_add,mul_add]
  refine (Nat.add_le_add (Nat.add_le_add (tinted_le q U M T 0) (tinted_le q U M T 2))
    (tinted_le q U M T 3)).trans ?_
  have H := sum_le_sum (s:=range 8) (fun x hx =>
    sum_le_sum (s:=range 8) (fun y hy => extracted q U M T x y
      (h x (mem_range.mp hx) y (mem_range.mp hy))))
  simp only [quote,tri,sum_add_distrib] at H ⊢
  omega

end Projection

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
