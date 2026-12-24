import ShrincsGolfCandidate.Match.PairedEntryPrice
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Enumerate exactly the four-component profiles below an active-count bound.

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

namespace Pocket

abbrev Tip := Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev Cell := Σ _ : ℕ, Tip

def tips (b : ℕ) : Finset Tip :=
  (range (b+1)).sigma fun i => (range (b-i+1)).sigma fun v => range (b-i-v+1)

def cells (n : ℕ) : Finset Cell :=
  (range (n+1)).sigma fun x => tips (n-x)

def x (a : Cell) := a.1
def i (a : Cell) := a.2.1
def v (a : Cell) := a.2.2.1
def h (a : Cell) := a.2.2.2

def vec (a : Cell) : Pop := ![x a,i a,v a,h a]

theorem mem_tips (b : ℕ) (t : Tip) :
    t ∈ tips b ↔ t.1+t.2.1+t.2.2 ≤ b := by
  simp only [tips,mem_sigma,mem_range]
  omega

theorem mem_cells (n : ℕ) (a : Cell) :
    a ∈ cells n ↔ x a+i a+v a+h a ≤ n := by
  simp only [cells,mem_sigma,mem_tips,mem_range,x,i,v,h]
  omega

theorem sum_cells (n : ℕ) (f : Cell → ℕ) :
    ∑ a ∈ cells n, f a = ∑ x ∈ range (n+1), ∑ t ∈ tips (n-x), f ⟨x,t⟩ :=
  Finset.sum_sigma _ _ _

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Recover sparse profile support from checks on the packed words.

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

namespace Pocket

def decode (w : ℕ) : Tip := ⟨w%8,w/8%8,w/64%8⟩

def code (t : Tip) := t.1+8*t.2.1+64*t.2.2

theorem code_decode (w : ℕ) : code (decode w) = w%512 := by
  simp only [code,decode]
  omega

def fits (b : ℕ) (L : List ℕ) :=
  decide (L.map (fun v => v%512)).Nodup &&
    L.all fun v => Nat.ble (v%8 + v/8%8 + v/64%8) b

theorem nodup {b : ℕ} {L : List ℕ} (H : fits b L = true) :
    (L.map decode).Nodup := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at H
  apply List.Nodup.of_map code
  rw [List.map_map]
  simpa only [Function.comp_def,code_decode] using H.1

theorem contained {b : ℕ} {L : List ℕ} (H : fits b L = true) :
    (L.map decode).toFinset ⊆ tips b := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  simp only [fits,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq] at H
  exact (mem_tips _ _).mpr (H.2 v hv)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect support checks for distinct-residue first-round representatives.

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

namespace Pocket

def marked (y : Spot) := [1,2,5,6,9,10].contains y

def row (n : ℕ) (y : Spot) (u : ℕ) :=
  Book.sparse Book.atlasF1 false n 0 (Book.representative false y).val u

def inspect (n : ℕ) (y : Spot) :=
  Fixed.all (n+1) fun u => fits (n-u) (row n y u)

def block (n : ℕ) :=
  [1,2,5,6,9,10].all (inspect n)

theorem fits_by {n : ℕ} {y : Spot} (p : marked y = true) (H : block n = true)
    (u : ℕ) (h : u≤n) :
    fits (n-u) (row n y u) = true := by
  simp only [marked,List.contains_iff_mem] at p
  have E := List.all_eq_true.mp H y p
  rw [inspect] at E
  have T := Fixed.all_true E (Nat.lt_succ_of_le h)
  exact T

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Check uniqueness and total count in every small active profile.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}

namespace Pocket

set_option maxRecDepth 30000 in
theorem blocks (n : ℕ) (e : 0<n) (h : n≤7) : block n = true := by
  interval_cases n <;> decide +kernel

theorem support {n : ℕ} {y : Spot} (p : marked y = true) (e : 0<n) (h : n≤7)
    (u : ℕ) (r : u≤n) : fits (n-u) (row n y u) = true :=
  fits_by p (blocks n e h) u r

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Extend a nonnegative sparse scan to all profiles with a valid total count.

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

namespace Pocket

theorem maps_le {b : ℕ} {L : List ℕ} (H : fits b L = true) (g : Tip → ℕ) :
    (L.map fun w => g (decode w)).sum ≤ ∑ t ∈ tips b, g t := by
  refine le_trans ?_ (sum_le_sum_of_subset (f:=g) (contained H))
  rw [List.sum_toFinset _ (nodup H),List.map_map]
  exact le_rfl

theorem scan_le {n : ℕ} {y : Spot} (p : marked y = true) (e : 0<n) (h : n≤7)
    (f : Pop → ℕ) :
    Book.scan Book.atlasF1 false n 0 (Book.representative false y).val f ≤
      ∑ a ∈ cells n, f (vec a) := by
  rw [Book.scan,sum_cells,Nat.add_zero]
  refine sum_le_sum fun u hu => ?_
  exact maps_le (support p e h u (Nat.lt_succ_iff.mp (mem_range.mp hu)))
    (fun t => f (vec ⟨u,t⟩))

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Express a first active draw as a nonnegative weighted sum of four counters.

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

namespace Pocket
open First (visible Cells separateScan PairCells)

def weight (n : ℕ) (y : Spot) (a : Cell) :=
  Book.digit Book.atlasF1 false n 0 (Book.representative false y).val (x a) (i a) (v a) (h a)

theorem weight_eq (n : ℕ) (y : Spot) (a : Cell) :
    weight n y a = Book.value Book.atlasF1 false n 0 (Book.representative false y).val (vec a) := rfl

theorem visible_le {n : ℕ} {y : Spot} (p : marked y = true) (e : 0<n) (h₁ : n≤7)
    (g : Cells) : First.visible n y g ≤
      ∑ a ∈ cells n, weight n y a * g (x a) (i a) (v a) (h a) := by
  let f : Pop → ℕ := fun z => g (z 0) (z 1) (z 2) (z 3)
  rw [First.visible_eq n y g f (fun _ _ _ _ => rfl),Book.oneLeaf]
  simp only [weight_eq]
  exact scan_le p e h₁ (fun z =>
    Book.value Book.atlasF1 false n 0 (Book.representative false y).val z * f z)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound the two active draws under a common first-leaf representative.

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

namespace Pocket
open First (visible Cells separateScan PairCells)

def atPair (g : PairCells) (a b : Cell) :=
  g (x a) (i a) (v a) (h a) (x b) (i b) (v b) (h b)

theorem both_le {n m : ℕ} {y : Spot} (p : marked y = true)
    (en : 0<n) (hn : n≤7) (em : 0<m) (hm : m≤7) (g : PairCells) :
    separateScan n m y g ≤ ∑ a ∈ cells n, ∑ b ∈ cells m,
      weight n y a * weight m y b * atPair g a b := by
  rw [separateScan]
  refine (visible_le p en hn _).trans (sum_le_sum fun a _ => ?_)
  refine (Nat.mul_le_mul_left _ (visible_le p em hm _)).trans ?_
  simp only [mul_sum,atPair,mul_assoc]
  exact le_rfl

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Record linearity of the six-representative sum.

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

namespace Pocket
open First (farKey)

theorem key_mono {f g : Spot → ℕ} (H : ∀ y, marked y = true → f y ≤ g y) :
    farKey f ≤ farKey g := by
  have a := H 1 (by decide)
  have b := H 2 (by decide)
  have c := H 5 (by decide)
  have d := H 6 (by decide)
  have e := H 9 (by decide)
  have l := H 10 (by decide)
  unfold farKey
  omega

theorem key_add (f g : Spot → ℕ) :
    farKey (fun y => f y + g y) = farKey f + farKey g := by
  unfold farKey
  ring

theorem key_left (a : ℕ) (g : Spot → ℕ) : farKey (fun y => a * g y) = a * farKey g := by
  unfold farKey
  ring

theorem key_right (f : Spot → ℕ) (b : ℕ) : farKey (fun y => f y * b) = farKey f * b := by
  unfold farKey
  ring

theorem key_sum {ι : Type} (s : Finset ι) (f : Spot → ι → ℕ) :
    farKey (fun y => ∑ i ∈ s, f y i) = ∑ i ∈ s, farKey (fun y => f y i) := by
  simp only [farKey,mul_sum,←sum_add_distrib]

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Apply the elementary product inequality twice to the representative weights.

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

namespace Pocket
open First (farKey)

theorem twice_prod (x y : ℕ) : x*y + x*y ≤ x*x + y*y := by
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith

theorem swap (a b c d : ℕ) :
    a*b*(c*d) + a*b*(c*d) ≤ a*a*(d*d) + b*b*(c*c) := by
  convert twice_prod (a*d) (b*c) using 1 <;> ring

theorem key_cs (f g : Spot → ℕ) :
    farKey (fun y => f y * g y) ^ 2 ≤
      farKey (fun y => f y * f y) * farKey (fun y => g y * g y) := by
  have E := key_mono fun x _ => key_mono fun y _ => swap (f x) (g x) (f y) (g y)
  simp only [key_add,key_left,key_right] at E
  rw [sq]
  rw [mul_comm (farKey fun x => g x*g x) (farKey fun x => f x*f x)] at E
  omega

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Use one rounded second moment to cover all six distinct residues.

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

namespace Pocket
open First (farKey)

def moment (f : Spot → ℕ) :=
  Invoice.Fast.root (Fixed.crop 12 (farKey fun y => f y * f y))

theorem moment_sq (f : Spot → ℕ) :
    farKey (fun y => f y * f y) ≤ 12 * (moment f)^2 := by
  rw [moment,Invoice.Fast.root_eq,sq]
  exact (Fixed.ceil_mul (by decide : 0<12) _).trans (Nat.mul_le_mul_left _ (Fixed.root_sq _))

theorem product (f g : Spot → ℕ) :
    farKey (fun y => f y * g y) ≤ 12 * (moment f * moment g) := by
  have S : ∀ a b : ℕ, a^2 ≤ b^2 → a≤b := by intro a b h; nlinarith
  apply S
  refine (key_cs f g).trans ((Nat.mul_le_mul (moment_sq f) (moment_sq g)).trans ?_)
  exact le_of_eq (by ring)

def curve (n : ℕ) (a : Cell) := moment fun y => weight n y a

theorem point (n m : ℕ) (a b : Cell) (v : ℕ) :
    farKey (fun y => weight n y a * weight m y b * v) ≤
      12 * (curve n a * curve m b * v) := by
  rw [key_right,←mul_assoc]
  exact Nat.mul_le_mul_right _ (product _ _)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Cover the six representative sums by a product of two fixed profile arrays.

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

namespace Pocket
open First (farKey separateScan PairCells)

theorem bound {n m : ℕ} (en : 0<n) (hn : n≤7) (em : 0<m) (hm : m≤7) (g : PairCells) :
    farKey (fun y => separateScan n m y g) ≤
      12 * ∑ a ∈ cells n, ∑ b ∈ cells m, curve n a * curve m b * atPair g a b := by
  refine (key_mono fun y p => both_le p en hn em hm g).trans ?_
  simp only [key_sum,mul_sum]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => point n m a b _

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Separate the active cost into a baseline and an upper ratio for each direct-count group.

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

namespace Pocket
open Live.High.Up (Table)
open Pair54.Flow (force)

def scale : ℕ := 2^48

def bin (u : ℕ) := Nat.ble 2 u

def paid (F : Table) (c e x i v h : ℕ) :=
  force (Nat.add i h) (First.back (F x) c e v)

def zeroRate (F : Table) (c e m i : ℕ) :=
  Computed.maxTo (fun v =>
    Computed.maxTo (paid F c e 0 i v) (Nat.sub m v)) m

def basic (F : Table) (c e x i : ℕ) := max 1 (First.back (F x) c e 0 i)

def base (F : Table) (c e m x i : ℕ) :=
  cond (Nat.beq x 0) (zeroRate F c e m i) (basic F c e x i)

def ratio (F : Table) (c e x v h i : ℕ) :=
  Fixed.crop (basic F c e x i) (scale * paid F c e x i v h)

def offsets (F : Table) (c e n x v h : ℕ) :=
  Computed.maxTo (ratio F c e x v h) (Nat.sub n x)

def factor (F : Table) (c e n : ℕ) (s : Bool) (v h : ℕ) :=
  max scale <| cond s
    (Computed.maxTo (fun u => force (Nat.add u 2) fun x => offsets F c e n x v h) (Nat.sub n 2))
    (offsets F c e n 1 v h)

theorem basic_pos (F : Table) (c e x i : ℕ) : 0 < basic F c e x i :=
  Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Cover both direct-count groups and the special zero count by finite maxima.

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

namespace Pocket
open Live.High.Up (Table)

theorem le_maxTo (f : ℕ → ℕ) {n m : ℕ} (h : n≤m) : f n ≤ Computed.maxTo f m := by
  rw [Computed.maxTo_eq]
  exact le_peak _ h

theorem absent (F : Table) (c e m i v h : ℕ) (H : v+h≤m) :
    paid F c e 0 i v h ≤ zeroRate F c e m i := by
  refine (le_maxTo (paid F c e 0 i v) (show h≤m-v by omega)).trans ?_
  exact le_maxTo (fun z => Computed.maxTo (paid F c e 0 i z) (m-z)) (by omega : v≤m)

theorem adjacent (F : Table) (c e n x v h : ℕ) (hx : 0<x) (hn : x≤n) :
    offsets F c e n x v h ≤ factor F c e n (bin x) v h := by
  unfold factor bin
  apply le_max_of_le_right
  simp only [Bool.cond_eq_ite,Nat.ble_eq,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq]
  split
  next b =>
    have E := le_maxTo (fun u => offsets F c e n (u+2) v h) (by omega : x-2 ≤ n-2)
    simpa only [Nat.sub_add_cancel b] using E
  next b =>
    rw [show x=1 by omega]

theorem factor_min (F : Table) (c e n : ℕ) (s : Bool) (v h : ℕ) :
    scale ≤ factor F c e n s v h := le_max_left _ _

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Bound each shifted charge by a baseline times the opposite-side factor.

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

namespace Pocket
open Live.High.Up (Table)

theorem covered (F : Table) (c e n m x i v h : ℕ) (H : x+i≤n) (K : v+h≤m) :
    scale * paid F c e x i v h ≤ base F c e m x i * factor F c e n (bin x) v h := by
  by_cases z : x=0
  · subst x
    rw [mul_comm scale]
    exact Nat.mul_le_mul (absent F c e m i v h K) (factor_min _ _ _ _ _ _ _)
  simp only [base,Bool.cond_eq_ite,Nat.beq_eq,if_neg z]
  refine (Fixed.ceil_mul (basic_pos F c e x i) _).trans (Nat.mul_le_mul_left _ ?_)
  exact (le_maxTo (ratio F c e x v h) (by omega : i ≤ n-x)).trans
    (adjacent F c e n x v h (by omega) (by omega))

def pivot (F : Table) (d : Fin 4) (c e n : ℕ) (s : Bool) (v h : ℕ) :=
  Pair54.Flow.force (First.otherHit d v) fun u =>
    Pair54.Flow.force (First.otherSide d v h) (factor F c e n s u)

theorem shifted (F : Table) (d : Fin 4) (c e n m x i v h : ℕ)
    (H : x+i≤n) (K : v+h≤m) :
    scale * First.shifted d F c e x i v h ≤ base F c e m x i * pivot F d c e n (bin x) v h := by
  simp only [First.shifted,pivot,Live.Radix.force_eq]
  exact covered F c e n m x i (First.otherHit d v) (First.otherSide d v h) H
    (by unfold First.otherHit First.otherSide; split <;> omega)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Rearrange shifted factors to separate the two active profile sums.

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

namespace Pocket
open Live.High.Up (Table)

def source (d : Fin 4) (F : Table) (n m c e r k : ℕ) (s : Bool) (a : Cell) :=
  curve n a * base F c e m (x a) (i a) * pivot F d r k m s (v a) (h a)

def productAt (d : Fin 4) (F : Table) (c e r k : ℕ) : First.PairCells :=
  fun a i b j u l v z => Nat.mul (First.shifted d F c e a i v z) (First.shifted d F r k u l b j)

theorem shifted_pair (d : Fin 4) (F : Table) (n m c e r k : ℕ)
    (a b : Cell) (A : a ∈ cells n) (B : b ∈ cells m) :
    scale^2 * (curve n a * curve m b * atPair (productAt d F c e r k) a b) ≤
      source d F n m c e r k (bin (x b)) a * source d F m n r k c e (bin (x a)) b := by
  rw [mem_cells] at A B
  have E := shifted F d c e n m (x a) (i a) (v b) (h b) (by omega) (by omega)
  have D := shifted F d r k m n (x b) (i b) (v a) (h a) (by omega) (by omega)
  have H := Nat.mul_le_mul_left (curve n a * curve m b) (Nat.mul_le_mul E D)
  simp only [source,atPair,productAt,Nat.mul_eq]
  convert H using 1 <;> ring

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the two-by-two product of shifted active groups.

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

namespace Pocket

abbrev Line := Bool → Cell → ℕ
abbrev Pair := Bool → Bool → ℕ

def keep (f : Line) (s t : Bool) (a : Cell) :=
  if bin (x a) = s then f t a else 0

def slices (n : ℕ) (f : Line) : Pair :=
  fun s t => ∑ a ∈ cells n, keep f s t a

def four (p q : Pair) :=
  p false false * q false false + p false true * q true false +
  p true false * q false true + p true true * q true true

theorem single (f g : Line) (a b : Cell) :
    f (bin (x b)) a * g (bin (x a)) b =
      keep f false false a * keep g false false b + keep f false true a * keep g true false b +
      keep f true false a * keep g false true b + keep f true true a * keep g true true b := by
  unfold keep
  cases bin (x a) <;> cases bin (x b) <;> simp

theorem both (n m : ℕ) (f g : Line) :
    (∑ a ∈ cells n, ∑ b ∈ cells m, f (bin (x b)) a * g (bin (x a)) b) =
      four (slices n f) (slices m g) := by
  simp only [single,sum_add_distrib,←mul_sum,←sum_mul,four,slices]

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Round the product estimate only after summing all four groups.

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

namespace Pocket
open Live.High.Up (Table)

def productSum (d : Fin 4) (F : Table) (n m c e r k : ℕ) :=
  four (slices n (source d F n m c e r k)) (slices m (source d F m n r k c e))

theorem enough (d : Fin 4) (F : Table) (n m c e r k : ℕ)
    (en : 0<n) (hn : n≤7) (em : 0<m) (hm : m≤7) :
    scale^2 * First.farKey (First.apartScan d F F n m c e r k) ≤
      12 * productSum d F n m c e r k := by
  refine (Nat.mul_le_mul_left _ (bound en hn em hm (productAt d F c e r k))).trans ?_
  rw [Nat.mul_left_comm,productSum,←both]
  apply Nat.mul_le_mul_left
  simp only [mul_sum]
  exact sum_le_sum fun a A => sum_le_sum fun b B => shifted_pair _ _ _ _ _ _ _ _ a b A B

def charge (d : Fin 4) (F : Table) (n m c e r k : ℕ) :=
  Fixed.crop (scale^2 * (Book.rowDen 1 n 0 * Book.rowDen 1 m 0))
    (12 * productSum d F n m c e r k)

theorem charge_le (d : Fin 4) (F : Table) (n m c e r k : ℕ)
    (en : 0<n) (hn : n≤7) (em : 0<m) (hm : m≤7) :
    First.twoSides d F F n m c e r k ≤ charge d F n m c e r k := by
  have P := Nat.mul_pos (Book.rowDen_pos 1 n 0) (Book.rowDen_pos 1 m 0)
  have D : 0 < scale^2 := by decide
  apply Fixed.enough P
  apply Nat.le_of_mul_le_mul_left _ D
  rw [←Nat.mul_assoc]
  exact (enough d F n m c e r k en hn em hm).trans (Fixed.ceil_mul (Nat.mul_pos D P) _)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Implement a triangular fold over the admissible active profiles.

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

namespace Pocket
open Pair54.Flow (force)

def run (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  Fixed.roll (n+1) fun x => force (n-x) fun l =>
  Fixed.roll (l+1) fun i => force (l-i) fun t =>
  Fixed.roll (t+1) fun v => force (t-v) fun u =>
  Fixed.roll (u+1) (g x i v)

theorem run_eq (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :
    run n g = ∑ a ∈ cells n, g (x a) (i a) (v a) (h a) := by
  simp only [run,Fixed.roll_eq,Live.Radix.force_eq,cells,tips,Finset.sum_sigma,x,i,v,h]

def curveAt (n x i v h : ℕ) :=
  curve n ⟨x,i,v,h⟩

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Evaluate each group with its direct-count restriction outside the inner loops.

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

namespace Pocket
open Pair54.Flow (force)
open Live.High.Up (Table)

def entry (d : Fin 4) (F : Table) (n m c e r k : ℕ) (t : Bool) (x i v h : ℕ) :=
  Nat.mul (Nat.mul (curveAt n x i v h) (base F c e m x i)) (pivot F d r k m t v h)

def fast (d : Fin 4) (F : Table) (n m c e r k : ℕ) : Pair := fun s t =>
  Fixed.roll (n+1) fun x =>
    if bin x = s then
      force (n-x) fun l => Fixed.roll (l+1) fun i =>
      force (l-i) fun a => Fixed.roll (a+1) fun v =>
      force (a-v) fun b => Fixed.roll (b+1) (entry d F n m c e r k t x i v)
    else 0

theorem fast_eq (d : Fin 4) (F : Table) (n m c e r k : ℕ) :
    fast d F n m c e r k = slices n (source d F n m c e r k) := by
  funext s t
  simp only [fast,Fixed.roll_eq,Live.Radix.force_eq,slices,cells,tips,Finset.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  by_cases b : bin x = s
  · simp only [b,if_true,eq_self,keep,Pocket.x,i,v,h,source,entry,curveAt,Nat.mul_eq]
  simp only [b,if_false,keep,Pocket.x,sum_const_zero]

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Assign each small distinct-root configuration the rounded product bound.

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

namespace Pocket
open Pair54.Flow (force)
open Live.High.Up (Table)

def net (d : Fin 4) (F : Table) (n m c e r k : ℕ) :=
  Fixed.crop (scale^2 * (Book.rowDen 1 n 0 * Book.rowDen 1 m 0))
    (12 * four (fast d F n m c e r k) (fast d F m n r k c e))

def pointPrice (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then
    (if d=2 then net d F n m c e c e else net d F n m c e e c)
  else 0

theorem net_eq (d : Fin 4) (F : Table) (n m c e r k : ℕ) :
    net d F n m c e r k = charge d F n m c e r k := by
  simp only [net,charge,productSum,fast_eq]

open Invoice.Fast (Sheet)

theorem pointPrice_le (q U : ℕ) (B : Sheet) (d : Fin 4) (n m c e : ℕ) :
    Ridge.far q B U d n m c e ≤ pointPrice d (Board.rate q B U true) n m c e := by
  simp only [Ridge.far,pointPrice,First.apartFee,net_eq]
  split_ifs with a b <;> first | exact le_rfl | exact charge_le _ _ _ _ _ _ _ _ (by omega) b.1 (by omega) b.2

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Combine each product estimate at its exact population multiplicity.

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

namespace Pocket
open Invoice.Fast (Sheet)
open First.Parts (quad_le)

def side (q U : ℕ) (B : Sheet) (d : Fin 4) :=
  First.Parts.quad (Ridge.pair U d) q (pointPrice d (Board.rate q B U true))

def upper (q U : ℕ) (B : Sheet) :=
  Ridge.twice U (side q U B)

theorem side_le (q U : ℕ) (B : Sheet) (d : Fin 4) :
    Ridge.other q U B d ≤ side q U B d :=
  quad_le (fun n m c e _ => pointPrice_le q U B d n m c e)

theorem narrow_le (q U : ℕ) (B : Sheet) :
    Ridge.narrow q U B ≤ upper q U B := by
  unfold Ridge.narrow upper Ridge.twice
  split <;> exact Nat.add_le_add (Nat.mul_le_mul_left _ (side_le q U B 2))
    (Nat.mul_le_mul_left _ (side_le q U B 3))

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Collect the weighted shifted products by total active population.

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

namespace Pocket
open Pair54.Flow (force)
open Invoice.Fast (Sheet)
open First.Parts (charges)

def part (q U : ℕ) (B : Sheet) (d : Fin 4) (k : ℕ) :=
  force (q-k) fun l => charges (Ridge.pair U d) (pointPrice d (Board.rate q B U true)) k l

def subtotal (q U : ℕ) (B : Sheet) (k : ℕ) :=
  Ridge.twice U (fun d => part q U B d k)

theorem side_sum (q U : ℕ) (B : Sheet) (d : Fin 4) :
    side q U B d = ∑ k ∈ range (q+1), q.choose k * part q U B d k := by
  simp only [side,First.Parts.quad,First.Parts.split_sum,part,Live.Radix.force_eq,one_pow,one_mul]

theorem upper_sum (q U : ℕ) (B : Sheet) :
    upper q U B = ∑ k ∈ range (q+1), q.choose k * subtotal q U B k := by
  unfold upper subtotal Ridge.twice
  split <;> simp only [side_sum,mul_sum,←sum_add_distrib] <;>
    refine sum_congr rfl fun _ _ => ?_ <;> ring

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- The distinct-residue check loop with `force`, `cond`, `max` and the two
-- background draws written out (`Nat.rec`, `Bool.rec`, `Nat.*`): fewer kernel unfoldings per step.
-- Each written form is proved equal to the old one by `simp only` / `rw` with lemmas that are
-- not `rfl` lemmas between whole bodies. `Confirmed` below checks `testW`.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096

namespace Pocket
open Pair54.Flow (force)
open Live.Radix (force_eq)
open Live.High.Up (Table fetch)
open Invoice.Fast (Sheet)

theorem fw (x : ℕ) (g : ℕ → ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i _ => g i) (Nat.add x 1) = g x := rfl

theorem brw {α : Type} (c : Bool) (a b : α) :
    Bool.rec (motive := fun _ => α) b a c = cond c a b := by cases c <;> rfl

theorem bmax (x y : ℕ) : Bool.rec (motive := fun _ => ℕ) x y (Nat.ble x y) = max x y := by
  rw [brw, ← Computed.larger_eq]; rfl

def maxToW (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i z =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun x _ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y _ => Bool.rec (motive := fun _ => ℕ) x y (Nat.ble x y))
        (Nat.add (Nat.rec (motive := fun _ => ℕ) 0 (fun j _ => f j) (Nat.add (Nat.add i 1) 1)) 1))
      (Nat.add z 1)) n

theorem maxToW_eq (f : ℕ → ℕ) (n : ℕ) : maxToW f n = Computed.maxTo f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Bool.rec (motive := fun _ => ℕ) (maxToW f n) (f (Nat.add n 1))
        (Nat.ble (maxToW f n) (f (Nat.add n 1))) =
      force (Computed.maxTo f n) fun x => force (force (Nat.add n 1) f) (Computed.larger x)
    rw [ih, force_eq, force_eq, force_eq, bmax, Computed.larger_eq]

def lowW (v : Table) (n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add (Nat.add
      (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => f a u e) (Nat.add (Nat.add b 1) 1))
      (Nat.mul 3 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => f a b u) (Nat.add (Nat.add e 1) 1))))
      (Nat.mul 12 (f a b e))) 15) 16) n

theorem lowW_eq (v : Table) (n : ℕ) : lowW v n = Live.High.Cache.low 3 16 v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    change Nat.div (Nat.add (Nat.add (Nat.add
      (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => lowW v n a u e) (Nat.add (Nat.add b 1) 1))
      (Nat.mul 3 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => lowW v n a b u) (Nat.add (Nat.add e 1) 1))))
      (Nat.mul 12 (lowW v n a b e))) 15) 16 =
      Nat.div (Nat.add (Nat.add (Nat.add
      (force (Nat.add b 1) (fun u => Live.High.Cache.low 3 16 v n a u e))
      (Live.High.Cache.times 3 (force (Nat.add e 1) (Live.High.Cache.low 3 16 v n a b))))
      (Nat.mul (Nat.sub 16 (Nat.add 3 1)) (Live.High.Cache.low 3 16 v n a b e)))
      (Nat.sub 16 1)) 16
    rw [fw, fw, ih, force_eq, force_eq, Live.High.Cache.times_eq]
    rfl

def outsideW (v : Table) (n : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) v (fun _ f a b e =>
    Nat.div (Nat.add (Nat.add
      (Nat.mul 4 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => f a b u) (Nat.add (Nat.add e 1) 1)))
      (Nat.mul 12 (f a b e))) 15) 16) n

theorem outsideW_eq (v : Table) (n : ℕ) : outsideW v n = Live.High.Cache.outside 4 16 v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a b e
    change Nat.div (Nat.add (Nat.add
      (Nat.mul 4 (Nat.rec (motive := fun _ => ℕ) 0 (fun u _ => outsideW v n a b u) (Nat.add (Nat.add e 1) 1)))
      (Nat.mul 12 (outsideW v n a b e))) 15) 16 =
      Nat.div (Nat.add (Nat.add
      (Nat.mul 4 (force (Nat.add e 1) (Live.High.Cache.outside 4 16 v n a b)))
      (Nat.mul (Nat.sub 16 4) (Live.High.Cache.outside 4 16 v n a b e)))
      (Nat.sub 16 1)) 16
    rw [fw, ih, force_eq]

def backW (g : Amount) (h d i j : ℕ) :=
  outsideW (lowW (fun _ x y => g x y) h) d 0 i j

theorem backW_eq : backW = First.back := by
  funext g h d i j
  simp only [backW, First.back, lowW_eq, outsideW_eq]

def paidW (F : Table) (c e x i v h : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun t _ => backW (F x) c e v t) (Nat.add (Nat.add i h) 1)

theorem paidW_eq : paidW = paid := by
  funext F c e x i v h
  rw [paidW, paid, fw, force_eq, backW_eq]

def zeroRateW (F : Table) (c e m i : ℕ) :=
  maxToW (fun v => maxToW (paidW F c e 0 i v) (Nat.sub m v)) m

theorem zeroRateW_eq : zeroRateW = zeroRate := by
  funext F c e m i
  simp only [zeroRateW, zeroRate, maxToW_eq, paidW_eq]

def basicW (F : Table) (c e x i : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun y _ => Bool.rec (motive := fun _ => ℕ) 1 y (Nat.ble 1 y))
    (Nat.add (backW (F x) c e 0 i) 1)

theorem basicW_eq : basicW = basic := by
  funext F c e x i
  show Bool.rec (motive := fun _ => ℕ) 1 (backW (F x) c e 0 i) (Nat.ble 1 (backW (F x) c e 0 i)) =
    max 1 (First.back (F x) c e 0 i)
  rw [bmax, backW_eq]

def baseW (F : Table) (c e m x i : ℕ) :=
  Bool.rec (motive := fun _ => ℕ) (basicW F c e x i) (zeroRateW F c e m i) (Nat.beq x 0)

theorem baseW_eq : baseW = base := by
  funext F c e m x i
  rw [baseW, base, brw, basicW_eq, zeroRateW_eq]

def ratioW (F : Table) (c e x v h i : ℕ) :=
  Nat.div (Nat.add (Nat.mul scale (paidW F c e x i v h)) (Nat.sub (basicW F c e x i) 1)) (basicW F c e x i)

theorem ratioW_eq : ratioW = ratio := by
  funext F c e x v h i
  rw [ratioW, ratio, Fixed.crop, paidW_eq, basicW_eq, Nat.mul_eq]

def offsetsW (F : Table) (c e n x v h : ℕ) :=
  maxToW (ratioW F c e x v h) (Nat.sub n x)

theorem offsetsW_eq : offsetsW = offsets := by
  funext F c e n x v h
  rw [offsetsW, offsets, maxToW_eq, ratioW_eq]

def factorW (F : Table) (c e n : ℕ) (s : Bool) (v h : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun z _ => Bool.rec (motive := fun _ => ℕ) scale z (Nat.ble scale z))
    (Nat.add (Bool.rec (motive := fun _ => ℕ) (offsetsW F c e n 1 v h)
      (maxToW (fun u => force (Nat.add u 2) fun x => offsetsW F c e n x v h) (Nat.sub n 2)) s) 1)

theorem factorW_eq : factorW = factor := by
  funext F c e n s v h
  show Bool.rec (motive := fun _ => ℕ) scale (Bool.rec (motive := fun _ => ℕ) (offsetsW F c e n 1 v h)
      (maxToW (fun u => force (Nat.add u 2) fun x => offsetsW F c e n x v h) (Nat.sub n 2)) s)
    (Nat.ble scale (Bool.rec (motive := fun _ => ℕ) (offsetsW F c e n 1 v h)
      (maxToW (fun u => force (Nat.add u 2) fun x => offsetsW F c e n x v h) (Nat.sub n 2)) s)) =
    factor F c e n s v h
  rw [bmax, brw, factor]
  simp only [maxToW_eq, offsetsW_eq]

def pivotW (F : Table) (d : Fin 4) (c e n : ℕ) (s : Bool) (v h : ℕ) :=
  force (First.otherHit d v) fun u => force (First.otherSide d v h) (factorW F c e n s u)

theorem pivotW_eq : pivotW = pivot := by
  funext F d c e n s v h
  rw [pivotW, pivot, factorW_eq]

def fastW (d : Fin 4) (F : Table) (n m c e r k : ℕ) : Pair := fun s t =>
  Fixed.roll (n+1) fun x =>
    if bin x = s then
      force (n-x) fun l => Fixed.roll (l+1) fun i =>
      force (l-i) fun a => Fixed.roll (a+1) fun v =>
      force (a-v) fun b => Fixed.roll (b+1) fun h =>
        Nat.mul (Nat.mul (curveAt n x i v h) (baseW F c e m x i)) (pivotW F d r k m t v h)
    else 0

theorem fastW_eq : fastW = fast := by
  funext d F n m c e r k s t
  simp only [fastW, fast, baseW_eq, pivotW_eq]
  rfl

def getW (T : Sheet) (axis k h : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i _ => Nat.rec (motive := fun _ => ℕ) 0 (fun j _ =>
    Nat.land (Nat.shiftRight (fetch (fetch T i []) j 0) (Nat.mul 512 h)) (2^512-1))
    (Nat.add k 1)) (Nat.add axis 1)

theorem getW_eq : getW = Computed.get := by
  funext T axis k h
  rw [getW, Computed.get, fw, force_eq, force_eq]

def rateW (q : ℕ) (B : Sheet) (U : ℕ) (far : Bool) : Table := fun x b c =>
  Bool.rec (motive := fun _ => ℕ) (2^512)
    (getW B (Board.axis U far) (Board.slot q x b) c) (Nat.ble (Nat.add (Nat.add x b) c) q)

theorem rateW_eq : rateW = Board.rate := by
  funext q B U far x b c
  rw [rateW, Board.rate, Board.item, brw, getW_eq]

def netW (d : Fin 4) (F : Table) (n m c e r k : ℕ) :=
  Fixed.crop (scale^2 * (Book.rowDen 1 n 0 * Book.rowDen 1 m 0))
    (12 * four (fastW d F n m c e r k) (fastW d F m n r k c e))

theorem netW_eq : netW = net := by
  funext d F n m c e r k
  rw [netW, net, fastW_eq]

def pointPriceW (d : Fin 4) (F : Table) (n m c e : ℕ) :=
  if n=0 ∨ m=0 then 0 else if n≤7 ∧ m≤7 then
    (if d=2 then netW d F n m c e c e else netW d F n m c e e c)
  else 0

theorem pointPriceW_eq : pointPriceW = pointPrice := by
  funext d F n m c e
  rw [pointPriceW, pointPrice, netW_eq]

def partW (q U : ℕ) (B : Sheet) (d : Fin 4) (k : ℕ) :=
  force (q-k) fun l => First.Parts.charges (Ridge.pair U d) (pointPriceW d (rateW q B U true)) k l

def subtotalW (q U : ℕ) (B : Sheet) (k : ℕ) :=
  Ridge.twice U (fun d => partW q U B d k)

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Reassemble independently checked active-count proposals.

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

namespace Pocket
open Pair54.Flow (force)
open Invoice.Fast (Sheet)

def entryAt (S : Sheet) (U k : ℕ) :=
  ((S.getD (if U=16 then 0 else 1) []).getD k 0)

def test (q U : ℕ) (B S : Sheet) (k : ℕ) :=
  Nat.beq (entryAt S U k) (subtotal q U B k)

def testW (q U : ℕ) (B S : Sheet) (k : ℕ) :=
  Nat.beq (entryAt S U k) (subtotalW q U B k)

theorem testW_eq : testW = test := by
  funext q U B S k
  rw [testW, test, subtotalW, subtotal]
  simp only [partW, part, pointPriceW_eq, rateW_eq]

abbrev Confirmed (q U : ℕ) (B S : Sheet) :=
  Rated.Plan.VerifiedOn (testW q U B S) 0 (q+1)

def amount (q U : ℕ) (S : Sheet) :=
  Fixed.roll (q+1) fun k => Pair54.Flow.choose q k * entryAt S U k

theorem upper_eq {B S : Sheet} (A : Confirmed q U B S) :
    upper q U B = amount q U S := by
  simp only [upper_sum,amount,Fixed.roll_eq,Live.Radix.choose_eq]
  refine sum_congr rfl fun k hk => ?_
  have E := A k (Nat.zero_le _) (mem_range.mp hk)
  rw [testW_eq,test,Nat.beq_eq] at E
  rw [E]

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Certify the rounded numerator for the distinct-residue term.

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

namespace Pocket
open Invoice.Fast (Sheet)

def price (q U : ℕ) (S : Sheet) := entryAt S U (q+1)

def Verified (q U : ℕ) (B S : Sheet) :=
  Confirmed q U B S ∧ amount q U S * 2^196 ≤ price q U S * (U*(64^q*Fixed.two))

theorem ceiling {B S : Sheet} (A : Verified q U B S) :
    Ridge.narrow q U B * 2^196 ≤ price q U S * (U*(64^q*Fixed.two)) := by
  refine (Nat.mul_le_mul_right _ (narrow_le q U B)).trans ?_
  rw [upper_eq A.1]
  exact A.2

end Pocket

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening

-- 2026-12-19, Kasimir. Build the joint second-moment proposal from the six packed support lists.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

structure Active where
  x : ℕ
  i : ℕ
  v : ℕ
  h : ℕ
  w : ℕ

abbrev Profile := Array Active

def literalList {α : Type} (f : Expr → α) (e : Expr) : List α :=
  let rec go : ℕ → Expr → List α
    | 0, _ => []
    | n+1, .letE _ _ value body _ => go n (body.instantiate1 value)
    | n+1, .app (.app _ h) t => f h :: go n t
    | _, _ => []
  go 1024 e

def packedProfiles (name : Name) : Elab.Command.CommandElabM Book.BatchRows := do
  let .defnInfo c ← getConstInfo name | throwError "expected a literal profile table"
  let number := fun e => match e with
    | Expr.lit (.natVal x) => x
    | .app (.app _ (Expr.lit (.natVal x))) _ => x
    | _ => 0
  return literalList (literalList (literalList (literalList number))) c.value

def profile (L : Book.BatchRows) (n : ℕ) : Profile := Id.run do
  let mut out := #[]
  for x in [:n+1] do
    let mut squares := Array.replicate 512 0
    for (y,r) in #[(1,1),(2,2),(5,1),(6,2),(9,2),(10,4)] do
      for u in Book.sparse L false n 0 y x do
        squares := squares.modify (u%512) fun z => z + r*(u/512)^2
    for j in [:512] do
      if squares[j]! > 0 then
        let z := Invoice.Fast.Draft.lower (squares[j]!) 12
        out := out.push ⟨x,j%8,j/8%8,j/64,Invoice.Fast.Draft.up z⟩
  return out

theorem factor_count : 1+2+1+2+2+4 = (12:ℕ) := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Prepare the two group multipliers from exact passive averages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

abbrev Ray := Array ℕ

def getAt (V : FlightsByRoot) (c e x i v h : ℕ) :=
  Computed.Draft.cell (Computed.Draft.row V x c e) v (i+h)

def start (V : FlightsByRoot) (c e n m : ℕ) : Ray := Id.run do
  let mut out := Array.replicate 64 0
  for i in [:n+1] do
    let mut peak := 0
    for v in [:m+1] do
      for h in [:m+1-v] do peak := max peak (getAt V c e 0 i v h)
    out := out.set! i peak
  for x in [1:n+1] do
    for i in [:n-x+1] do
      out := out.set! (8*x+i) (max 1 (getAt V c e x i 0 0))
  return out

def grow (V : FlightsByRoot) (R : Ray) (c e n m : ℕ) : Ray := Id.run do
  let mut out := Array.replicate 128 Pocket.scale
  for v in [:m+1] do
    for h in [:m+1-v] do
      if v+h>0 then
        for x in [1:n+1] do
          let k := (if x=1 then 0 else 64)+8*v+h
          let mut p := out[k]!
          for i in [:n-x+1] do
            p := max p (Invoice.Fast.Draft.lower (Pocket.scale * getAt V c e x i v h) (R[8*x+i]!))
          out := out.set! k p
  return out

theorem last_indices : 8*7+7 = (63:ℕ) ∧ 64+63 = (127:ℕ) := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Contract the active profiles against the two opposite-side multipliers.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def groupSum (P : Profile) (R S : Ray) (same : Bool) : Ray := Id.run do
  let mut out := Array.replicate 4 0
  for a in P do
    let x := if a.x<2 then 0 else 2
    let slot := if same then 8*a.v+a.h else a.v+a.h
    let v := a.w * R[8*a.x+a.i]!
    out := out.modify x fun z => z + v*S[slot]!
    out := out.modify (x+1) fun z => z + v*S[64+slot]!
  return out

def margin (P Q : Ray) (k : ℕ) :=
  Invoice.Fast.Draft.lower (12 * (P[0]!*Q[0]! + P[1]!*Q[2]! +
    P[2]!*Q[1]! + P[3]!*Q[3]!)) (Pocket.scale^2 * 16^k * 512^(k+2))

def dual (V : FlightsByRoot) (P Q : Profile) (n m c e : ℕ) : ℕ × ℕ := Id.run do
  let R := start V c e n m
  let S := grow V R c e n m
  let X := start V c e m n
  let Y := grow V X c e m n
  let a := margin (groupSum P R Y true) (groupSum Q X S true) (n+m)
  let Z := start V e c m n
  let W := grow V Z e c m n
  let b := margin (groupSum P R W false) (groupSum Q Z S false) (n+m)
  return (a,b)

theorem normalized : Pocket.scale^2*16^2*512^4 = 2^140 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Propose the exact weighted subtotals and their rounded numerator.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

def shiftedCost (V : FlightsByRoot) (P : Array Profile) (q U k : ℕ) : ℕ := Id.run do
  let mut total := 0
  let a := if U=16 then 4 else 2
  let f := q-k
  for n in [1:min k 8] do
    let m := k-n
    if n≤m ∧ m≤7 then
      let mut s := 0
      for c in [:f+1] do
        let e := f-c
        let (u,v) := dual V (P[n]!) (P[m]!) n m c e
        let w := if U=16 then 112 else 480
        let t := if U=16 then 128 else 512
        s := s + binomial f c * (w*(32-2*a)^c*32^e*u + t*(32-a)^f*v)
      total := total + (if n=m then 1 else 2)*binomial k n*s
  return total * a^k

def totals (B : Mat) (P : Array Profile) (q U : ℕ) : Ray := Id.run do
  let V := prepare q (baseRate B q (if U=16 then 1 else 3))
  let mut out := #[]
  let mut total := 0
  for k in [:q+1] do
    let z := shiftedCost V P q U k
    total := total + binomial q k * z
    out := out.push z
  return out.push (Invoice.Fast.Draft.lower (total*2^196) (U*(64^q*2^320)))

theorem two_populations : 32-2*4 = (24:ℕ) ∧ 32-2*2 = (28:ℕ) := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan

-- 2026-12-19, Kasimir. Expose two rows of shifted-profile numerators as a deterministic proposal.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 380000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

elab "shiftBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated ++ src.getId
  let B ← Invoice.Fast.Draft.loadGrid name
  let L ← packedProfiles ``Book.atlasF1
  let P := (Array.range 8).map (fun n => if n=0 then #[] else profile L n)
  let a := totals B P q.getNat 16
  let b := totals B P q.getNat 32
  Pair54.Split.proofTable dst.getId [a.toList,b.toList]

theorem profile_count : (Finset.range 8).card = 8 := Finset.card_range _

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
