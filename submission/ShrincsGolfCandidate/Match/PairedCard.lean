import ShrincsGolfCandidate.Match.PairedGrossInvoice
import ShrincsGolfCandidate.Match.PairedGrossShelf
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Allocate the pair charge between two square roots by integer inequalities.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

def balance (w u v : ℕ) := Fixed.root (Fixed.crop v (w*u))

theorem balance_sq (w u v : ℕ) (h : 0 < v) :
    w*u ≤ v*(balance w u v * balance w u v) :=
  (Fixed.ceil_mul h _).trans (Nat.mul_le_mul_left _ (Fixed.root_sq _))

theorem balanced {w u v x y : ℕ} (a : 0 < u) (b : 0 < v)
    (h : balance w u v ≤ x) (g : balance w v u ≤ y) :
    w ≤ x*y := by
  have P := (balance_sq w u v b).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h))
  have Q := (balance_sq w v u a).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul g g))
  have R : w*w*(u*v) ≤ (x*y)*(x*y)*(u*v) := by
    calc
      _ = (w*u)*(w*v) := by ring
      _ ≤ (v*(x*x))*(u*(y*y)) := Nat.mul_le_mul P Q
      _ = _ := by ring
  have Z := Nat.le_of_mul_le_mul_right R (Nat.mul_pos a b)
  by_contra H
  exact Z.not_gt (Nat.mul_self_lt_mul_self (lt_of_not_ge H))

theorem assigned {w f g x y : ℕ}
    (h : 0 < f → 0 < g →
      balance (min (Fixed.root f * Fixed.root g) w) (Fixed.root f) (Fixed.root g) ≤ x)
    (k : 0 < f → 0 < g →
      balance (min (Fixed.root f * Fixed.root g) w) (Fixed.root g) (Fixed.root f) ≤ y) :
    f*g ≤ x*y*(x*y) ∨ w ≤ x*y := by
  have F := Fixed.root_sq f
  have G := Fixed.root_sq g
  by_cases a : 0 < f
  · by_cases b : 0 < g
    · have R := balanced (Nat.pos_of_mul_pos_right (a.trans_le F))
        (Nat.pos_of_mul_pos_right (b.trans_le G)) (h a b) (k a b)
      rcases min_le_iff.mp R with p|p
      · left
        refine (Nat.mul_le_mul F G).trans ?_
        rw [mul_mul_mul_comm]
        exact Nat.mul_le_mul p p
      exact Or.inr p
    have H : g = 0 := by omega
    simp [H]
  have H : f = 0 := by omega
  simp [H]

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Take the worst paired charge over all possible partner orders.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

def partners (r : Bool) (n : ℕ) (f : Prefix → ℕ → ℕ) :=
  maximum (n+1) fun a =>
    maximum (cond r (a+1) 1) fun x => f ⟨a,x⟩ (n-a)

theorem partners_ge (r : Bool) {k : Prefix} (w : ℕ) (f : Prefix → ℕ → ℕ)
    (h : k.first ≤ k.size) (e : r = false → k.first = 0) :
    f k w ≤ partners r (k.size+w) f := by
  let g (a : ℕ) := maximum (cond r (a+1) 1) fun x => f ⟨a,x⟩ (k.size+w-a)
  refine le_trans ?_ (maximum_ge g (by omega : k.size < k.size+w+1))
  have X : k.first < cond r (k.size+1) 1 := by
    cases r
    · simp [e rfl]
    exact Nat.lt_succ_of_le h
  have E := maximum_ge (fun x => f ⟨k.size,x⟩ (k.size+w-k.size)) X
  simpa [g] using E

def share (r : Bool) (n u v : ℕ) (f : Prefix → ℕ → ℕ)
    (g : Prefix → ℕ → ℕ) :=
  if n = 0 then 0
  else if v ≤ 8 then
    partners r n fun k w =>
      let a := Fixed.root u
      let b := Fixed.root (f k w)
      balance (min (a*b) (g k w)) a b
  else Fixed.root u

theorem share_ge (r : Bool) {k : Prefix} (w u v : ℕ)
    (f g : Prefix → ℕ → ℕ) (h : k.first ≤ k.size) (e : r = false → k.first = 0)
    (p : 0 < k.size+w) (small : v ≤ 8) :
    let a := Fixed.root u
    let b := Fixed.root (f k w)
    balance (min (a*b) (g k w)) a b ≤ share r (k.size+w) u v f g := by
  rw [share,if_neg p.ne',if_pos small]
  exact partners_ge _ w (fun l z =>
    let a := Fixed.root u
    let b := Fixed.root (f l z)
    balance (min (a*b) (g l z)) a b) h e

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Allocate both directed common-low charges and verify their large-count fallback.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

def divide (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2) (L J : Menu)
    (n : ℕ) (k : Prefix) (z u : ℕ) :=
  share r n (L.full k z u) (k.size+z+u)
    (fun l w => J.full l w (k.size+z+(u-n)))
    (fun l w => nearRow q r G i j k l z w (u-n))

def revDivide (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2) (L J : Menu)
    (n : ℕ) (l : Prefix) (w u : ℕ) :=
  share r n (J.full l w u) (l.size+w+u)
    (fun k z => L.full k z (l.size+w+(u-n)))
    (fun k z => nearRow q r G i j k l z w (u-n))

variable {q : ℕ} {r : Bool} {G : Group} {i j : Fin 2} {O L J : Menu}

def Parts (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2) (O L J : Menu) :=
  ∀ k l z w c, allowed q r k z (l.size+w+c) → allowed q r l w (k.size+z+c) →
    divide q r G i j L J (l.size+w) k z (l.size+w+c) ≤ O.left.close (l.size+w) k z (l.size+w+c) ∧
    revDivide q r G i j L J (k.size+z) l w (k.size+z+c) ≤ O.right.close (k.size+z) l w (k.size+z+c)

theorem Parts.large (h : Parts q r G i j O L J) (k l : Prefix) (z w c : ℕ)
    (a : allowed q r k z (l.size+w+c)) (b : allowed q r l w (k.size+z+c))
    (p : 0 < k.size+z) (u : 0 < l.size+w) (d : 8 < k.size+z+l.size+w+c) :
    sufficient L J k l z w c (neighbor O k l z w c) := by
  obtain ⟨A,B⟩ := h k l z w c a b
  rw [divide,share,if_neg u.ne',if_neg (by omega)] at A
  rw [revDivide,share,if_neg p.ne',if_neg (by omega)] at B
  unfold sufficient
  refine (Nat.mul_le_mul (Fixed.root_sq _) (Fixed.root_sq _)).trans ?_
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (Nat.mul_le_mul A B) (Nat.mul_le_mul A B)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify each small active pair by the two partner maxima.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)
variable {q : ℕ} {r : Bool} {G : Group} {i j : Fin 2} {O L J : Menu}

def Void (r : Bool) (M : Menu) :=
  ∀ k z c, k.first ≤ k.size → (r = false → k.first = 0) →
    k.size+z = 0 → M.full k z c = 0

theorem Parts.checked (h : Parts q r G i j O L J) (e : Void r L) (f : Void r J) :
    NearRules q r G i j O L J := by
  intro k l z w c a b
  by_cases p : 0 < k.size+z
  · by_cases u : 0 < l.size+w
    · by_cases d : 8 < k.size+z+l.size+w+c
      · exact Or.inl (h.large k l z w c a b p u d)
      obtain ⟨A,B⟩ := h k l z w c a b
      rw [divide,Nat.add_sub_cancel_left] at A
      rw [revDivide,Nat.add_sub_cancel_left] at B
      let F := L.full k z (l.size+w+c)
      let H := J.full l w (k.size+z+c)
      let U := Fixed.root F
      let V := Fixed.root H
      let W := nearRow q r G i j k l z w c
      have X : balance (min (U*V) W) U V ≤ O.left.close (l.size+w) k z (l.size+w+c) :=
        le_trans (share_ge r w F _ (fun t m => J.full t m (k.size+z+c))
          (fun t m => nearRow q r G i j k t z m c) b.2.1 b.2.2 u (by omega)) A
      have Y : balance (min (V*U) W) V U ≤ O.right.close (k.size+z) l w (k.size+z+c) :=
        le_trans (share_ge r z H _ (fun t m => L.full t m (l.size+w+c))
          (fun t m => nearRow q r G i j t l m w c) a.2.1 a.2.2 p (by omega)) B
      rw [mul_comm V U] at Y
      exact assigned (w := W) (f := F) (g := H) (fun _ _ => X) (fun _ _ => Y)
    left
    rw [sufficient,f _ _ _ b.2.1 b.2.2 (by omega),mul_zero]
    exact Nat.zero_le _
  left
  rw [sufficient,e _ _ _ a.2.1 a.2.2 (by omega),zero_mul]
  exact Nat.zero_le _

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Supply increasing distant prices and a zero empty-head condition.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two)

theorem maximum_mono {m n : ℕ} (f : ℕ → ℕ) (h : m ≤ n) :
    maximum m f ≤ maximum n f := by
  induction n with
  | zero =>
    have E : m = 0 := by omega
    rw [E]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with e|e
    · rw [e]
    exact (ih (Nat.le_of_lt_succ e)).trans (le_max_right _ _)

theorem max_map {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) :
    maximum n f ≤ maximum n g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact max_le_max (h n) ih

def risingPart (f : Rate) : Rate := fun k z c =>
  maximum (z+1) fun a => maximum (c+1) (f k a)

theorem rises (f : Rate) : rising (price one (risingPart f)) := by
  intro k j l i m hj hl
  refine Fixed.mono _ ?_
  refine le_trans (maximum_mono (fun a => maximum (l+1) (f k a))
    (Nat.succ_le_succ hj)) ?_
  exact max_map (fun a => maximum_mono (f k a) (Nat.succ_le_succ hl))

theorem rises_ge (f : Rate) (k : Prefix) (z c : ℕ) :
    f k z c ≤ risingPart f k z c :=
  (maximum_ge (f k z) (Nat.lt_succ_self _)).trans
    (maximum_ge (fun a => maximum (c+1) (f k a)) (Nat.lt_succ_self _))

theorem no_direct (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
    (i j : Fin 2) (f : Bool) (x c : ℕ) :
    sameRow q r B G i j f ⟨0,x⟩ 0 c = 0 := by
  cases r <;> simp [sameRow,panel,total,core,surplus,twice,direct,Fixed.priced,
    Fixed.crop] <;> rfl

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Define one simultaneous update of all directed prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
variable (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
  (D : Gradient) (U : Sides) (i j : Fin 2)

def placeholder : Column := ⟨fun _ _ _ => 0, fun _ _ _ _ => 0⟩

def seed : Menu := ⟨sameRow q r B G i j false,sameRow q r B G i j true,
  fun _ _ _ _ => 0,placeholder,placeholder⟩

def takeTwo (f : Fin 2 → ℕ) := max (f 0) (f 1)

theorem takeTwo_ge (f : Fin 2 → ℕ) (t : Fin 2) : f t ≤ takeTwo f := by
  fin_cases t
  · exact le_max_left _ _
  · exact le_max_right _ _

def update : Menu :=
  let localBook := fun s => seed q r B G s s
  { seed q r B G i j with
    group := sharedRow q r B G i j (localBook i) (localBook j)
    left := ⟨risingPart (distantRow q r D U.left i),fun n k z c =>
      takeTwo fun t => divide q r G i t (localBook i) (localBook t) n k z c⟩
    right := ⟨risingPart (distantRow q r D U.right j),fun n k z c =>
      takeTwo fun s => revDivide q r G s j (localBook s) (localBook j) n k z c⟩ }

theorem update_smooth : Smooth (update q r B G D U i j) :=
  ⟨rises _,rises _⟩

theorem update_void : Void r (update q r B G D U i j) := by
  rintro ⟨a,x⟩ z c _ _ h
  change a+z = 0 at h
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
  exact no_direct q r B G i j false x c

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify integer updates for either direction and either target order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
variable (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
  (D : Gradient) (U : Sides) (i j : Fin 2)

theorem update_parts :
    Parts q r G i j (update q r B G D U i j)
      (update q r B G D U i i) (update q r B G D U j j) := by
  intro k l z w c _ _
  let localBook := fun s => seed q r B G s s
  exact ⟨takeTwo_ge (fun t => divide q r G i t (localBook i) (localBook t)
      (l.size+w) k z (l.size+w+c)) j,
    takeTwo_ge (fun s => revDivide q r G s j (localBook s) (localBook j)
      (k.size+z) l w (k.size+z+c)) i⟩

theorem update_rules (H : Directions q D G U) :
    Rules q r B G i j (update q r B G D U i j)
      (update q r B G D U i i) (update q r B G D U j j) where
  same := by
    intro k z c _ f
    cases f <;> exact le_rfl
  group := fun _ _ _ _ _ _ => le_rfl
  near := (update_parts q r B G D U i j).checked (update_void q r B G D U i i)
    (update_void q r B G D U j j)
  far := ⟨D,U,H,fun _ _ _ _ => rises_ge _ _ _ _,fun _ _ _ _ => rises_ge _ _ _ _⟩

def measures (D : Gradient) (G : Group) : Sides :=
  ⟨fun i => prepare D (G i 0).left,fun j => prepare D (G 0 j).right⟩

theorem update_dir (E : Gradient) :
    Directions q E (update q r B G D U) (measures E (update q r B G D U)) :=
  ⟨fun _ _ => prepare_ok q E _ (rises _),fun _ _ => prepare_ok q E _ (rises _)⟩

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Launch integer iteration at the terminal price and pair the two orders.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 720000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (one two end1 end2)

def beginning : Menu :=
  let arm : Column := ⟨fun k _ _ => end1 k.size, fun _ k _ _ => end1 k.size⟩
  ⟨fun k _ _ => end2 k.size,fun _ _ _ => 0,
    fun k l _ _ => end1 k.size * end1 l.size,arm,arm⟩

theorem start_smooth : Smooth beginning :=
  ⟨fun _ _ _ _ _ _ _ => le_rfl,fun _ _ _ _ _ _ _ => le_rfl⟩

theorem start_offer : beginning.offer =
    startOffer (fun i => Fixed.val two (end2 i)) (fun i => Fixed.val one (end1 i)) := by
  have E : Fixed.one*Fixed.one = two := by decide +kernel
  have Z : Fixed.val two 0 = 0 := by simp [Fixed.val]
  unfold beginning Menu.offer startOffer Column.arm sharedCost price
  simp only [Fixed.mul, E, Z]

variable (q : ℕ) (B : (r : Bool) → Ranked.Library r) (D : Gradient) (A : Menu)

def odd : Group :=
  update q true (B true) (fun _ _ => A) D (measures D (fun _ _ => A))

def even : Menu :=
  update q false (B false) (odd q B D A) D (measures D (odd q B D A)) 0 0

theorem pair_rules (h : Smooth A) : Round q B A (odd q B D A) (even q B D A) where
  good := h
  odd i j := update_smooth q true _ _ D _ i j
  checked i j := update_rules q true _ _ D _ i j
    ⟨fun _ _ => prepare_ok q D _ h.1,fun _ _ => prepare_ok q D _ h.2⟩
  next := update_rules q false _ _ D _ 0 0 (update_dir ..)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-18, Kasimir. A common six-block witness covers every opening suffix.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

structure MiddleCert (q : ℕ) (Z : Offer) where
  d : ℕ → ℚ
  x : ℕ → ℚ
  rows : ℕ → Offer
  back : ℕ → Quotes
  begins : Begins q d x
  initial : rows 0 = startOffer d x
  layers : ∀ i < 6, Layer q (rows i) (back i) (rows (i+1))
  final : rows 6 = Z

variable {q : ℕ} {Z : Offer}

theorem MiddleCert.complete (C : MiddleCert q Z) (U : ℕ) :
    standing q U start Z := by
  have E (R : Fin 0 → ℕ) : standing q U R (C.rows 0) := by
    rw [C.initial]
    exact C.begins.price U R
  rw [← C.final]
  exact stacked C.rows C.back E 6 start (fun i => by unfold start; omega) C.layers

theorem MiddleCert.diagonal (C : MiddleCert q Z) (U : ℕ) (s t : Bool)
    (a : Marks q) (same : Prop) :
    walk U s t 6 start a a same ≤ cost (Z.both same) true (fun _ => 0) a :=
  (C.complete U s t).both _ _ _

theorem MiddleCert.group (C : MiddleCert q Z) (U : ℕ) (s t : Bool)
    {a b : Marks q} (h : relation 1 a b) :
    walk U s t 6 start a b False ≤ sharedPrice Z.group true (fun _ => 0) a b :=
  (C.complete U s t).group _ _ _ h

theorem MiddleCert.near (C : MiddleCert q Z) (U : ℕ) (s t : Bool)
    {a b : Marks q} (h : relation 2 a b) :
    walk U s t 6 start a b False ≤
      owns Z.left.close true (fun _ => 0) a b * owns Z.right.close true (fun _ => 0) b a :=
  (C.complete U s t).near _ _ _ h

theorem MiddleCert.far (C : MiddleCert q Z) (U : ℕ) (s t : Bool)
    {a b : Marks q} (h : relation 3 a b) :
    walk U s t 6 start a b False ≤
      cost Z.left.far true (fun _ => 0) a * cost Z.right.far true (fun _ => 0) b :=
  (C.complete U s t).far _ _ _ h

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify six paired layers by exact iteration from terminal prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 720000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
variable (q : ℕ) (B : (r : Bool) → Ranked.Library r)

def gradient (n : ℕ) : Gradient := if n = 0 then Gradient.unit else Gradient.main

def series : ℕ → Menu
  | 0 => beginning
  | n+1 => even q B (gradient n) (series n)

theorem series_smooth (n : ℕ) : Smooth (series q B n) := by
  cases n
  · exact start_smooth
  · exact update_smooth ..

def center : Menu := series q B 6

def certify : MiddleCert q (center q B).offer where
  d := fun i => Fixed.val Fixed.two (Fixed.end2 i)
  x := fun i => Fixed.val Fixed.one (Fixed.end1 i)
  rows := fun n => (series q B n).offer
  back := fun n => toQuotes (odd q B (gradient n) (series q B n))
  begins := Fixed.bounds q
  initial := start_offer
  layers n _ := (pair_rules q B (gradient n) _ (series_smooth q B n)).layer
  final := rfl

theorem certified (U : ℕ) : standing q U start (center q B).offer := (certify q B).complete U

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Monotone directed rounding for weighted integer sums.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
variable {d n m k : ℕ}

theorem enough (h : 0 < d) (e : n ≤ d*k) : crop d n ≤ k := by
  change (n+(d-1))/d ≤ k
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).mpr ?_)
  rw [Nat.succ_mul,Nat.mul_comm k d]
  omega

theorem exact_crop (h : 0 < d) (n : ℕ) : crop d (d*n) = n := by
  exact Nat.le_antisymm (enough h le_rfl) (Nat.le_of_mul_le_mul_left (ceil_mul h _) h)

theorem crop_mono (h : n ≤ m) : crop d n ≤ crop d m := Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem crop_le (h : 0 < d) (e : n ≤ k*m) : crop d n ≤ k*crop d m := by
  apply enough h
  refine e.trans ?_
  rw [Nat.mul_left_comm d k]
  exact Nat.mul_le_mul_left k (ceil_mul h _)

theorem roll_scale (n k : ℕ) {f g : ℕ → ℕ} (h : ∀ i, f i ≤ k*g i) :
    roll n f ≤ k*roll n g := by
  rw [roll_eq,roll_eq,mul_sum]
  exact sum_le_sum fun i _ => h i

theorem urn_scale (a n i k : ℕ) {f g : ℕ → ℕ} (h : ∀ i, f i ≤ k*g i) :
    urn a f n i ≤ k*urn a g n i := by
  induction n generalizing i with
  | zero => exact h _
  | succ n ih =>
    change a*urn a f n i + urn a f n (i+1) ≤ k*(a*urn a g n i + urn a g n (i+1))
    rw [mul_add k,mul_left_comm k a]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (ih _)

theorem urn_const (a n i k : ℕ) :
    urn a (fun _ => k) n i = (a+1)^n*k := by
  induction n generalizing i with
  | zero => simp [urn]
  | succ n ih =>
    change a*urn a (fun _ => k) n i + urn a (fun _ => k) n (i+1) = _
    rw [ih,ih,pow_succ]
    ring

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Expand the anonymous arrival law and reindex the triangular front sums.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Fixed

def coeff (m n k : ℕ) := n.choose k * m^(n-k)

theorem urn_expand (m n x : ℕ) (f : ℕ → ℕ) :
    urn m f n x = ∑ i ∈ range (n+1), coeff m n i * f (x+i) := by
  induction n generalizing x with
  | zero => simp [urn,coeff]
  | succ n ih =>
    change m*urn m f n x + urn m f n (x+1) = _
    rw [ih,ih,mul_sum,← sum_add_distrib]
    simp only [coeff,mul_assoc]
    rw [Ranked.bin_step]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,show n+1-(i+1)=n-i by omega,
      show x+(i+1)=x+1+i by omega,pow_succ]
    ring

theorem urn_zero (m n : ℕ) (f : ℕ → ℕ) :
    urn m f n 0 = ∑ i ∈ range (n+1), coeff m n i * f i := by
  simp only [urn_expand,zero_add]

theorem triangle (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), f i j) =
      ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i (k-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun k => ∑ i ∈ range (k+1), f i (k-i)),
      ← ih, sum_range_succ (fun i => f i (n+1-i))]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_self,Nat.add_sub_cancel_left,
      sum_range_one,← add_assoc]
    congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n+1+1-i=n+1-i+1 by omega,sum_range_succ]

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Dominate every priced triangular row by its anonymous arrival law.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
variable {n d : ℕ} {u : ℕ → ℕ} {w : ℕ → ℕ}

theorem round_bridge (h : 0 < d)
    (H : ∀ i ≤ n, 8^n*w i ≤ d * coeff 7 n i * u i) :
    crop d (∑ i ∈ range (n+1), w i) ≤ crop (8^n) (urn 7 u n 0) := by
  apply enough h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 8^n by positivity)
  rw [mul_left_comm _ d]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (ceil_mul (by positivity) _))
  rw [urn_zero,mul_sum,mul_sum]
  exact sum_le_sum fun i hi => (H i (Nat.le_of_lt_succ (mem_range.mp hi))).trans_eq
    (mul_assoc _ _ _)

theorem rear_bridge {f : ℕ → ℕ}
    (H : ∀ i ≤ n, 8^n*f i ≤ den*coeff 7 n i) (u : ℕ → ℕ → ℕ) :
    crop den (roll (n+1) fun i => f i*u i 0) ≤ freeCash true n u := by
  rw [roll_eq]
  refine round_bridge (by decide : 0 < den) (u := fun i => u i 0) ?_
  intro i hi
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (H i hi)

theorem front_bridge {f : ℕ → ℕ → ℕ}
    (H : ∀ i j, i+j ≤ n → 8^n*2^(i+j)*f i j ≤ den*coeff 7 n (i+j)*coeff 1 (i+j) i)
    (u : ℕ → ℕ → ℕ) :
    crop den (roll (n+1) fun i => roll (n+1-i) fun j => f i j*u (i+j) i) ≤
      freeCash false n u := by
  simp only [roll_eq]
  rw [triangle]
  refine round_bridge (by decide : 0 < den)
    (u := fun i => crop (2^i) (urn 1 (u i) i 0)) ?_
  intro k hk
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^k by positivity)
  rw [mul_left_comm _ (den * _)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (ceil_mul (by positivity) _))
  rw [urn_zero,← mul_assoc,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have X := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  have p := H i (k-i) (X.trans_le hk)
  rw [X] at p
  rw [X,mul_comm (2^k)]
  exact (mul_assoc _ _ _).symm.le.trans
    ((Nat.mul_le_mul_right _ p).trans_eq (mul_assoc _ _ _))

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check upper rows against anonymous arrivals above eight active labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 8800000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
open Pair54.Flow (force)

def draws (m n k : ℕ) := Nat.mul (Pair54.Flow.choose n k) (Nat.pow m (Nat.sub n k))

def checkLaw (e f : ℕ) :=
  all 4 fun h => force (Nat.add 9 h) fun n =>
    all (Nat.add n 1) fun a => force (Nat.sub n a) fun b =>
      (all (Nat.add a 1) fun x => force (Nat.sub a x) fun y =>
        all (Nat.add n 1) fun i =>
          Nat.ble (Nat.mul (8^n) (rear e f x y b i))
             (Nat.mul den (draws 7 n i))) &&
      (all (Nat.add n 1) fun i => all (Nat.sub (Nat.add n 1) i) fun j =>
        force (Nat.add i j) fun k =>
          Nat.ble (Nat.mul (Nat.mul (8^n) (2^k)) (front e f a b i j))
             (Nat.mul (Nat.mul den (draws 7 n k)) (draws 1 k i)))

theorem draws_eq (m n k : ℕ) : draws m n k = coeff m n k := by
  unfold draws coeff
  rw [Live.Radix.choose_eq]
  rfl

set_option maxRecDepth 8192
theorem singleA : checkLaw 8 0 = true := by decide +kernel
theorem singleB : checkLaw 9 0 = true := by decide +kernel
theorem bothAA : checkLaw 8 8 = true := by decide +kernel
theorem bothAB : checkLaw 8 9 = true := by decide +kernel
theorem bothBB : checkLaw 9 9 = true := by decide +kernel

theorem law_ok {e f : ℕ} (a : e = 8 ∨ e = 9) (b : f = 0 ∨ f = 8 ∨ f = 9) :
    checkLaw e f = true := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl|rfl
  · exact singleA
  · exact bothAA
  · exact bothAB
  · exact singleB
  · exact bothAB
  exact bothBB

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify uniform high-occupancy replacement in both directions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 580000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
variable {e f x a b : ℕ}

theorem reduced (r : Bool) (he : e = 8 ∨ e = 9) (hf : f = 0 ∨ f = 8 ∨ f = 9)
    (hx : x ≤ a) (hm : 8 < a+b) (u : ℕ → ℕ → ℕ) :
    priced r e f x a b u ≤ freeCash r (a+b) u := by
  rw [priced,if_neg (by omega : ¬(a = 0 ∧ b < 8))]
  by_cases h : a+b ≤ 12
  · rw [if_pos h]
    have w := all_true (law_ok he hf) (show a+b-9 < 4 by omega)
    simp only [Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,
      show 9+(a+b-9)=a+b by omega] at w
    have v := all_true w (show a < a+b+1 by omega)
    simp only [show a+b-a=b by omega,Bool.and_eq_true] at v
    cases r
    · simp only [Bool.false_eq_true,if_false]
      apply front_bridge
      intro i j hij
      have J := all_true v.2 (show i < a+b+1 by omega)
      have W := all_true (n := a+b+1-i) J
        (show j < a+b+1-i by omega)
      simpa only [draws_eq,Nat.ble_eq] using W
    simp only [if_true]
    apply rear_bridge
    intro i hi
    have W := all_true v.1 (Nat.lt_succ_of_le hx)
    simpa only [draws_eq,Nat.ble_eq] using all_true W (Nat.lt_succ_of_le hi)
  rw [if_neg h]

end Fixed

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Scale the single-row linear envelope over independent target owners.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Fixed
variable {u v : ℕ → ℕ → ℕ}

theorem scale_cost (r : Bool) (e f x a b k : ℕ) (h : ∀ i j, u i j ≤ k*v i j) :
    priced r e f x a b u ≤ k*priced r e f x a b v := by
  have E {p n m : ℕ} (e : n ≤ k*m) : p*n ≤ k*(p*m) := by
    rw [mul_left_comm k p]
    exact Nat.mul_le_mul_left _ e
  rw [priced,priced]
  by_cases z : a = 0 ∧ b < 8
  · simp [z]
  simp only [if_neg z]
  by_cases l : a+b ≤ 12
  · simp only [if_pos l]
    refine crop_le (by decide : 0 < den) ?_
    cases r <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact roll_scale _ _ fun _ => roll_scale _ _ fun _ => E (h _ _)
    · exact roll_scale _ _ fun _ => E (h _ _)
  simp only [if_neg l,freeCash]
  refine crop_le (by positivity) (urn_scale _ _ _ _ fun i => ?_)
  cases r
  · exact crop_le (k := k) (d := 2^i) (by positivity) (urn_scale _ _ _ _ (h i))
  · exact h i 0

end Fixed

namespace Invoice

theorem quote_scale (r : Bool) (s : Fin 2) (x a z k : ℕ)
    {u v : Prefix → ℕ} (h : ∀ j, u j ≤ k*v j) :
    quoteOne r s x a z u ≤ k*quoteOne r s x a z v :=
  Fixed.scale_cost _ _ _ _ _ _ _ (fun _ _ => h _)

theorem quote_product (r : Bool) (s t : Fin 2) (k l : Prefix) (z w m : ℕ)
    (u v : Prefix → ℕ) :
    quoteBoth r s t k l z w (fun p h => m*(u p*v h)) ≤
      m*(quoteOne r s k.first k.size z u * quoteOne r t l.first l.size w v) := by
  rw [mul_left_comm m, mul_comm (quoteOne r s _ _ _ u)]
  apply quote_scale
  intro p
  rw [mul_assoc,mul_comm (quoteOne _ _ _ _ _ _),← mul_assoc]
  exact quote_scale _ _ _ _ _ _ (fun i => by rw [mul_assoc])

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Terminal majorants and the constant corridor before the first turn.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (end1 end2)

theorem average_const (c n : ℕ) : average8 c (fun _ => n) = n := by
  rw [average8, Fixed.urn_const]
  exact Fixed.exact_crop (show 0 < 8^c by positivity) n

theorem peak_const (c n : ℕ) : peak c (fun _ => n) = 0 := by
  simp only [peak,Nat.sub_self,Nat.zero_mul]
  induction c with
  | zero => rfl
  | succ c ih =>
    change max (Fixed.crop (c+1) 0) _ = _
    have h : Fixed.crop (c+1) 0 = 0 := Nat.eq_zero_of_le_zero
      (Fixed.enough (by omega) (Nat.zero_le _))
    exact Nat.eq_zero_of_le_zero (max_le h.le ih.le)

theorem first_corridor (a b c d : ℕ) :
    corridor beginning a b c d =
      fun k l => 8*(end1 k.size * end1 l.size) := by
  funext k l
  unfold corridor bg mix beginning
  simp only [average_const,peak_const]
  ring

def initialRates : Rates :=
  ⟨fun k _ _ => end1 k.size, fun k _ _ => Fixed.root (end1 k.size * end1 k.size)⟩

def initialSides : Sides := ⟨fun _ => initialRates,fun _ => initialRates⟩

theorem unit_reduce (i n : ℕ) : Gradient.unit.reduce i n = n := by
  simp [Gradient.reduce,Gradient.unit,Fixed.crop]
  exact Nat.div_one _

theorem unit_boost (i n : ℕ) : Gradient.unit.boost i n = n := by
  simp [Gradient.boost,Gradient.unit,Fixed.crop]
  exact Nat.div_one _

theorem initial_major (q : ℕ) :
    Majorants q Gradient.unit beginning.left initialRates where
  far := start_smooth.1
  line := by
    intro k i d j e _ _ _
    simp [quoteLine,beginning,average_const,initialRates,unit_reduce]
  square := by
    intro k i d j e _ _ _
    simp [quoteSquare,beginning,average_const,initialRates,unit_reduce]

theorem initial_directions (q : ℕ) :
    Directions q Gradient.unit (fun _ _ => beginning) initialSides :=
  ⟨fun _ _ => initial_major q,fun _ _ => initial_major q⟩

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The terminal far price pays the whole common-low charge.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (end1 end2)

def finalRate (i : Fin 2) (k : Prefix) (z : ℕ) :=
  quoteOne true i k.first k.size z fun l => end1 l.size

def initialFar (q : ℕ) (i : Fin 2) :=
  risingPart (distantRow q true Gradient.unit initialSides.left i)

theorem sq_le {m n : ℕ} (h : m*m ≤ n*n) : m ≤ n := by
  by_contra H
  exact h.not_gt (Nat.mul_self_lt_mul_self (lt_of_not_ge H))

theorem final_square (q : ℕ) (i : Fin 2) (k : Prefix) (z c : ℕ) :
    8 * (finalRate i k z * finalRate i k z) ≤
      initialFar q i k z c * initialFar q i k z c := by
  have E := rises_ge (distantRow q true Gradient.unit initialSides.left i) k z c
  apply le_trans _ (Nat.mul_le_mul E E)
  simp only [distantRow, assess, if_true, initialSides, scalar, norm]
  unfold moved touched plain
  simp only [initialRates, unit_boost, average_const]
  apply le_trans _ (Fixed.root_sq _)
  let v (k : Prefix) := Fixed.root (end1 k.size * end1 k.size)
  have h : finalRate i k z ≤ quoteOne true i k.first k.size z v := by
    refine le_trans (quote_scale true i _ _ _ 1 (u := fun l => end1 l.size)
      (v := v) (fun j => ?_)) (one_mul _).le
    rw [one_mul]
    exact sq_le (Fixed.root_sq _)
  have W := Nat.mul_le_mul h h
  change 8 * (finalRate i k z * finalRate i k z) ≤
    quoteOne true i k.first k.size z v * quoteOne true i k.first k.size z v +
    6 * (finalRate i k z * finalRate i k z) + finalRate i k z * finalRate i k z
  omega

theorem final_double (q : ℕ) (i j : Fin 2) (k l : Prefix) (z w c d : ℕ) :
    8 * (finalRate i k z * finalRate j l w) ≤
      initialFar q i k z c * initialFar q j l w d := by
  apply sq_le
  calc
    _ = (8*(finalRate i k z * finalRate i k z)) *
          (8*(finalRate j l w * finalRate j l w)) := by ring
    _ ≤ _ := (Nat.mul_le_mul (final_square q i k z c) (final_square q j l w d)).trans_eq (by ring)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Initialize both distance classes with the common terminal price.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 580000
attribute [local instance 10] Classical.propDecidable

namespace Invoice
open Fixed (end1 end2)

variable (q : ℕ) (B : (r : Bool) → Ranked.Library r)

def prime (i j : Fin 2) : Menu :=
  let arm (s) : Column := ⟨initialFar q s,fun _ => initialFar q s⟩
  { update q true (B true) (fun _ _ => beginning) Gradient.unit initialSides i j with
    left := arm i
    right := arm j }

theorem prime_smooth (i j : Fin 2) : Smooth (prime q B i j) :=
  ⟨rises _,rises _⟩

theorem prime_near (i j : Fin 2) :
    NearRules q true (fun _ _ => beginning) i j (prime q B i j)
      (prime q B i i) (prime q B j j) := by
  intro k l z w c _ _
  right
  simp only [nearRow,panel,if_true,first_corridor]
  exact (quote_product true i j k l z w 8 (fun u => end1 u.size)
    (fun u => end1 u.size)).trans (final_double q i j k l z w _ _)

theorem prime_rules (i j : Fin 2) :
    Rules q true (B true) (fun _ _ => beginning) i j (prime q B i j)
      (prime q B i i) (prime q B j j) := by
  have H := update_rules q true (B true) _ Gradient.unit _ i j (initial_directions q)
  exact ⟨H.same,H.group,prime_near q B i j,H.far⟩

theorem prime_dir : Directions q Gradient.unit (prime q B)
    (measures Gradient.unit (prime q B)) :=
  ⟨fun _ _ => prepare_ok q _ _ (rises _),fun _ _ => prepare_ok q _ _ (rises _)⟩

def launch := update q false (B false) (prime q B) Gradient.unit
  (measures Gradient.unit (prime q B)) 0 0

theorem launch_round : Round q B beginning (prime q B) (launch q B) where
  good := start_smooth
  odd := prime_smooth q B
  checked := prime_rules q B
  next := update_rules _ _ _ _ _ _ 0 0 (prime_dir q B)

end Invoice

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Normalize indices throughout the two binomial background recurrences.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (roll urn prefixMax)

def draw (m : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) f
    (fun _ g i => Nat.add (Nat.mul m (g i)) (force (Nat.add i 1) g))

def scaleDown (h n : ℕ) :=
  Nat.shiftRight (Nat.add n (Nat.sub (Nat.shiftLeft 1 h) 1)) h

def average (f : ℕ → ℕ) (n i : ℕ) :=
  scaleDown (Nat.mul 3 n) (draw 7 f n i)

def tail (f : Rate) (d : ℕ) (k : Prefix) (i : ℕ) := average (f k i) d 0

def swept (f : Rate) (c d : ℕ) (k : Prefix) := average (tail f d k) c 0

theorem down_eq (h n : ℕ) : scaleDown h n = Fixed.crop (2^h) n := by
  change (n + ((1 <<< h) - 1)) >>> h = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
  rfl

theorem draw_eq (m : ℕ) (f : ℕ → ℕ) (n i : ℕ) : draw m f n i = urn m f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change m*draw m f n i + force (i+1) (draw m f n) =
      m*urn m f n i + urn m f n (i+1)
    rw [Live.Radix.force_eq,ih,ih]

theorem draw_shift (m : ℕ) (f : ℕ → ℕ) (n i j : ℕ) :
    urn m (fun x => f (i+x)) n j = urn m f n (i+j) := by
  simp only [Fixed.urn_expand,add_assoc]

theorem average_eq (f : ℕ → ℕ) (n i : ℕ) :
    average f n i = average8 n (fun t => f (i+t)) := by
  simp only [average,average8,down_eq,Nat.mul_eq,pow_mul,draw_eq,draw_shift,add_zero]
  rfl

theorem average_zero (f : ℕ → ℕ) (n : ℕ) : average f n 0 = average8 n f := by
  simp [average_eq]

theorem swept_eq (f : Rate) (c d : ℕ) (k : Prefix) :
    swept f c d k = bg f c d k := by
  unfold swept tail bg
  simp only [average_zero]

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A forced integer quote with a shared anonymous row beyond eight active visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (roll)

def fairPrice (f : Prefix → ℕ) (n : ℕ) :=
  scaleDown n (draw 1 (fun i => f ⟨n,i⟩) n 0)

def unknown (r : Bool) (n : ℕ) (f : Prefix → ℕ) :=
  average (cond r (fun i => f ⟨i,0⟩) (fairPrice f)) n 0

def quick0 (r : Bool) (e t : ℕ) (k : Prefix) (z : ℕ) (f : Prefix → ℕ) :=
  let a := k.size
  let x := k.first
  force (Nat.add a z) fun n =>
    cond (Nat.ble n 8)
      (cond (Nat.beq a 0 && Nat.ble z 7) 0
        (scaleDown 176 (cond r
          (roll (Nat.add n 1) fun i =>
            Nat.mul (Fixed.rear e t x (Nat.sub a x) z i) (f ⟨i,0⟩))
          (roll (Nat.add n 1) fun i => roll (Nat.sub (Nat.add n 1) i) fun j =>
            Nat.mul (Fixed.front e t a z i j) (force (Nat.add i j) fun l => f ⟨l,i⟩)))))
      (unknown r n f)

-- `Bool.rec` written out in place of `cond` and `&&`: one kernel unfolding per test instead of four.
def quick (r : Bool) (e t : ℕ) (k : Prefix) (z : ℕ) (f : Prefix → ℕ) :=
  let a := k.size
  let x := k.first
  force (Nat.add a z) fun n =>
    Bool.rec (motive := fun _ => ℕ) (unknown r n f)
      (Bool.rec (motive := fun _ => ℕ)
        (scaleDown 176 (Bool.rec (motive := fun _ => ℕ)
          (roll (Nat.add n 1) fun i => roll (Nat.sub (Nat.add n 1) i) fun j =>
            Nat.mul (Fixed.front e t a z i j) (force (Nat.add i j) fun l => f ⟨l,i⟩))
          (roll (Nat.add n 1) fun i =>
            Nat.mul (Fixed.rear e t x (Nat.sub a x) z i) (f ⟨i,0⟩)) r))
        0 (Bool.rec (motive := fun _ => Bool) false (Nat.ble z 7) (Nat.beq a 0)))
      (Nat.ble n 8)

theorem brec {α : Type} (c : Bool) (x y : α) : Bool.rec (motive := fun _ => α) y x c = cond c x y := by
  cases c <;> rfl

theorem quick_old : @quick = @quick0 := by
  funext r e t k z f
  simp only [quick, quick0, brec, Bool.cond_false_right]

theorem unknown_eq (r : Bool) (n : ℕ) (f : Prefix → ℕ) :
    unknown r n f = Fixed.freeCash r n (fun i j => f ⟨i,j⟩) := by
  cases r <;> simp only [unknown,average_zero,average8,cond_false,cond_true,
    Fixed.freeCash,Bool.false_eq_true,if_false,if_true]
  unfold fairPrice
  simp only [draw_eq,down_eq]

theorem quick_small (r : Bool) (e t : ℕ) (k : Prefix) (z : ℕ) (f : Prefix → ℕ)
    (h : k.size+z ≤ 8) :
    quick r e t k z f = Fixed.priced r e t k.first k.size z (fun i j => f ⟨i,j⟩) := by
  rw [quick_old]
  simp only [quick0,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,
    if_pos h,cond_eq_ite,Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq,
    show z ≤ 7 ↔ z < 8 by omega,Fixed.priced,if_pos (show k.size+z ≤ 12 by omega),down_eq]
  rfl

theorem quick_large (r : Bool) (e t : ℕ) (k : Prefix) (z : ℕ) (f : Prefix → ℕ)
    (h : 8 < k.size+z) : quick r e t k z f = unknown r (k.size+z) f := by
  rw [quick_old]
  simp [quick0,Live.Radix.force_eq,Nat.add_eq,cond_eq_ite,Nat.ble_eq,h.not_ge]

theorem quick_ge (r : Bool) {e t : ℕ} (he : e = 8 ∨ e = 9)
    (ht : t = 0 ∨ t = 8 ∨ t = 9) (k : Prefix) (z : ℕ) (f : Prefix → ℕ) (h : k.first ≤ k.size) :
    Fixed.priced r e t k.first k.size z (fun i j => f ⟨i,j⟩) ≤ quick r e t k z f := by
  rcases le_or_gt (k.size+z) 8 with m|m
  · exact (quick_small _ _ _ _ _ _ m).symm.le
  rw [quick_large _ _ _ _ _ _ m,unknown_eq]
  exact Fixed.reduced _ he ht h m _

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Triangular coordinates for a packed pair of active output populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
open Fixed (roll)

def width := 512
def radix : ℕ := 2^512

def c2 (n : ℕ) := Nat.div (Nat.mul n (Nat.add n 1)) 2
def c3 (n : ℕ) := Nat.div (Nat.mul (c2 n) (Nat.add n 2)) 3
def c4 (n : ℕ) := Nat.div (Nat.mul (c3 n) (Nat.add n 3)) 4

def offsetOf (r : Bool) (k l : Prefix) :=
  let n := Nat.add k.size l.size
  cond r (Nat.add (c2 n) k.size)
    (Nat.add (c4 n) (Nat.add (c3 (Nat.add k.size l.first)) (Nat.add (c2 k.size) k.first)))

def top (r : Bool) (n : ℕ) :=
  Nat.sub (cond r (c2 (Nat.add n 1)) (c4 (Nat.add n 1))) 1

def phases (r : Bool) (a : ℕ) := cond r 1 (Nat.add a 1)

def inside (r : Bool) (n : ℕ) (k l : Prefix) :=
  k.size+l.size ≤ n ∧ k.first < phases r k.size ∧ l.first < phases r l.size ∧
  offsetOf r k l ≤ top r n

def family (n : ℕ) (f : ℕ → Poly) : Poly :=
  (List.range n).flatMap f

def spread (r : Bool) (n : ℕ) (u : Coins) : Poly :=
  family (n+1) fun m => family (m+1) fun a =>
    family (phases r a) fun x => family (phases r (m-a)) fun y =>
      [((offsetOf r ⟨a,x⟩ ⟨m-a,y⟩,0),u ⟨a,x⟩ ⟨m-a,y⟩)]

theorem member {n i : ℕ} (h : i < n) {f : ℕ → Poly} {p : Point × ℕ}
    (m : p ∈ f i) : p ∈ family n f :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr h,m⟩

theorem included {r : Bool} {n : ℕ} {k l : Prefix} (h : inside r n k l) (u : Coins) :
    ((offsetOf r k l,0),u k l) ∈ spread r n u := by
  rcases k with ⟨a,x⟩
  rcases l with ⟨b,y⟩
  change a+b ≤ n ∧ x < phases r a ∧ y < phases r b ∧ _ at h
  refine member (Nat.lt_succ_of_le h.1)
    (member (show a < a+b+1 by omega) (member h.2.1 ?_))
  rw [show a+b-a=b by omega]
  exact member h.2.2.1 (List.mem_singleton_self _)

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Form one price word per background pair, retaining a carry certificate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
open Fixed (roll)
open Pair54.Flow (force)

def gatherAt (r : Bool) (n : ℕ) (u : Coins) :=
  roll (Nat.add n 1) fun m => roll (Nat.add m 1) fun a =>
    force (Nat.sub m a) fun b => roll (phases r a) fun x =>
      roll (phases r b) fun y => u ⟨a,x⟩ ⟨b,y⟩

def spreadWord (r : Bool) (n : ℕ) (u : Coins) :=
  gatherAt r n fun k l =>
    Nat.shiftLeft (u k l) (Nat.mul width (offsetOf r k l))

theorem family_coeff (n : ℕ) (f : ℕ → Poly) (g : Point → ℕ) :
    coeff (family n f) g = roll n (fun i => coeff (f i) g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [family,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,coeff_append]
    change coeff (family n f) g + coeff (f n) g = _
    rw [ih]
    rfl

theorem gather_eq (r : Bool) (n : ℕ) (u : Coins) (g : Point → ℕ) :
    coeff (spread r n u) g =
      gatherAt r n (fun k l => u k l * g (offsetOf r k l,0)) := by
  simp only [spread,family_coeff,gatherAt,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq]
  simp [coeff]

theorem spread_sum (r : Bool) (n : ℕ) (u : Coins) :
    total (spread r n u) = gatherAt r n u := by
  have E (P : Poly) : total P = coeff P (fun _ => 1) := by simp [total,coeff]
  simp [E,gather_eq]

theorem spread_word (r : Bool) (n : ℕ) (u : Coins) :
    packed radix (spread r n u) = spreadWord r n u := by
  simp only [packed,gather_eq,index,zero_mul,mul_zero,add_zero,spreadWord,radix,width]
  congr 1
  funext k l
  change _ = u k l <<< (512*offsetOf r k l)
  rw [Nat.shiftLeft_eq,pow_mul]

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read active-law records with a common-target projection and explicit range checks.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip

structure Row where
  r : Bool
  same : Bool
  n : ℕ
  x : ℕ
  y : ℕ

namespace Row
variable (R : Row)

def chosen (z : ℕ) := cond R.r
  (Nat.beq R.x (Nat.mod z 7) && Nat.beq R.y (Nat.mod (Nat.div z 7) 7)) true

def left (z : ℕ) : Prefix :=
  ⟨Nat.mod (Nat.div z 49) 7,cond R.r 0 (Nat.mod z 7)⟩

def right (z : ℕ) : Prefix :=
  cond R.same ⟨0,0⟩ ⟨Nat.div z 343,cond R.r 0 (Nat.mod (Nat.div z 7) 7)⟩

def use (u : Coins) : Coins := fun k l => u k (cond R.same ⟨0,0⟩ l)

def code (z : ℕ) := offsetOf R.r (R.left z) (R.right z)
def rank (z : ℕ) := Nat.sub (top R.r R.n) (R.code z)

def guard (z : ℕ) :=
  let k := R.left z
  let l := R.right z
  cond (R.chosen z) (Nat.ble (Nat.add k.size l.size) R.n &&
    Nat.ble (Nat.add k.first 1) (phases R.r k.size) &&
    Nat.ble (Nat.add l.first 1) (phases R.r l.size) &&
    Nat.ble (R.code z) (top R.r R.n)) true

def admitted (w : List ℕ) :=
  List.rec (motive := fun _ => Bool) true
    (fun z _ ok => ok && R.guard (Nat.land z 4095)) w

theorem unit_eq (u : Coins) (z : ℕ) :
    unit R.r R.x R.y (R.use u) z =
      cond (R.chosen z) (u (R.left z) (R.right z)) 0 := by
  rcases R with ⟨_|_,h,n,x,y⟩ <;> rfl

theorem guarded {z : ℕ} (h : R.guard z = true) (a : R.chosen z = true) :
    inside R.r R.n (R.left z) (R.right z) := by
  simp only [guard,a,cond_true,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

end Row
end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify integer convolution by multiplying one preprocessed word per active law.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip.Row
variable (R : Row)

def token (z : ℕ) := Nat.land z 4095
def weight (z : ℕ) := Nat.shiftRight z 12
def amount (z : ℕ) := cond (R.chosen (token z)) (weight z) 0

def imprint (w : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun z _ n =>
    Nat.add n (Nat.shiftLeft (R.amount z) (Nat.mul width (R.rank (token z))))) w

def grow (P : Poly) (w : List ℕ) :=
  List.rec (motive := fun _ => Poly) [] (fun z _ V =>
    V ++ translated (R.amount z) (R.rank (token z),0) P) w

theorem grow_mass (P : Poly) (w : List ℕ) :
    total (R.grow P w) ≤ massList w * total P := by
  induction w with
  | nil => simp [grow,total,massList]
  | cons z w ih =>
    change total (R.grow P w ++ translated (R.amount z) (R.rank (token z),0) P) ≤
      (massList w + weight z)*total P
    rw [total_append,total_shift,add_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (by unfold amount; cases R.chosen _ <;> simp))

theorem grow_pack (P : Poly) (w : List ℕ) :
    packed radix (R.grow P w) = R.imprint w * packed radix P := by
  induction w with
  | nil => simp [grow,packed,coeff,imprint]
  | cons z w ih =>
    change packed radix (R.grow P w ++ translated (R.amount z) (R.rank (token z),0) P) =
      (R.imprint w + (R.amount z <<< (512*R.rank (token z)))) * packed radix P
    rw [packed_append,packed_shift,ih,add_mul,Nat.shiftLeft_eq,pow_mul]
    simp only [index,mul_zero,add_zero,radix]

end Ranked.Strip.Row

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify that the selected convolution field covers every term of a sparse quotation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip.Row

theorem member_le {P : Poly} {k v : ℕ} (h : ((k,0),v) ∈ P) :
    v ≤ atPower P k := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    change v ≤ a.2 * (if k = index a.1 then 1 else 0) + atPower P k
    rcases List.mem_cons.mp h with e|e
    · subst a
      simp [index]
    exact le_trans (ih e) (Nat.le_add_left _ _)

variable (R : Row)

theorem one_growth {z : ℕ} (h : R.guard (token z) = true) (u : Coins) :
    weight z * unit R.r R.x R.y (R.use u) (token z) ≤
      atPower (translated (R.amount z) (R.rank (token z),0) (spread R.r R.n u))
        (top R.r R.n) := by
  rw [R.unit_eq]
  by_cases a : R.chosen (token z) = true
  · rw [a,cond_true]
    have H := R.guarded h a
    apply member_le
    refine List.mem_map.mpr ⟨_, included H u,?_⟩
    change ((R.rank (token z) + R.code (token z),0),R.amount z*_) = _
    have E : R.rank (token z) + R.code (token z) = top R.r R.n :=
      Nat.sub_add_cancel H.2.2.2
    rw [E,amount,a]
    rfl
  simp [a]

theorem dot_bound {w : List ℕ} (h : R.admitted w = true) (u : Coins) :
    dot R.r R.x R.y (R.use u) w ≤ atPower (R.grow (spread R.r R.n u) w) (top R.r R.n) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons z w ih =>
    change (R.admitted w && R.guard (token z)) = true at h
    obtain ⟨hp,hq⟩ := Bool.and_eq_true _ _ |>.mp h
    let P := spread R.r R.n u
    change dot R.r R.x R.y (R.use u) w + weight z * unit _ _ _ (R.use u) (token z) ≤
      atPower (R.grow P w ++ translated (R.amount z) (R.rank (token z),0) P) _
    rw [atPower,coeff_append]
    exact Nat.add_le_add (ih hp) (R.one_growth hq u)

end Ranked.Strip.Row

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price three displacements by a single multiplication and certify the carry bound.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip

def joined (P Q V : Poly) :=
  (P ++ translated 2 (0,0) Q) ++ translated 4 (0,0) V

def sum3 (x y z : ℕ) := Nat.add (Nat.add x (Nat.mul 2 y)) (Nat.mul 4 z)

theorem joined_total (P Q V : Poly) :
    total (joined P Q V) = total P + 2*total Q + 4*total V := by
  simp only [joined,total_append,total_shift]

theorem joined_word (P Q V : Poly) :
    packed radix (joined P Q V) = packed radix P + 2*packed radix Q + 4*packed radix V := by
  simp [joined,packed_append,packed_shift,index,add_assoc]

theorem joined_digit (P Q V : Poly) (k : ℕ) :
    atPower (joined P Q V) k = atPower P k + 2*atPower Q k + 4*atPower V k := by
  simp [joined,atPower,coeff_append,coeff_shift,offset,add_assoc]

def extract (p k : ℕ) :=
  Nat.land (Nat.shiftRight p (Nat.mul width k)) (Nat.sub radix 1)

theorem extract_eq (p k : ℕ) : extract p k = digit radix p k := by
  change p >>> (512*k) &&& (2^512 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

def read (r : Bool) (n : ℕ) (u : Coins) (word : ℕ) :=
  let v := gatherAt r n u
  cond (Nat.ble v (2^412)) (extract (Nat.mul word (spreadWord r n u)) (top r n))
    (Nat.mul (2^97) v)

theorem read_bound (r : Bool) (n : ℕ) (u : Coins) {word : ℕ} (P : Poly)
    (h : total P ≤ 2^97 * gatherAt r n u)
    (e : packed radix P = word * spreadWord r n u) :
    atPower P (top r n) ≤ read r n u word := by
  simp only [read]
  by_cases hv : gatherAt r n u ≤ 2^412
  · rw [Nat.ble_eq.mpr hv]
    change _ ≤ extract (word * spreadWord r n u) _
    rw [extract_eq,← e,unpack]
    exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left _ hv)) (by decide)
  rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hv)]
  exact (at_le _ _).trans h

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify one merged active-price word against all charged sparse rows.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip

structure Triple where
  a : List ℕ
  b : List ℕ
  c : List ℕ

namespace Row
variable (R : Row) (T : Triple)

def permitted := R.admitted T.a && R.admitted T.b && R.admitted T.c

def encode := sum3 (R.imprint T.a) (R.imprint T.b) (R.imprint T.c)

def strikes (u : Coins) :=
  let f := dot R.r R.x R.y (R.use u)
  f T.a + 2*f T.b + 4*f T.c

theorem cover (u : Coins) (h : R.permitted T = true)
    (a : total (decode T.a) ≤ 2^94) (b : total (decode T.b) ≤ 2^94)
    (c : total (decode T.c) ≤ 2^94) :
    R.strikes T u ≤ read R.r R.n u (R.encode T) := by
  let P := spread R.r R.n u
  let F := R.grow P
  simp only [permitted,Bool.and_eq_true] at h
  refine le_trans ?_ (read_bound _ _ _ (joined (F T.a) (F T.b) (F T.c)) ?_ ?_)
  · rw [joined_digit]
    exact Nat.add_le_add (Nat.add_le_add (R.dot_bound h.1.1 u)
      (Nat.mul_le_mul_left 2 (R.dot_bound h.1.2 u))) (Nat.mul_le_mul_left 4 (R.dot_bound h.2 u))
  · rw [joined_total,← spread_sum]
    have H (w) (m : total (decode w) ≤ 2^94) : total (F w) ≤ 2^94 * total P :=
      (R.grow_mass P w).trans (Nat.mul_le_mul_right _ ((massList_eq w).trans_le m))
    have ka := H _ a
    have kb := H _ b
    have kc := H _ c
    change total (F T.a) + 2*total (F T.b) + 4*total (F T.c) ≤ 2^97*total P
    omega
  · simp only [joined_word,F,grow_pack,P,spread_word,encode,sum3,Nat.add_eq,Nat.mul_eq]
    ring

end Row
end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Consolidate three rational charges with a seven-unit ceiling allowance.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
open Fixed (crop)

theorem crop_bound (d x : ℕ) : d*crop d x ≤ x + d := by
  change d*((x+(d-1))/d) ≤ _
  exact (Nat.mul_div_le _ _).trans (by omega)

theorem combine_cost {d a b c v : ℕ} (h : a+2*b+4*c ≤ v) :
    crop d a + 2*crop d b + 4*crop d c ≤ crop d v + 7 := by
  by_cases hd : 0 < d
  · apply Nat.le_of_mul_le_mul_left _ hd
    have H := Fixed.ceil_mul hd v
    have A := crop_bound d a
    have B := crop_bound d b
    have C := crop_bound d c
    rw [mul_add,mul_add,mul_add,mul_left_comm d 2,mul_left_comm d 4,mul_comm d 7]
    omega
  rw [show d = 0 by omega]
  have E (i) : crop 0 i = 0 := Nat.div_zero _
  simp [E]

namespace Row
variable (R : Row) (T : Triple) (c : List Kind)

def fee (u : Coins) :=
  let f := quote R.r R.x R.y c (R.use u)
  f T.a + 2*f T.b + 4*f T.c

def entry (r : Bool) (n div word : ℕ) (u : Coins) :=
  Nat.add (crop div (read r n u word)) 7

theorem quote_le (u : Coins) (h : R.permitted T = true)
    (a : total (decode T.a) ≤ 2^94) (b : total (decode T.b) ≤ 2^94)
    (m : total (decode T.c) ≤ 2^94) :
    R.fee T c u ≤ entry R.r R.n (divisor R.r c R.x R.y) (R.encode T) u :=
  combine_cost (R.cover T u h a b m)

end Row
end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compile active-law packets with their divisors and triangular indices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)

abbrev Data := List (List ℕ)

def fifth (n : ℕ) := Nat.div (Nat.mul (c4 n) (Nat.add n 4)) 5

def part (s t : Fin 2) (axis : ℕ) := 4*axis+2*s.val+t.val

def firstSlot (n a x : ℕ) := c3 n + c2 a + x

def pairSlot (n a b x y : ℕ) := fifth n + c4 (a+b) + c3 (a+y) + c2 a + x

def cell (V : Data) (s t : Fin 2) (axis slot : ℕ) :=
  force (part s t axis) fun i => force slot fun j => fetch (fetch V i []) j 0

def topWord (v : ℕ) := Nat.shiftRight v 128
def baseWord (v : ℕ) := Nat.land v (2^128-1)

-- The packed word stays an unevaluated cell term here: a forced literal would give
-- every cell the same kernel cache hash (Nat literals hash by their low 64 bits, which are zero).
def cost (r : Bool) (n v : ℕ) (u : Coins) :=
  Row.entry r n (baseWord v) (topWord v) u

def test (R : Row) (T : Triple) (cs : List Kind) (v : ℕ) :=
  R.permitted T &&
    Nat.beq (baseWord v) (divisor R.r cs R.x R.y) &&
    Nat.beq (topWord v) (R.encode T)

theorem cost_le (R : Row) (T : Triple) (cs : List Kind) (u : Coins) {v : ℕ}
    (h : test R T cs v = true) (a : total (decode T.a) ≤ 2^94)
    (b : total (decode T.b) ≤ 2^94) (c : total (decode T.c) ≤ 2^94) :
    R.fee T cs u ≤ cost R.r R.n v u := by
  simp only [test,Bool.and_eq_true,Nat.beq_eq] at h
  rw [cost,h.1.2,h.2]
  exact R.quote_le T cs u h.1.1 a b c

variable {r : Bool}

def first (B : Library r) (s t : Fin 2) (a z : ℕ) : Triple :=
  ⟨B.same1.pick s t a z,B.same2.pick s t a z,B.same4.pick s t a z⟩

def shared (B : Library r) (s t : Fin 2) (a b z : ℕ) : Triple :=
  ⟨B.two0.pick s t a b z,[],[]⟩

def separate (B : Library r) (s t : Fin 2) (a b z : ℕ) : Triple :=
  ⟨B.two1.pick s t a b z,B.two2.pick s t a b z,B.two4.pick s t a b z⟩

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all compiled active-law headers by occupancy class.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
open Fixed (all all_true)
variable {r : Bool} (B : Library r) (V : Data)

def cycles (r : Bool) (a : ℕ) := cond r (a+1) 1

def singleTest (s t : Fin 2) (a z x : ℕ) :=
  test ⟨r,false,a+z,x,x⟩ (first B s t a z) (jointLine 0 a a z)
    (cell V s t 0 (firstSlot (a+z) a x))

def twinTest (s t : Fin 2) (a b z x y : ℕ) :=
  let n := a+b+z
  let row := pairSlot n a b x y
  let cs := jointLine 1 a b (b+z)
  test ⟨r,true,n,x,y⟩ (shared B s t a b z) cs (cell V s t 1 row) &&
    test ⟨r,false,n,x,y⟩ (separate B s t a b z) cs (cell V s t 2 row)

def singleCheck (s t : Fin 2) :=
  all 6 fun i => all (6-i) fun z =>
    all (cycles r (i+1)) fun x => singleTest B V s t (i+1) z x

def twinCheck (s t : Fin 2) :=
  all 3 fun i => all (3-i) fun j => all (3-i-j) fun z =>
    all (cycles r (i+1)) fun x => all (cycles r (j+1)) fun y =>
      twinTest B V s t (i+1) (j+1) z x y

structure Checked : Prop where
  single : ∀ s t, singleCheck B V s t = true
  twin : ∀ s t, twinCheck B V s t = true

variable {B V}
theorem Checked.first (h : Checked B V) (s t : Fin 2) {a z x : ℕ}
    (ha : 0 < a) (hn : a+z ≤ 6) (hx : x < cycles r a) :
    singleTest B V s t a z x = true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have H := all_true (h.single s t) (show i < 6 by omega)
  have J := all_true H (show z < 6-i by omega)
  exact all_true J hx

theorem Checked.pair (h : Checked B V) (s t : Fin 2) {a b z x y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hn : a+b+z ≤ 4)
    (hx : x < cycles r a) (hy : y < cycles r b) :
    twinTest B V s t a b z x y = true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have H := all_true (h.twin s t) (show i < 3 by omega)
  have J := all_true H (show j < 3-i by omega)
  have K := all_true J (show z < 3-i-j by omega)
  have X := all_true K hx
  exact all_true X hy

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify fast quotation by packed headers for same and distinct active groups.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
variable {r : Bool} {B : Library r} {V : Data}

def billA (r : Bool) (V : Data) (s t : Fin 2) (x a z : ℕ) (u : Coins) :=
  cost r (a+z) (cell V s t 0 (firstSlot (a+z) a x)) u

def billB (r : Bool) (V : Data) (s t : Fin 2) (x y a b z : ℕ) (u v : Coins) :=
  let n := a+b+z
  let row := pairSlot n a b x y
  Nat.add (cost r n (cell V s t 1 row) v) (cost r n (cell V s t 2 row) u)

theorem Checked.billA_le (H : Checked B V) (s t : Fin 2)
    {x a z : ℕ} (u : Coins) (ha : 0 < a) (hn : a+z ≤ 6) (hx : x < cycles r a) :
    billSame B s t x a z u ≤ billA r V s t x a z u :=
  cost_le _ _ _ u (H.first s t ha hn hx)
    (B.same1.valid s t (by decide) ha hn).1 (B.same2.valid s t (by decide) ha hn).1
    (B.same4.valid s t (by decide) ha hn).1

theorem Checked.billB_le (H : Checked B V) (s t : Fin 2)
    {x y a b z : ℕ} (u : Coins) (v : Prefix → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hn : a+b+z ≤ 4)
    (hx : x < cycles r a) (hy : y < cycles r b) :
    billTwo B s t x y a b z u (fun k _ => v k) ≤
      billB r V s t x y a b z u (fun k _ => v k) := by
  have K := H.pair s t ha hb hn hx hy
  simp only [twinTest,Bool.and_eq_true] at K
  refine Nat.add_le_add (le_trans ?_ (cost_le _ _ _ (fun k _ => v k) K.1
    (B.two0.valid s t ha hb hn).1 (Nat.zero_le _) (Nat.zero_le _)))
    (cost_le _ _ _ u K.2 (B.two1.valid s t ha hb hn).1 (B.two2.valid s t ha hb hn).1
      (B.two4.valid s t ha hb hn).1)
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Price one directed order pair and its unrestricted fallback in integer units.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (roll)
open Ranked.Strip (Data Checked cycles billA billB)

def faces (r : Bool) (f : Prefix → ℕ) :=
  cond r (fun i => f ⟨i,0⟩) (fairPrice f)

theorem faces_eq (r : Bool) (f : Prefix → ℕ) : faces r f = Ranked.coinPrice r f := by
  funext i
  cases r <;> simp only [faces,cond_true,cond_false,Ranked.coinPrice,Bool.false_eq_true,
    if_true,if_false,fairPrice,down_eq,draw_eq]

def anonymous (r : Bool) (n : ℕ) (f g : Prefix → ℕ) :=
  scaleDown (Nat.mul 3 n) (roll (Nat.add n 1) fun i =>
    force (Nat.sub n i) fun d =>
      Nat.mul (Nat.mul (Pair54.Flow.choose n i) (faces r f i)) (draw 6 (faces r g) d 0))

theorem anonymous_eq (r : Bool) (n : ℕ) (f g : Prefix → ℕ) :
    anonymous r n f g = Ranked.unpriced r n f g := by
  simp only [anonymous,Ranked.unpriced,Ranked.tri,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,
    zero_add,down_eq,faces_eq,draw_eq,pow_mul]
  rfl

def fee (r : Bool) (s t : Fin 2) (k : Prefix) (z c d : ℕ) (f : Rate) :=
  quick r (energy s false) (energy t false) k z (swept f c d)

def side (M : Menu) (c d : ℕ) : Ranked.Coins := fun k l =>
  Nat.mul (swept M.left.far c d k) (swept M.right.far c d l)

theorem side_eq (M : Menu) (c d : ℕ) : side M c d = away M c d := by
  funext k l
  simp only [side,away,swept_eq,Nat.mul_eq]

theorem fee_ge (r : Bool) (s t : Fin 2) (k : Prefix) (z c d : ℕ) (f : Rate)
    (h : k.first ≤ k.size) :
    direct r s t k.first k.size z c d f ≤ fee r s t k z c d f := by
  have E : swept f c d = bg f c d := funext (swept_eq f c d)
  rw [fee,E]
  exact quick_ge _ (order_range _ _) (.inr (order_range _ _)) _ _ _ h

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Accelerated joint quotation for one common active group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (Data Checked cycles billA billB)

def excess (r : Bool) (G : Group) (s t : Fin 2) (k : Prefix) (z c d : ℕ) :=
  let f (i) := fee r i i k z c d (G i i).full
  scaleDown 1 (Nat.mul 7 (Nat.add (f s) (f t)))

def extra (r : Bool) (V : Ranked.Strip.Data) (G : Group) (s t : Fin 2) (k : Prefix) (z c d : ℕ) :=
  let n := k.size+z
  let M := G s t
  if n ≤ 6 then
    if k.size = 0 then excess r G s t k z c d
    else billA r V s t k.first k.size z (side M c d)
  else
    min (excess r G s t k z c d)
        (7 * anonymous r n (swept M.left.far c d) (swept M.right.far c d))

theorem excess_ge (r : Bool) (G : Group) (s t : Fin 2) (k : Prefix) (z c d : ℕ)
    (h : k.first ≤ k.size) :
    twice r G s t k.first k.size z c d ≤ excess r G s t k z c d := by
  simp only [twice,excess,down_eq]
  exact Fixed.crop_mono (Nat.mul_le_mul_left 7
    (Nat.add_le_add (fee_ge _ _ _ _ _ _ _ _ h) (fee_ge _ _ _ _ _ _ _ _ h)))

variable {r : Bool} {V : Ranked.Strip.Data} {B : Ranked.Library r}

theorem extra_ge (H : Ranked.Strip.Checked B V) (G : Group) (s t : Fin 2) (k : Prefix) (z c d : ℕ)
    (h : k.first ≤ k.size) (hx : k.first < cycles r k.size) :
    surplus r B G s t k.first k.size z c d ≤ extra r V G s t k z c d := by
  simp only [surplus,extra,side_eq,anonymous_eq]
  by_cases hn : k.size+z ≤ 6
  · rw [if_pos hn,if_pos hn]
    by_cases ha : k.size = 0
    · rw [if_pos ha,if_pos ha]
      exact excess_ge _ _ _ _ _ _ _ _ h
    rw [if_neg ha,if_neg ha]
    exact H.billA_le _ _ _ (by omega) hn hx
  rw [if_neg hn,if_neg hn,
    show swept (G s t).left.far c d = bg (G s t).left.far c d from funext (swept_eq _ _ _),
    show swept (G s t).right.far c d = bg (G s t).right.far c d from funext (swept_eq _ _ _)]
  exact min_le_min (excess_ge _ _ _ _ _ _ _ _ h) le_rfl

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify a compact full or off-diagonal row in either half of the transfer.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (Data Checked cycles)

def score (q : ℕ) (r : Bool) (V : Ranked.Strip.Data) (G : Group)
    (i j : Fin 2) (f : Bool) : Rate := fun k z c =>
  force (Nat.sub (Nat.sub (Nat.sub q k.size) z) c) fun d =>
    panel r i j fun s t =>
      Nat.add (fee r s t k z c d ((G s t).choose f)) (extra r V G s t k z c d)

theorem panel_mono (r : Bool) (i j : Fin 2) {f g : PairFn ℕ}
    (h : ∀ s t, f s t ≤ g s t) : panel r i j f ≤ panel r i j g := by
  cases r
  · exact Fixed.crop_mono (d := 4) (Nat.add_le_add (Nat.add_le_add (h 0 0) (h 0 1))
      (Nat.add_le_add (h 1 0) (h 1 1)))
  exact h i j

theorem cycles_lt {q : ℕ} {r : Bool} {k : Prefix} {z c : ℕ}
    (h : allowed q r k z c) : k.first < cycles r k.size := by
  cases r
  · exact (h.2.2 rfl).trans_lt Nat.zero_lt_one
  exact Nat.lt_succ_of_le h.2.1

theorem score_ge {r : Bool} {V : Ranked.Strip.Data} {B : Ranked.Library r}
    (q : ℕ) (H : Ranked.Strip.Checked B V) (G : Group) (i j : Fin 2) (f : Bool)
    (k : Prefix) (z c : ℕ) (h : allowed q r k z c) :
    sameRow q r B G i j f k z c ≤ score q r V G i j f k z c := by
  rw [sameRow,score,Live.Radix.force_eq]
  refine panel_mono _ _ _ (fun s t => ?_)
  exact Nat.add_le_add (fee_ge _ _ _ _ _ _ _ _ h.2.1)
    (extra_ge H _ _ _ _ _ _ _ h.2.1 (cycles_lt h))

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the compact row for two disjoint active populations.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (Data Checked cycles billB)

def jointScore (r : Bool) (V : Ranked.Strip.Data) (s t : Fin 2) (k l : Prefix)
    (z c d : ℕ) (M : Menu) :=
  billB r V s t k.first l.first k.size l.size z (side M c d)
    (fun p _ => swept M.full c d p)

def sharedScore (q : ℕ) (r : Bool) (V : Ranked.Strip.Data) (G : Group)
    (i j : Fin 2) : PairRate := fun k l z c =>
  force (Nat.sub (Nat.sub (Nat.sub (Nat.sub q k.size) l.size) z) c) fun d =>
    panel r i j fun s t => jointScore r V s t k l z c d (G s t)

theorem joint_ge {r : Bool} {V : Ranked.Strip.Data} {B : Ranked.Library r}
    (H : Ranked.Strip.Checked B V) (s t : Fin 2) (k l : Prefix) (z c d : ℕ) (M : Menu)
    (a : 0 < k.size) (b : 0 < l.size) (n : k.size+l.size+z ≤ 4)
    (x : k.first < cycles r k.size) (y : l.first < cycles r l.size) :
    joint r B s t k.first l.first k.size l.size z c d M ≤ jointScore r V s t k l z c d M := by
  simp only [joint,jointScore,side_eq,swept_eq]
  exact H.billB_le _ _ _ (bg M.full c d) a b n x y

theorem shared_ge {r : Bool} {V : Ranked.Strip.Data} {B : Ranked.Library r}
    (q : ℕ) (H : Ranked.Strip.Checked B V) (G : Group) (i j : Fin 2) (L J : Menu)
    (k l : Prefix) (z c : ℕ) (h : allowed q r k (l.size+z) c)
    (p : allowed q r l (k.size+z) c) (a : 0 < k.size) (b : 0 < l.size)
    (n : k.size+l.size+z ≤ 4) :
    sharedRow q r B G i j L J k l z c ≤ sharedScore q r V G i j k l z c := by
  simp only [sharedRow,if_pos (show 0 < k.size ∧ 0 < l.size ∧ k.size+l.size+z ≤ 4 from ⟨a,b,n⟩),
    sharedScore,Live.Radix.force_eq]
  refine (min_le_right _ _).trans (panel_mono _ _ _ fun _ _ => ?_)
  exact joint_ge H _ _ _ _ _ _ _ _ a b n (cycles_lt h) (cycles_lt p)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A fixed-depth exact bit-length calculation for the integer root proposal.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)

def bisect (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => j) fun k g j =>
    force (Nat.add j (Nat.shiftLeft 1 k)) fun i =>
      Bool.rec (motive := fun _ => ℕ) (g j) (g i) (Nat.ble (Nat.shiftLeft 1 i) n)

theorem bisect_eq (n : ℕ) (hn : n ≠ 0) (k j : ℕ)
    (lo : j ≤ Nat.log2 n) (hi : Nat.log2 n < j + 2^k) :
    bisect n k j = Nat.log2 n := by
  induction k generalizing j with
  | zero =>
    change j = _
    rw [pow_zero] at hi
    omega
  | succ k ih =>
    change force (j+(1 <<< k)) (fun i =>
      Bool.rec (motive := fun _ => ℕ) (bisect n k j) (bisect n k i) (Nat.ble (1 <<< i) n)) = _
    simp only [Live.Radix.force_eq,brec,Nat.shiftLeft_eq,one_mul,cond_eq_ite,Nat.ble_eq]
    rw [pow_succ] at hi
    by_cases h : 2^(j+2^k) ≤ n
    · rw [if_pos h]
      have h' := mt (Nat.log2_lt hn).mp (Nat.not_lt.mpr h)
      exact ih _ (by omega) (by omega)
    rw [if_neg h]
    exact ih _ lo ((Nat.log2_lt hn).mpr (lt_of_not_ge h))

def fastLog (n : ℕ) :=
  cond (Nat.ble n (2^1024-1)) (bisect n 10 0) (Nat.log2 n)

theorem fastLog_eq (n : ℕ) : fastLog n = Nat.log2 n := by
  by_cases z : n = 0
  · subst n
    decide +kernel
  simp only [fastLog,cond_eq_ite,Nat.ble_eq]
  split
  · exact bisect_eq n z _ _ (by omega) ((Nat.log2_lt z).mpr (by norm_num; omega))
  rfl

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A ten-test seed for the existing verified integer root.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 330000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)

def guess (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ)
    (Nat.shiftLeft 1 (Nat.add (Nat.div (fastLog n) 2) 1))
    (fun _ x => Nat.div (Nat.add x (Nat.div n x)) 2) 9

def root (n : ℕ) :=
  let p := guess n
  let z := cond (Nat.ble n (Nat.mul p p)) p (Nat.add p 1)
  cond (Nat.ble n (Nat.mul z z)) z n

theorem guess_eq (n : ℕ) : guess n = Fixed.proposal n := by
  rw [guess,fastLog_eq]
  rfl

theorem root_eq (n : ℕ) : root n = Fixed.root n := by
  rw [root,guess_eq]
  rfl

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check a square majorant by comparing one scaled second moment.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (one two)

structure Reserve (q : ℕ) (D : Gradient) (C : Column) (A : Rates) : Prop where
  far : rising (price one C.far)
  line : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    bin e (fun t => price one C.far k i (j+t)) ≤ Fixed.val one (A.line k i d) * D.ratio^j
  square : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    bin e (fun t => price one (C.close j) k i (j+t)^2) ≤
      (Fixed.val one (A.square k i d) * D.ratio^j)^2

variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}

def Reserve.outlook (h : Reserve q D C A) (r : Bool) : Forecast q r where
  slope := D.ratio
  far := price one C.far
  close := fun j => price one (C.close j)
  line := price one A.line
  square := price one A.square
  ge := D.one_le
  mono := h.far
  far_nn := price_nn _ _
  line_nn := price_nn _ _
  square_nn := price_nn _ _
  major := h.line
  major_sq := h.square

theorem standard (h : Majorants q D C A) : Reserve q D C A :=
  ⟨h.far,(h.outlook true).major,(h.outlook true).major_sq⟩

def squared (C : Column) (k : Prefix) (i j : ℕ) (t : ℕ) :=
  let v := C.close j k i t
  v*v

def highCost (D : Gradient) (C : Column) (k : Prefix) (i j e : ℕ) :=
  D.reduce (j+j) (average (squared C k i j) e j)

theorem high_ok (D : Gradient) (C : Column) (k : Prefix) (i j e z : ℕ)
    (h : highCost D C k i j e ≤ z*z) :
    bin e (fun t => price one (C.close j) k i (j+t)^2) ≤
      (Fixed.val one z * D.ratio^j)^2 := by
  let v := average (squared C k i j) e j
  have E : bin e (fun t => price one (C.close j) k i (j+t)^2) ≤ Fixed.val two v := by
    unfold v
    rw [average_eq]
    refine avg_bound _ _ fun t _ => ?_
    rw [sq,squared,← Fixed.double]
    exact le_rfl
  refine E.trans ((D.reduce_ok (j+j) v two).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (Fixed.mono _ h) (pow_nonneg D.positive _)) ?_
  rw [← Fixed.double,pow_add,sq]
  exact le_of_eq (by ring)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the integer root once after maximizing across the joint arrivals.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (one two prefixMax)
open Pair54.Flow (force)

def ceiling (f : ℕ → ℕ → ℕ) (d : ℕ) :=
  prefixMax (Nat.add d 1) fun n => prefixMax (Nat.add n 1) fun j =>
    force (Nat.sub n j) (f j)

theorem ceiling_ge (f : ℕ → ℕ → ℕ) (d j e : ℕ) (h : j+e ≤ d) :
    f j e ≤ ceiling f d := by
  unfold ceiling
  simp only [Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq]
  refine le_trans ?_ (Fixed.le_max (f := fun n => prefixMax (n+1) fun j => f j (n-j))
    (show j+e < d+1 by omega))
  exact le_trans (le_of_eq (by simp))
    (Fixed.le_max (f := fun b => f b (j+e-b)) (show j < j+e+1 by omega))

def lineCost (D : Gradient) (C : Column) (k : Prefix) (i j e : ℕ) :=
  D.reduce j (average (C.far k i) e j)

def reserves (D : Gradient) (C : Column) : Rates :=
  ⟨fun k i => ceiling (lineCost D C k i),fun k i d => root (ceiling (highCost D C k i) d)⟩

theorem reserves_ok (q : ℕ) (D : Gradient) (C : Column) (h : rising (price one C.far)) :
    Reserve q D C (reserves D C) where
  far := h
  line k i d j e _ _ hd := by
    refine le_trans (quoteLine_ok D C k i j e) ?_
    have H := ceiling_ge (lineCost D C k i) d j e hd
    rw [lineCost,average_eq] at H
    exact mul_le_mul_of_nonneg_right (Fixed.mono _ H) (pow_nonneg D.positive _)
  square k i d j e _ _ hd := by
    apply high_ok
    simp only [reserves,root_eq]
    exact (ceiling_ge _ d j e hd).trans (Fixed.root_sq _)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the three forecast prices using one normalized background recurrence.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (one two)
open Live (Pop)

def ordinary (A : Rates) (c d : ℕ) (k : Prefix) :=
  average (fun i => A.line k i d) c 0

def shifted (D : Gradient) (A : Rates) (n c d : ℕ) (k : Prefix) :=
  D.boost (Nat.sub n k.size) (ordinary A c d k)

def linked (D : Gradient) (A : Rates) (c d : ℕ) (k : Prefix) :=
  D.boost k.size (average (fun i => D.boost i (A.square k i d)) c 0)

def squareSum (x y z : ℕ) :=
  root (Nat.add (Nat.add (Nat.mul z z) (Nat.mul 6 (Nat.mul x x))) (Nat.mul y y))

def fare (r : Bool) (D : Gradient) (A : Rates) (s : Fin 2)
    (k : Prefix) (z c d : ℕ) :=
  let f := quick r (energy s false) 0 k z
  squareSum (f (ordinary A c d)) (f (shifted D A (k.size+z) c d)) (f (linked D A c d))

variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}

theorem Reserve.ordinary (h : Reserve q D C A) (r : Bool) (p : Pop) (k : Prefix) :
    (h.outlook r).plain p k ≤ Fixed.val one (Fast.ordinary A (p 2) (p 3) k) := by
  rw [Fast.ordinary,average_zero]
  exact avg_bound _ _ fun _ _ => le_rfl

theorem Reserve.shift (h : Reserve q D C A) (r : Bool) (p : Pop) (k : Prefix) :
    (h.outlook r).shifted p k ≤ Fixed.val one (shifted D A (headCount p) (p 2) (p 3) k) :=
  le_trans (mul_le_mul_of_nonneg_right (h.ordinary _ _ _) (pow_nonneg D.positive _))
    (D.boost_ok _ _ _)

theorem Reserve.link (h : Reserve q D C A) (r : Bool) (p : Pop) (k : Prefix) :
    (h.outlook r).together p k ≤ Fixed.val one (linked D A (p 2) (p 3) k) := by
  rw [linked,average_zero]
  refine le_trans ?_ (D.boost_ok _ _ _)
  exact mul_le_mul_of_nonneg_right (avg_bound _ _ fun _ _ => D.boost_ok _ _ _)
    (pow_nonneg D.positive _)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The compact far quote pays the three-term quadratic majorant.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (one two)
open Live (Pop)

variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}

theorem Reserve.margin (h : Reserve q D C A) (r : Bool)
    (s : Fin 2) (x : ℕ) (p : Pop) (hx : x ≤ p 0) :
    (h.outlook r).upper s x p
      (Fixed.val one (fare r D A s (input r p x) (p 1) (p 2) (p 3))) := by
  let W := h.outlook r
  let f := cash r s x (p 0) (p 1)
  have bound (g : Prefix → ℚ) (u : Prefix → ℕ)
      (e : ∀ k, g k ≤ Fixed.val one (u k)) :
      f g ≤ Fixed.val one (quick r (energy s false) 0 (input r p x) (p 1) u) := by
    unfold f
    rw [keep_cash]
    exact (one_le _ _ ((keep_le r x).trans hx) e).trans
      (Fixed.mono _ (quick_ge _ (order_range _ _) (.inl rfl) (input r p x) _ _
        ((keep_le r x).trans hx)))
  have P (k : Prefix) : 0 ≤ W.plain p k :=
    bin_nn fun _ _ => W.line_nn _ _ _
  have K (k : Prefix) : 0 ≤ W.shifted p k :=
    mul_nonneg (P _) (pow_nonneg W.nonneg _)
  have J (k : Prefix) : 0 ≤ W.together p k :=
    mul_nonneg (bin_nn fun _ _ => mul_nonneg (W.square_nn _ _ _) (pow_nonneg W.nonneg _))
      (pow_nonneg W.nonneg _)
  simp only [fare,squareSum,root_eq,Nat.mul_eq,Nat.add_eq]
  exact ⟨Fixed.nn _ _,norm_ok (cash_nn P r s x _ _) (cash_nn K r s x _ _)
    (cash_nn J r s x _ _) (bound _ _ (h.ordinary r p)) (bound _ _ (h.shift r p))
      (bound _ _ (h.link r p))⟩

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Combine independently priced far arms across the two target order bits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (one two)
open Live (Pop)

structure Alignment (q : ℕ) (D : Gradient) (G : Group) (U : Sides) : Prop where
  left : ∀ s t, Reserve q D (G s t).left (U.left s)
  right : ∀ s t, Reserve q D (G s t).right (U.right t)

variable {q : ℕ} {D : Gradient} {G : Group} {U : Sides}

def Alignment.lift (h : Alignment q D G U) (r : Bool)
    (s t : Fin 2) : Lift q r (toQuotes G s t) :=
  ⟨(h.left s t).outlook r,(h.right s t).outlook r,rfl,rfl,rfl,rfl,rfl⟩

def remote (q : ℕ) (r : Bool) (D : Gradient) (A : Fin 2 → Rates)
    (i : Fin 2) : Rate := fun k z c =>
  assess r i fun s => fare r D (A s) s k z c (q-k.size-z-c)

def Paid (q : ℕ) (r : Bool) (D : Gradient) (A : Fin 2 → Rates)
    (i : Fin 2) (f : Rate) :=
  ∀ k z c, allowed q r k z c → remote q r D A i k z c ≤ f k z c

theorem Paid.bound {r : Bool} {A : Fin 2 → Rates} {i : Fin 2} {f : Rate}
    (h : Paid q r D A i f) (p : Pop) (x : ℕ) (v : valid q p x) :
    Fixed.val one (assess r i (fun s => fare r D (A s) s (input r p x) (p 1) (p 2) (p 3)))
    ≤ fullPrice (!r) p x (price one f) := by
  have E := h _ _ _ (permitted r v)
  have L := v.1
  simp only [remote,input,show q-p 0-p 1-p 2 = p 3 by omega] at E
  rw [fullPrice,keep_flip]
  exact Fixed.mono _ E

theorem Alignment.check {r : Bool} {i j : Fin 2} {O : Menu}
    (h : Alignment q D G U) (l : Paid q r D U.left i O.left.far)
    (k : Paid q r D U.right j O.right.far) (p u : Pop) (x y : ℕ)
    (hp : valid q p x) (hu : valid q u y) :
    distantCheck q r (toQuotes G) (inspect r i j) p u x y
      (farPrice (!r) O.offer x y p u) := by
  let f := fun s => fare r D (U.left s) s (input r p x) (p 1) (p 2) (p 3)
  let g := fun t => fare r D (U.right t) t (input r u y) (u 1) (u 2) (u 3)
  refine ⟨h.lift r,fun s => Fixed.val one (f s),fun t => Fixed.val one (g t),?_,?_⟩
  · exact fun s t => ⟨(h.left s t).margin _ _ _ _ hp.2,(h.right s t).margin _ _ _ _ hu.2⟩
  exact (far_bound _ _ _ f g).trans (mul_le_mul (l.bound _ _ hp) (k.bound _ _ hu)
    (Fixed.nn _ _) (Fixed.nn _ _))

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A triangular checkpoint for all single-owner prices in one half.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
open Ranked.Strip (Data c2 firstSlot pairSlot)

abbrev Sheet := Ranked.Strip.Data
def band : ℕ := 2^384

def serial (r : Bool) (n a x : ℕ) :=
  cond (Nat.ble n 8)
    (cond r (firstSlot n a x) (Nat.add (c2 n) a))
    (Nat.add (cond r 156 36) n)

def extract (W : Sheet) (axis serial c : ℕ) :=
  force axis fun i => force serial fun j =>
    Nat.land (Nat.shiftRight (fetch (fetch W i []) j 0) (Nat.mul 384 c)) (Nat.sub band 1)

theorem extract_lt (W : Sheet) (axis row c : ℕ) : extract W axis row c < band := by
  simp only [extract,Live.Radix.force_eq]
  change _ &&& (2^384-1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

structure Card where
  q : ℕ
  r : Bool
  start : Bool
  data : Sheet

namespace Card
variable (M : Card)

def route (i : Fin 2) := cond M.r i.val 0

def pairKey (i j : Fin 2) := Nat.add (Nat.mul 2 (M.route i)) (M.route j)

def indexOf (k : Prefix) (z : ℕ) := serial M.r (Nat.add k.size z) k.size k.first

def view (b : ℕ) : Rate := fun k z c =>
  extract M.data b (M.indexOf k z) (cond M.start 0 c)

def quoted (i j : Fin 2) (f : Bool) :=
  M.view (Nat.add (cond f 4 0) (M.pairKey i j))

def shown (i : Fin 2) := M.view (Nat.add 8 (M.route i))

def far (i : Fin 2) : Rate := fun k z c =>
  if k.first ≤ k.size ∧ k.size+z+c ≤ M.q then M.shown i k z c else band

theorem view_lt (b : ℕ) (k : Prefix) (z c : ℕ) : M.view b k z c < band :=
  extract_lt _ _ _ _

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Read the paired checkpoints and default to Cauchy on large intersections.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Ranked.Strip (c2 pairSlot)

def shareIndex (c j : ℕ) := Nat.add (c2 (Nat.sub c 1)) (Nat.sub j 1)

namespace Card
variable (M : Card) (i j : Fin 2)

def credit (h : ℕ) : Rate := fun k z c =>
  extract M.data (Nat.add 10 (M.route i)) (M.indexOf k z) (shareIndex c h)

def close (h : ℕ) : Rate := fun k z c =>
  if M.start then M.far i k z c
  else if h = 0 then 0
  else if k.size+z+c ≤ 8 then M.credit i h k z c
  else root (M.quoted i i false k z c)

def pairCost : PairRate := fun k l z c =>
  extract M.data (Nat.add 12 (M.pairKey i j))
    (pairSlot (k.size+l.size+z) k.size l.size (cond M.r k.first 0) (cond M.r l.first 0))
    (cond M.start 0 c)

def shared : PairRate := fun k l z c =>
  let cap := root (M.quoted i i false k (l.size+z) c * M.quoted j j false l (k.size+z) c)
  if 0 < k.size ∧ 0 < l.size ∧ k.size+l.size+z ≤ 4 then min cap (M.pairCost i j k l z c)
  else cap

def arm : Column := ⟨M.far i,M.close i⟩

def menu : Menu :=
  ⟨M.quoted i j false,M.quoted i j true,M.shared i j,M.arm i,M.arm j⟩

theorem quote_eq (f : Bool) : (M.menu i j).choose f = M.quoted i j f := by cases f <;> rfl

theorem short {k l : Prefix} {z c : ℕ}
    (h : allowed M.q M.r k (l.size+z) c) (p : allowed M.q M.r l (k.size+z) c)
    {V : Ranked.Strip.Data} {B : Ranked.Library M.r}
    (H : Ranked.Strip.Checked B V) (G : Group)
    (w : 0 < k.size → 0 < l.size → k.size+l.size+z ≤ 4 →
      sharedScore M.q M.r V G i j k l z c ≤ M.pairCost i j k l z c) :
    sharedRow M.q M.r B G i j (M.menu i i) (M.menu j j) k l z c ≤ (M.menu i j).group k l z c := by
  have P : sharedRow M.q M.r B G i j (M.menu i i) (M.menu j j) k l z c ≤
      allowance (M.menu i i) (M.menu j j) k l z c := by
    simp only [sharedRow]
    split <;> first | exact min_le_left _ _ | exact le_rfl
  change _ ≤ M.shared i j k l z c
  simp only [shared,root_eq]
  split
  · next t =>
      exact le_min P ((shared_ge _ H _ _ _ _ _ _ _ _ _ h p t.1 t.2.1 t.2.2).trans
        (w t.1 t.2.1 t.2.2))
  exact P

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Scan only canonical anonymous profiles beyond the active cutoff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (all all_true)
open Ranked.Strip (cycles)

abbrev Test := Prefix → ℕ → ℕ → Bool
def blank : Prefix := ⟨0,0⟩

def sameAbove {α : Type} (f : Prefix → ℕ → ℕ → α) :=
  ∀ k z c, 8 < k.size+z → f k z c = f blank (k.size+z) c

def scan (q : ℕ) (r : Bool) (t : Test) :=
  all (Nat.add q 1) fun n =>
    let m := Nat.add (Nat.sub q n) 1
    cond (Nat.ble n 8)
      (all (Nat.add n 1) fun a => force (Nat.sub n a) fun z =>
        all (cycles r a) fun x => all m (t ⟨a,x⟩ z))
      (all m (t blank n))

theorem scanned {q : ℕ} {r : Bool} {t : Test} (H : scan q r t = true) (E : sameAbove t)
    {k : Prefix} {z c : ℕ} (p : allowed q r k z c) : t k z c = true := by
  have C := cycles_lt p
  have M := p.1
  have N := all_true H (show k.size+z < q+1 by omega)
  simp only [cond_eq_ite,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Live.Radix.force_eq] at N
  by_cases hn : k.size+z ≤ 8
  · rw [if_pos hn] at N
    have V := all_true N (show k.size < k.size+z+1 by omega)
    rw [show k.size+z-k.size=z by omega] at V
    have T := all_true V C
    exact all_true T (show c < q-(k.size+z)+1 by omega)
  rw [if_neg hn] at N
  rw [E _ _ _ (by omega)]
  exact all_true N (show c < q-(k.size+z)+1 by omega)

theorem compare {q : ℕ} {r : Bool} {f g : Rate}
    (h : scan q r (fun k z c => Nat.ble (f k z c) (g k z c)) = true)
    (a : sameAbove f) (b : sameAbove g) {k : Prefix} {z c : ℕ}
    (p : allowed q r k z c) : f k z c ≤ g k z c := by
  exact Nat.ble_eq.mp (scanned h (fun k z c w => by simp only [a k z c w,b k z c w]) p)

theorem Card.view_same (M : Card) (b : ℕ) : sameAbove (M.view b) := by
  intro k z c h
  simp [Card.view,Card.indexOf,serial,blank,Nat.add_eq,cond_eq_ite,Nat.ble_eq,h.not_ge]

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify both common-owner and far prices from the compact scan.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)

theorem score_above (q : ℕ) (r : Bool) (V : Sheet) (G : Group) (i j : Fin 2) (f : Bool) :
    sameAbove (score q r V G i j f) := by
  intro k z c h
  have K : 8 < blank.size + (k.size+z) := by simpa [blank]
  have E : ¬k.size+z ≤ 6 := by omega
  have F : ¬blank.size+(k.size+z) ≤ 6 := by omega
  simp only [score,Live.Radix.force_eq,Nat.sub_eq,extra,if_neg E,if_neg F,excess,fee,
    quick_large r _ _ k z _ h,quick_large r _ _ blank (k.size+z) _ K]
  simp [blank,Nat.sub_sub,add_assoc]

theorem remote_above (q : ℕ) (r : Bool) (D : Gradient) (A : Fin 2 → Rates) (i : Fin 2) :
    sameAbove (remote q r D A i) := by
  intro k z c h
  have K : 8 < blank.size + (k.size+z) := by simpa [blank]
  simp only [remote,fare,quick_large r _ _ k z _ h,quick_large r _ _ blank (k.size+z) _ K]
  simp [blank,Nat.sub_sub,add_assoc]

namespace Card
variable (M : Card) (V : Sheet) (G : Group) (i j : Fin 2)

def scoreCheck (f : Bool) :=
  scan M.q M.r fun k z c =>
    Nat.ble (score M.q M.r V G i j f k z c) (M.quoted i j f k z c)

def remoteCheck (D : Gradient) (A : Fin 2 → Rates) :=
  scan M.q M.r fun k z c =>
    Nat.ble (remote M.q M.r D A i k z c) (M.shown i k z c)

theorem same {B : Ranked.Library M.r} (H : Ranked.Strip.Checked B V)
    (h : ∀ f, M.scoreCheck V G i j f = true) :
    SameRules M.q M.r B G i j (M.menu i j) := by
  intro k z c p f
  rw [quote_eq]
  exact (score_ge _ H G i j f k z c p).trans
    (compare (h f) (score_above M.q M.r V G i j f) (M.view_same _) p)

theorem remote_ok {D : Gradient} {A : Fin 2 → Rates} (h : M.remoteCheck i D A = true) :
    Paid M.q M.r D A i (M.far i) := by
  intro k z c p
  rw [far,if_pos (And.intro p.2.1 p.1)]
  exact compare h (remote_above M.q M.r D A i) (M.view_same _) p

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the common terminal arm using the compact scalar quote.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (end1 end2)

theorem initial_sq (q : ℕ) (s : Fin 2) (k : Prefix) (z c : ℕ) (e : k.first ≤ k.size) :
    let v := remote q true Gradient.unit initialSides.left s k z c
    8*(finalRate s k z * finalRate s k z) ≤ v*v := by
  let f (k : Prefix) := end1 k.size
  let g (k : Prefix) := Fixed.root (end1 k.size * end1 k.size)
  let t (a) := quick true (energy s false) 0 k z a
  have P : finalRate s k z ≤ t f :=
    quick_ge true (order_range s false) (.inl rfl) k z f e
  have Q : finalRate s k z ≤ t g := by
    refine le_trans ?_ (quick_ge true (order_range s false) (.inl rfl) k z g e)
    refine le_trans (quote_scale true s _ _ _ 1 (u := f) (v := g) (fun j => ?_)) (one_mul _).le
    rw [one_mul]
    exact sq_le (Fixed.root_sq _)
  simp only [remote,assess,if_true,initialSides,fare,squareSum,root_eq,Nat.mul_eq,Nat.add_eq]
  unfold shifted linked ordinary
  simp only [initialRates,unit_boost,average_zero,average_const]
  apply le_trans _ (Fixed.root_sq _)
  change 8*(finalRate s k z * finalRate s k z) ≤ t g * t g + 6*(t f * t f) + t f * t f
  have P' := Nat.mul_le_mul P P
  have Q' := Nat.mul_le_mul Q Q
  omega

variable (q : ℕ) (W : Sheet)

def firstCard : Card := ⟨q,true,true,W⟩

theorem initial_paid (i : Fin 2)
    (h : (firstCard q W).remoteCheck i Gradient.unit initialSides.left = true)
    (k : Prefix) (z c : ℕ) (a : allowed q true k z c) :
    let v := (firstCard q W).far i k z c
    8*(finalRate i k z * finalRate i k z) ≤ v*v := by
  have E := (firstCard q W).remote_ok i h k z c a
  exact (initial_sq q i k z c a.2.1).trans (Nat.mul_le_mul E E)

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The first rear plate uses its distant estimate on both arms.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (end1 end2)

theorem initial_near (q : ℕ) (W : Sheet)
    (h : ∀ i, (firstCard q W).remoteCheck i Gradient.unit initialSides.left = true)
    (i j : Fin 2) :
    NearRules q true (fun _ _ => beginning) i j ((firstCard q W).menu i j)
      ((firstCard q W).menu i i) ((firstCard q W).menu j j) := by
  intro k l z w c p g
  right
  simp only [nearRow,panel,if_true,first_corridor]
  refine le_trans (quote_product true i j k l z w 8 (fun u => end1 u.size)
    (fun u => end1 u.size)) ?_
  let f := (firstCard q W).far i k z (l.size+w+c)
  let r := (firstCard q W).far j l w (k.size+z+c)
  change 8 * (finalRate i k z * finalRate j l w) ≤ f*r
  apply sq_le
  calc
    _ = (8*(finalRate i k z * finalRate i k z)) *
          (8*(finalRate j l w * finalRate j l w)) := by ring
    _ ≤ f*f*(r*r) := Nat.mul_le_mul (initial_paid q W i (h i) k z _ p)
      (initial_paid q W j (h j) l w _ g)
    _ = _ := by ring

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all paired active rows in the compact four-visitor range.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (all all_true)
open Ranked.Strip (cycles)
open Pair54.Flow (force)

variable (M : Card) (V : Sheet) (G : Group) (i j : Fin 2)

def testGroup :=
  all 3 fun a => all (3-a) fun b => all (3-a-b) fun z =>
    all (cycles M.r (a+1)) fun x => all (cycles M.r (b+1)) fun y =>
      all (M.q-(a+1)-(b+1)-z+1) fun c =>
        let k : Prefix := ⟨a+1,x⟩
        let l : Prefix := ⟨b+1,y⟩
        Nat.ble (sharedScore M.q M.r V G i j k l z c) (M.pairCost i j k l z c)

theorem group {B : Ranked.Library M.r}
    (H : Ranked.Strip.Checked B V) (w : M.testGroup V G i j = true) :
    GroupRules M.q M.r B G i j (M.menu i j) (M.menu i i) (M.menu j j) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ z c h p
  refine M.short i j h p H G ?_
  unfold testGroup at w
  intro ha hb hn
  change 0 < a at ha
  change 0 < b at hb
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  change (a+1)+(b+1)+z ≤ 4 at hn
  have E : a+1+(b+1+z)+c ≤ M.q := h.1
  have K : a < 3 ∧ b < 3-a ∧ z < 3-a-b ∧ c < M.q-(a+1)-(b+1)-z+1 := by
    clear w
    omega
  have A := all_true w K.1
  have L := all_true A K.2.1
  have Z := all_true L K.2.2.1
  have X := all_true Z (cycles_lt h)
  have Y := all_true X (cycles_lt p)
  have T := all_true Y K.2.2.2
  exact Nat.ble_eq.mp T

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check both adjacent monotonicity directions on normalized profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

def future (q : ℕ) (f : Rate) : Test := fun k z c =>
  cond (Nat.ble (k.size+z+c+1) q)
    (Nat.ble (f k z c) (f k (z+1) c) && Nat.ble (f k z c) (f k z (c+1))) true

theorem future_above {f : Rate} (h : sameAbove f) (q : ℕ) : sameAbove (future q f) := by
  intro k z c hk
  unfold future
  rw [h k z c hk,h k z (c+1) hk,h k (z+1) c (by omega)]
  simp [blank,add_assoc]

namespace Card
variable (M : Card) (i : Fin 2)

def testRise := scan M.q M.r (future M.q (M.shown i))

def normal (k : Prefix) : Prefix := ⟨k.size,cond M.r k.first 0⟩

theorem normal_ok (k : Prefix) {z c : ℕ} (a : k.first ≤ k.size) (b : k.size+z+c ≤ M.q) :
    allowed M.q M.r (M.normal k) z c := by
  simp only [allowed,normal]
  cases M.r <;> simp [a,b]

theorem normal_view (b : ℕ) (k : Prefix) (z c : ℕ) :
    M.view b (M.normal k) z c = M.view b k z c := by
  unfold view indexOf serial normal
  cases M.r <;> rfl

theorem nextPrices (h : M.testRise i = true) (k : Prefix)
    (z c : ℕ) (a : k.first ≤ k.size) (b : k.size+z+c < M.q) :
    M.shown i k z c ≤ M.shown i k (z+1) c ∧
      M.shown i k z c ≤ M.shown i k z (c+1) := by
  have H := scanned h (future_above (M.view_same _) M.q) (M.normal_ok k a b.le)
  have E : Nat.ble ((M.normal k).size+z+c+1) M.q = true := Nat.ble_eq.mpr b
  simp only [future,E,cond_true,Bool.and_eq_true,Nat.ble_eq,shown,normal_view] at H
  exact H

theorem far_bound (k : Prefix) (z c : ℕ) : M.far i k z c ≤ band := by
  rw [far]
  split
  · exact (M.view_lt _ _ _ _).le
  exact le_rfl

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Collapse every input of a forecast to its canonical table key.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (s : Fin 2)

def trimmed (k : Prefix) (i : ℕ) :=
  if k.size+i ≤ 8 then (M.normal k,i) else (blank,k.size+i)

theorem trimmed_size (k : Prefix) (i : ℕ) :
    (M.trimmed k i).1.size + (M.trimmed k i).2 = k.size+i := by
  rw [trimmed]
  split <;> simp [normal,blank]

theorem trimmed_valid (k : Prefix) (i : ℕ) (h : k.first ≤ k.size) :
    (M.trimmed k i).1.first ≤ (M.trimmed k i).1.size := by
  rw [trimmed]
  split
  · simp only [normal]
    cases M.r <;> simp [h]
  exact le_rfl

theorem trimmed_view (b : ℕ) (k : Prefix) (i c : ℕ) :
    M.view b (M.trimmed k i).1 (M.trimmed k i).2 c = M.view b k i c := by
  rw [trimmed]
  split
  · exact M.normal_view b k i c
  · next h => exact (M.view_same b k i c (by omega)).symm

theorem trimmed_far (k : Prefix) (i c : ℕ) (h : k.first ≤ k.size) :
    M.far s (M.trimmed k i).1 (M.trimmed k i).2 c = M.far s k i c := by
  simp only [far,trimmed_size,trimmed_valid _ _ _ h,h,true_and,shown,trimmed_view]

theorem trimmed_close (j : ℕ) (k : Prefix) (i c : ℕ) (h : k.first ≤ k.size) :
    M.close s j (M.trimmed k i).1 (M.trimmed k i).2 c = M.close s j k i c := by
  simp only [close,trimmed_size,trimmed_far M s k i c h,quoted,trimmed_view]
  split_ifs
  all_goals first | rfl | skip
  all_goals
    have H : k.size+i ≤ 8 := by omega
    rw [trimmed,if_pos H]
    unfold credit indexOf serial normal
    cases M.r <;> rfl

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Share the square draw at all displacements using the large-intersection price.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (s : Fin 2)

def fixedSquare (k : Prefix) (i c : ℕ) :=
  let v := M.far s k i c
  Nat.mul v v

def looseSquare (k : Prefix) (i c : ℕ) :=
  let v := root (M.quoted s s false k i c)
  Nat.mul v v

def sample (k : Prefix) (i j : ℕ) :=
  if M.start then M.fixedSquare s k i
  else if j = 0 then fun _ => 0
  else if 8 < k.size+i+j then M.looseSquare s k i
  else squared (M.arm s) k i j

theorem sample_eq (k : Prefix) (i j t : ℕ) :
    M.sample s k i j (j+t) = squared (M.arm s) k i j (j+t) := by
  rw [sample]
  split_ifs with a b e
  · simp only [squared,arm,close,if_pos a]
    rfl
  · simp [squared,arm,close,a,b]
  · simp only [squared,arm,close,if_neg a,if_neg b,if_neg (show ¬k.size+i+(j+t) ≤ 8 by omega)]
    rfl
  rfl

def squareCost (D : Gradient) (k : Prefix) (i j e : ℕ) :=
  D.reduce (j+j) (average (M.sample s k i j) e j)

theorem trimmed_square (D : Gradient) (k : Prefix) (i : ℕ) (h : k.first ≤ k.size) :
    M.squareCost s D (M.trimmed k i).1 (M.trimmed k i).2 =
      highCost D (M.arm s) k i := by
  funext j e
  simp only [squareCost,highCost,average_eq,sample_eq,squared,arm,trimmed_close M s j k i _ h]

theorem trimmed_line (D : Gradient) (k : Prefix) (i : ℕ) (h : k.first ≤ k.size) :
    lineCost D (M.arm s) (M.trimmed k i).1 (M.trimmed k i).2 =
      lineCost D (M.arm s) k i := by
  funext j e
  simp only [lineCost,average_eq,arm,trimmed_far M s k i _ h]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Extend adjacent price checks to every natural pair by a uniform upper cap.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (i : Fin 2)

theorem left_step (h : M.testRise i = true) (k : Prefix) (z c : ℕ) :
    M.far i k z c ≤ M.far i k (z+1) c := by
  by_cases a : k.first ≤ k.size ∧ k.size+(z+1)+c ≤ M.q
  · have hn : k.size+z+c < M.q := by omega
    rw [far,if_pos (And.intro a.1 hn.le),far,if_pos a]
    exact (M.nextPrices i h k z c a.1 hn).1
  simpa only [far,if_neg a] using M.far_bound i k z c

theorem right_step (h : M.testRise i = true) (k : Prefix) (z c : ℕ) :
    M.far i k z c ≤ M.far i k z (c+1) := by
  by_cases a : k.first ≤ k.size ∧ k.size+z+(c+1) ≤ M.q
  · have hn : k.size+z+c < M.q := by omega
    rw [far,if_pos (And.intro a.1 hn.le),far,if_pos a]
    exact (M.nextPrices i h k z c a.1 hn).2
  simpa only [far,if_neg a] using M.far_bound i k z c

theorem rising_far (h : M.testRise i = true) : rising (price Fixed.one (M.far i)) := by
  intro k z c w d hz hc
  apply Fixed.mono
  apply le_trans (b := M.far i k w c)
  · induction hz with
    | refl => exact le_rfl
    | step e ih => exact ih.trans (M.left_step i h _ _ _)
  induction hc with
  | refl => exact le_rfl
  | step e ih => exact ih.trans (M.right_step i h _ _ _)

theorem smooth (h : ∀ t, M.testRise t = true) (j : Fin 2) : Smooth (M.menu i j) :=
  ⟨M.rising_far i (h i),M.rising_far j (h j)⟩

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify one common scalar envelope per target order from canonical inputs.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M : Card) (s : Fin 2) (D : Gradient)

def memo (f : Rate) : Rate := fun k i d =>
  let p := M.trimmed k i
  force p.1.size fun a => force p.1.first fun x => force p.2 fun z =>
    force d (f ⟨a,x⟩ z)

theorem memo_eq (f : Rate) (k : Prefix) (i d : ℕ) :
    M.memo f k i d = f (M.trimmed k i).1 (M.trimmed k i).2 d := by
  simp only [memo,Live.Radix.force_eq]

def rates : Rates :=
  ⟨M.memo (fun k i => ceiling (lineCost D (M.arm s) k i)),
    M.memo (fun k i d => root (ceiling (M.squareCost s D k i) d))⟩

theorem rates_ok (h : M.testRise s = true) :
    Reserve M.q D (M.arm s) (M.rates s D) where
  far := M.rising_far s h
  line k i d j e a w l := by
    have H := reserves_ok M.q D (M.arm s) (M.rising_far s h)
    simp only [rates,memo_eq,trimmed_line M s D k i a]
    exact H.line k i d j e a w l
  square k i d j e a w l := by
    have H := reserves_ok M.q D (M.arm s) (M.rising_far s h)
    simp only [rates,memo_eq,trimmed_square M s D k i a]
    exact H.square k i d j e a w l

def aligned : Sides :=
  ⟨fun i => M.rates i D,fun j => M.rates j D⟩

theorem align (h : ∀ i, M.testRise i = true) :
    Alignment M.q D M.menu (M.aligned D) :=
  ⟨fun i _ => M.rates_ok i D (h i), fun _ j => M.rates_ok j D (h j)⟩

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Normalize the moving chords in the shared-low two-owner price.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (prefixMax)
open Pair54.Flow (force)

theorem prefix_eq (n : ℕ) (f : ℕ → ℕ) : prefixMax n f = maximum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.rec (motive := fun _ => ℕ) (prefixMax n f) (f n) (Nat.ble (prefixMax n f) (f n)) =
      max (f n) (maximum n f)
    rw [Fixed.condRec,ih]
    simp only [cond_eq_ite,Nat.ble_eq]
    split
    · exact (max_eq_left (by assumption)).symm
    exact (max_eq_right (by omega)).symm

def slope (n : ℕ) (f : ℕ → ℕ) :=
  prefixMax n fun i => force (Nat.add i 1) fun j =>
    Fixed.crop j (Nat.mul (Nat.sub (f j) (f 0)) n)

theorem slope_eq (n : ℕ) (f : ℕ → ℕ) : slope n f = peak n f := by
  simp only [slope,prefix_eq,Live.Radix.force_eq]
  rfl

def movedFee (f : Rate) (c d : ℕ) (k : Prefix) (j : ℕ) :=
  average (tail f d k) c j

theorem movedFee_eq (f : Rate) (c d : ℕ) (k : Prefix) :
    movedFee f c d k = mix f c d k := by
  funext j
  rw [movedFee,mix,average_eq]
  simp only [tail,average_zero]

def aisle (M : Menu) (n m c d : ℕ) : Ranked.Coins := fun k l =>
  let f := movedFee M.left.far c d k
  let g := movedFee M.right.far c d l
  let v := swept (M.group k) c d l
  Nat.add (Nat.add v (Nat.mul 6 (Nat.mul (f 0) (g 0))))
    (Nat.mul (Nat.add (f 0) (slope (Nat.sub m l.size) f))
      (Nat.add (g 0) (slope (Nat.sub n k.size) g)))

theorem aisle_eq (M : Menu) (n m c d : ℕ) : aisle M n m c d = corridor M n m c d := by
  funext k l
  simp only [aisle,corridor,movedFee_eq,slope_eq,swept_eq]
  rfl

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Share the inner target quotation between all eligible partner profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)

def laterFee (r : Bool) (t : Fin 2) (l : Prefix) (w : ℕ)
    (M : Menu) (n m c d : ℕ) (u : Prefix) :=
  quick r (energy t false) 0 l w (aisle M n m c d u)

def meeting (r : Bool) (s t : Fin 2) (k l : Prefix) (z w : ℕ)
    (M : Menu) (n m c d : ℕ) :=
  quick r (energy s false) 0 k z (laterFee r t l w M n m c d)

def coupled (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2)
    (k l : Prefix) (z w c : ℕ) :=
  force (Nat.add k.size z) fun n => force (Nat.add l.size w) fun m =>
    force (Nat.sub (Nat.sub (Nat.sub q n) m) c) fun d =>
      panel r i j fun s t => meeting r s t k l z w (G s t) n m c d

theorem meeting_eq (r : Bool) (s t : Fin 2) (k l : Prefix) (z w : ℕ)
    (M : Menu) (n m c d : ℕ) (a : k.size+z ≤ 8) (b : l.size+w ≤ 8) :
    meeting r s t k l z w M n m c d = quoteBoth r s t k l z w (corridor M n m c d) := by
  unfold meeting laterFee
  simp only [quick_small _ _ _ _ _ _ a,quick_small _ _ _ _ _ _ b,aisle_eq]
  rfl

theorem coupled_eq (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2)
    (k l : Prefix) (z w c : ℕ) (a : k.size+z ≤ 8) (b : l.size+w ≤ 8) :
    coupled q r G i j k l z w c = nearRow q r G i j k l z w c := by
  simp only [coupled,nearRow,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,
    meeting_eq _ _ _ _ _ _ _ _ _ _ _ _ a b]

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify each shared-low price by its product or the explicit alternative.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all all_true)
variable (M : Card) (s : Fin 2)

def testEmpty :=
  all 8 fun z => all (M.q-z+1) fun c =>
    Nat.beq (M.quoted s s false blank z c) 0

theorem cleared (h : M.testEmpty s = true) {k : Prefix} {z c : ℕ}
    (p : allowed M.q M.r k z c) (a : k.size = 0) (l : z < 8) :
    M.quoted s s false k z c = 0 := by
  have B : k = blank := by
    rcases k with ⟨i,x⟩
    change i = 0 at a
    have H : x ≤ i := p.2.1
    rw [a,show x = 0 by omega]
    rfl
  subst k
  have C : 0+z+c ≤ M.q := p.1
  have A := all_true h l
  have Z := all_true A (show c < M.q-z+1 by omega)
  exact Nat.beq_eq.mp Z

def testPair (G : Group) (i j : Fin 2) (k l : Prefix) (z w c : ℕ) :=
  let a := Nat.add k.size z
  let b := Nat.add l.size w
  force (Nat.add b c) fun b' => force (Nat.add a c) fun a' =>
    let f := M.quoted i i false k z b'
    let g := M.quoted j j false l w a'
    let v := Nat.mul (M.credit i b k z b') (M.credit j a l w a')
    cond (Nat.ble (Nat.mul f g) (Nat.mul v v)) true
      (Nat.ble (coupled M.q M.r G i j k l z w c) v)

theorem readPair (G : Group) (i j : Fin 2) (k l : Prefix) (z w c : ℕ)
    (H : M.testPair G i j k l z w c = true)
    (h : M.start = false) (a : 0 < k.size+z) (b : 0 < l.size+w)
    (p : k.size+z+(l.size+w+c) ≤ 8) :
    let v := neighbor (M.menu i j) k l z w c
    sufficient (M.menu i i) (M.menu j j) k l z w c v ∨
      nearRow M.q M.r G i j k l z w c ≤ v := by
  have P : l.size+w+(k.size+z+c) ≤ 8 := by omega
  simp only [testPair,Live.Radix.force_eq,Nat.add_eq,Nat.mul_eq,cond_eq_ite,Nat.ble_eq,
    coupled_eq _ _ _ _ _ k l z w c (by omega) (by omega)] at H
  simp only [neighbor,sufficient,menu,arm,close,h,Bool.false_eq_true,if_false,a.ne',b.ne',
    if_pos p,if_pos P]
  split at H
  · exact Or.inl (by assumption)
  exact Or.inr (Nat.ble_eq.mp H)

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the triangular scan of disjoint nonempty low profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (all all_true)
open Ranked.Strip (cycles)
open Pair54.Flow (force)
variable (M : Card) (G : Group) (i j : Fin 2)

def trial (r : Bool) (n : ℕ) (f : Prefix → ℕ → Bool) :=
  all n fun b => force (Nat.add b 1) fun a => force (Nat.sub n a) fun z =>
    all (cycles r a) fun x => f ⟨a,x⟩ z

theorem trial_ok {r : Bool} {n z : ℕ} {k : Prefix} {f : Prefix → ℕ → Bool}
    (h : trial r n f = true) (a : 0 < k.size)
    (x : k.first < cycles r k.size) (e : n = k.size+z) : f k z = true := by
  rcases k with ⟨b,t⟩
  change 0 < b at a
  change n = b+z at e
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  unfold trial at h
  have E := all_true h (show b < n by omega)
  simp only [Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,show n-(b+1)=z by omega] at E
  have V := all_true E x
  exact V

def allPairs :=
  all 7 fun a => force (Nat.add a 1) fun n =>
    all (Nat.sub 8 n) fun b => force (Nat.add b 1) fun m =>
      all (9-n-m) fun c =>
        cond (Nat.ble (n+m+c) M.q)
          (trial M.r n fun k z => trial M.r m fun l w =>
            M.testPair G i j k l z w c) true

theorem found (H : M.allPairs G i j = true) {k l : Prefix} {z w c : ℕ}
    (p : allowed M.q M.r k z (l.size+w+c))
    (q : allowed M.q M.r l w (k.size+z+c))
    (ha : 0 < k.size) (hb : 0 < l.size)
    (h : k.size+z+(l.size+w+c) ≤ 8) :
    M.testPair G i j k l z w c = true := by
  have P := p.1
  unfold allPairs at H
  have F := all_true H (show k.size+z-1 < 7 by omega)
  simp only [Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,show k.size+z-1+1=k.size+z by omega] at F
  have L := all_true F (show l.size+w-1 < 8-(k.size+z) by omega)
  rw [show l.size+w-1+1=l.size+w by omega] at L
  have C := all_true L (show c < 9-(k.size+z)-(l.size+w) by omega)
  rw [Nat.ble_eq.mpr (show k.size+z+(l.size+w)+c ≤ M.q by omega),cond_true] at C
  have K := trial_ok C ha (cycles_lt p) (z := z) rfl
  exact trial_ok K hb (cycles_lt q) rfl

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Combine direct, Cauchy, and empty-profile cases for the near charge.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (G : Group) (i j : Fin 2)

theorem wide (h : M.start = false) {k l : Prefix} {z w c : ℕ}
    (a : 0 < k.size+z) (b : 0 < l.size+w) (d : 8 < k.size+z+(l.size+w+c)) :
    sufficient (M.menu i i) (M.menu j j) k l z w c (neighbor (M.menu i j) k l z w c) := by
  have E : ¬ l.size+w+(k.size+z+c) ≤ 8 := by omega
  simp only [sufficient,neighbor,menu,arm,close,h,Bool.false_eq_true,if_false,a.ne',b.ne',
    if_neg d.not_ge,if_neg E,root_eq]
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul (Fixed.root_sq _) (Fixed.root_sq _)

theorem near (h : M.start = false) (a : M.testEmpty i = true)
    (b : M.testEmpty j = true) (H : M.allPairs G i j = true) :
    NearRules M.q M.r G i j (M.menu i j) (M.menu i i) (M.menu j j) := by
  intro k l z w c p q
  by_cases x : k.size = 0 ∧ z < 8
  · left
    simp only [sufficient,menu,M.cleared i a p x.1 x.2,zero_mul,Nat.zero_le]
  by_cases y : l.size = 0 ∧ w < 8
  · left
    simp only [sufficient,menu,M.cleared j b q y.1 y.2,mul_zero,Nat.zero_le]
  have A : 0 < k.size+z := by omega
  have B : 0 < l.size+w := by omega
  by_cases D : k.size+z+(l.size+w+c) ≤ 8
  · exact M.readPair G i j k l z w c (M.found G i j H p q (by omega) (by omega) D) h A B D
  exact Or.inl (M.wide i j h A B (by omega))

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify a plate by the four families of integer conditions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Ranked.Strip (Checked)

structure Steps (M : Card) (V : Sheet) (G : Group) (D : Gradient)
    (A : Fin 2 → Rates) : Prop where
  scores : ∀ i j f, M.scoreCheck V G i j f = true
  joint : ∀ i j, M.testGroup V G i j = true
  remote : ∀ i, M.remoteCheck i D A = true
  rise : ∀ i, M.testRise i = true

structure Done (M : Card) (V : Sheet) (G : Group) (D : Gradient)
    (A : Fin 2 → Rates) : Prop extends Steps M V G D A where
  empty : ∀ i, M.testEmpty i = true
  pairs : ∀ i j, M.allPairs G i j = true

variable {M : Card} {V : Sheet} {G : Group} {D : Gradient} {A : Fin 2 → Rates}
  {B : Ranked.Library M.r}

theorem Steps.rule (H : Steps M V G D A) (C : Ranked.Strip.Checked B V)
    (J : Alignment M.q D G ⟨A,A⟩) (i j : Fin 2)
    (K : NearRules M.q M.r G i j (M.menu i j) (M.menu i i) (M.menu j j)) :
    Conditions M.q M.r (toQuotes G) (inspect M.r i j)
      (M.menu i j).offer (M.menu i i).offer (M.menu j j).offer :=
  ⟨(M.same _ _ i j C (H.scores i j)).full,
    (M.group _ _ i j C (H.joint i j)).check,K.check,
    J.check (O := M.menu i j) (M.remote_ok i (H.remote i)) (M.remote_ok j (H.remote j))⟩

theorem Done.rules (H : Done M V G D A) (C : Ranked.Strip.Checked B V)
    (J : Alignment M.q D G ⟨A,A⟩) (e : M.start = false) (i j : Fin 2) :
    Conditions M.q M.r (toQuotes G) (inspect M.r i j)
      (M.menu i j).offer (M.menu i i).offer (M.menu j j).offer :=
  H.rule C J i j (M.near G i j e (H.empty i) (H.empty j) (H.pairs i j))

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Connect a proposed plate to either the initial prices or a preceding plate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
namespace Card

def front (q : ℕ) (W : Sheet) : Card := ⟨q,false,false,W⟩

def back (q : ℕ) (W : Sheet) : Card := ⟨q,true,false,W⟩

def source (M : Card) : Group :=
  if M.r then M.menu else fun _ _ => M.menu 0 0

def reserve (M : Card) (D : Gradient) : Fin 2 → Rates :=
  if M.r then fun i => M.rates i D else fun _ => M.rates 0 D

theorem source_ok (M : Card) (D : Gradient) (h : ∀ i, M.testRise i = true) :
    Alignment M.q D M.source ⟨M.reserve D,M.reserve D⟩ := by
  simp only [source,reserve]
  split
  · exact M.align D h
  exact ⟨fun _ _ => M.rates_ok 0 D (h 0),fun _ _ => M.rates_ok 0 D (h 0)⟩

def check (M : Card) (r : Bool) (V : Sheet) (D : Gradient) (W : Sheet) :=
  Done ⟨M.q,r,false,W⟩ V M.source D (M.reserve D)

def initial (q : ℕ) (V W : Sheet) :=
  Steps (firstCard q W) V (fun _ _ => beginning) Gradient.unit initialSides.left

variable {q : ℕ} {V W : Sheet}

theorem first_rule {B : Ranked.Library true} (H : initial q V W)
    (C : Ranked.Strip.Checked B V) (i j : Fin 2) :
    let M := firstCard q W
    Conditions q true (base beginning.offer) (item i j)
      (M.menu i j).offer (M.menu i i).offer (M.menu j j).offer := by
  unfold initial at H
  have P := initial_directions q
  exact H.rule C ⟨fun s t => standard (P.left s t),fun s t => standard (P.right s t)⟩
    i j (initial_near q W H.remote i j)

theorem check_rule {M : Card} {r : Bool} {D : Gradient} {B : Ranked.Library r}
    (H : M.check r V D W) (C : Ranked.Strip.Checked B V) (p : ∀ i, M.testRise i = true)
    (i j : Fin 2) :
    let N : Card := ⟨M.q,r,false,W⟩
    Conditions M.q r (toQuotes M.source) (inspect r i j)
      (N.menu i j).offer (N.menu i i).offer (N.menu j j).offer := by
  unfold check at H
  exact H.rules C (M.source_ok D p) rfl i j

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify paired half-turns as a single layer for subsequent recurrence.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable {q n : ℕ} {R F A T Z : Sheet} {D : Gradient}
  {B : Ranked.Library true} {L : Ranked.Library false}

def main (q : ℕ) (Z : Sheet) := (front q Z).menu 0 0

def frame (M : Card) := toQuotes M.menu

structure Earned (q n : ℕ) (Z : Sheet) : Prop where
  smooth : ∀ i, (front q Z).testRise i = true
  done : ∀ U (P : Fin n → ℕ), (∀ i, 2 ≤ P i) → standing q U P (main q Z).offer

theorem initial_rise (h : initial q R T) : ∀ i, (firstCard q T).testRise i = true :=
  (show Steps _ _ _ _ _ from h).rise

theorem check_rise {M : Card} {r : Bool} (h : M.check r F D Z) :
    ∀ i, (Card.mk M.q r false Z).testRise i = true :=
  (show Done _ _ _ _ _ from h).rise

theorem proper (M : Card) (p : ∀ i, M.testRise i = true) (i j : Fin 2) :
    Proper (M.menu i j).offer :=
  (M.menu i j).proper ((M.smooth i p j).1) ((M.smooth i p j).2)

theorem initial_layer (rear : Ranked.Strip.Checked B R) (frontLaw : Ranked.Strip.Checked L F)
    (h : initial q R T) (g : (firstCard q T).check false F Gradient.unit Z) :
    Layer q beginning.offer (frame (firstCard q T)) (main q Z).offer where
  good := beginning.proper start_smooth.1 start_smooth.2
  odd := proper _ (initial_rise h)
  checked i j := first_rule h rear i j
  next := check_rule g frontLaw (initial_rise h) 0 0

theorem next_layer (rear : Ranked.Strip.Checked B R) (frontLaw : Ranked.Strip.Checked L F)
    (a : ∀ i, (front q A).testRise i = true)
    (h : (front q A).check true R D T) (g : (back q T).check false F D Z) :
    Layer q (main q A).offer (frame (back q T)) (main q Z).offer where
  good := proper _ a 0 0
  odd := proper _ (check_rise h)
  checked i j := check_rule h rear a i j
  next := check_rule g frontLaw (check_rise h) 0 0

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Transpose the certified sparse array literals into packed header proposals.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked.Strip
open Lean
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

namespace Proposal

def literalList {α : Type} (f : Expr → α) : Expr → List α
  | .app (.app _ h) t => f h :: literalList f t
  | _ => []

def rows (name : Name) : Elab.Command.CommandElabM Data := do
  let .defnInfo c ← getConstInfo name | throwError "expected a numeric list table"
  let number := fun e => match e with
    | Expr.lit (.natVal x) => x
    | _ => 0
  return literalList (literalList number) c.value

def array (d y r s t : ℕ) : Elab.Command.CommandElabM Data :=
  rows (`ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked ++
    Name.mkSimple s!"arr{d}{y}{r}{s}{t}W")

def header (rear : Bool) (axis a b z x y : ℕ) (T : Triple) :=
  let n := a+b+z
  let R : Row := ⟨rear,axis == 1,n,x,y⟩
  let p := if rear then a.choose x * b.choose (if axis == 0 then 0 else y) * 2^z else 2^n
  let d := 4^n * 256^2 * 512^n * p
  (R.encode T <<< 128) + d

def bank (r axis s t : ℕ) : Elab.Command.CommandElabM (List ℕ) := do
  let rear := r == 1
  let d := if axis == 0 then 0 else 1
  let cap := if d == 0 then 6 else 4
  let A ← array d (if axis == 1 then 0 else 1) r s t
  let B ← if axis == 1 then pure [] else array d 2 r s t
  let C ← if axis == 1 then pure [] else array d 4 r s t
  let mut out := Array.replicate 126 0
  for a in [1:cap+1] do
    for b in [d:(if axis == 0 then 1 else cap-a+1)] do
      for z in [:cap-a-b+1] do
        let n := a+b+z
        let j := if d == 0 then 8*a+z else 16*a+4*b+z
        let T : Triple := ⟨A.getD j [],B.getD j [],C.getD j []⟩
        for x in [:cycles rear a] do
          for y in [:cycles rear b] do
            let i := if d == 0 then firstSlot n a x else pairSlot n a b x y
            let value := header rear axis a b z x (if d == 0 then x else y) T
            out := out.set! i value
  return out.toList

elab "headerStrip " n:ident r:num : command => do
  let mut out : Array (List ℕ) := #[]
  for axis in [:3] do
    for s in [:2] do
      for t in [:2] do
        out := out.push (← bank r.getNat axis s t)
  Pair54.Split.proofTable n.getId out.toList

theorem row_initial : firstSlot 1 1 0 = 2 := by decide +kernel

end Proposal
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked.Strip

-- 2026-12-19, Kasimir. Check the transposed active-law headers for the front direction.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 36000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
set_option maxRecDepth 30000

headerStrip frontHeaders 0
theorem singleFront00 : singleCheck (shelf false) frontHeaders 0 0 = true := by decide +kernel
theorem twinFront00 : twinCheck (shelf false) frontHeaders 0 0 = true := by decide +kernel
theorem singleFront01 : singleCheck (shelf false) frontHeaders 0 1 = true := by decide +kernel
theorem twinFront01 : twinCheck (shelf false) frontHeaders 0 1 = true := by decide +kernel
theorem singleFront10 : singleCheck (shelf false) frontHeaders 1 0 = true := by decide +kernel
theorem twinFront10 : twinCheck (shelf false) frontHeaders 1 0 = true := by decide +kernel
theorem singleFront11 : singleCheck (shelf false) frontHeaders 1 1 = true := by decide +kernel
theorem twinFront11 : twinCheck (shelf false) frontHeaders 1 1 = true := by decide +kernel

theorem checkedFront : Checked (shelf false) frontHeaders where
  single s t := by
    fin_cases s <;> fin_cases t
    exacts [singleFront00,singleFront01,singleFront10,singleFront11]
  twin s t := by
    fin_cases s <;> fin_cases t
    exacts [twinFront00,twinFront01,twinFront10,twinFront11]

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the transposed active-law headers for the rear direction.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 36000000
attribute [local instance 10] Classical.propDecidable

namespace Ranked.Strip
set_option maxRecDepth 30000

headerStrip rearHeaders 1
theorem singleRear00 : singleCheck (shelf true) rearHeaders 0 0 = true := by decide +kernel
theorem twinRear00 : twinCheck (shelf true) rearHeaders 0 0 = true := by decide +kernel
theorem singleRear01 : singleCheck (shelf true) rearHeaders 0 1 = true := by decide +kernel
theorem twinRear01 : twinCheck (shelf true) rearHeaders 0 1 = true := by decide +kernel
theorem singleRear10 : singleCheck (shelf true) rearHeaders 1 0 = true := by decide +kernel
theorem twinRear10 : twinCheck (shelf true) rearHeaders 1 0 = true := by decide +kernel
theorem singleRear11 : singleCheck (shelf true) rearHeaders 1 1 = true := by decide +kernel
theorem twinRear11 : twinCheck (shelf true) rearHeaders 1 1 = true := by decide +kernel

theorem checkedRear : Checked (shelf true) rearHeaders where
  single s t := by
    fin_cases s <;> fin_cases t
    exacts [singleRear00,singleRear01,singleRear10,singleRear11]
  twin s t := by
    fin_cases s <;> fin_cases t
    exacts [twinRear00,twinRear01,twinRear10,twinRear11]

end Ranked.Strip

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify six compact paired updates against the signed active-law library.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Ranked.Strip (checkedRear checkedFront rearHeaders frontHeaders)
variable {q n : ℕ} {A T Z : Sheet} {D : Gradient}

theorem first_earned (h : initial q rearHeaders T)
    (g : (firstCard q T).check false frontHeaders Gradient.unit Z) : Earned q 1 Z where
  smooth := check_rise g
  done U P hr := by
    refine (initial_layer checkedRear checkedFront h g).advance P ?_ (hr 0)
    rw [start_offer]
    exact (Fixed.bounds q).price U _

theorem next_earned (a : Earned q n A) (h : (front q A).check true rearHeaders D T)
    (g : (back q T).check false frontHeaders D Z) : Earned q (n+1) Z where
  smooth := check_rise g
  done U P hr :=
    (next_layer checkedRear checkedFront a.smooth h g).advance P
      (a.done U _ (fun i => hr i.succ)) (hr 0)

theorem final_earned (a : Earned q 6 Z) (U : ℕ) :
    standing q U Paired.start (main q Z).offer :=
  a.done U Paired.start (fun i => by unfold Paired.start; omega)

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
