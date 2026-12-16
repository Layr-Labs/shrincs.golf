-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveOpen

/-! A generating function for the two early columns. One monomial records
both paths, the *same* vector of leaf occupancies, and the suffix classes.
Products concatenate visitors. The four rank prices are applied only after
multiplication, so the two second-column tests see the same full siblings. -/
namespace Pair54.Row.Live.Pairs.Early.Collect
open ShrincsGolfCandidate.CodeW Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
variable {q : ℕ}

abbrev Leaf := Fin 16
abbrev Seen := Leaf → ℕ
abbrev Frame := (Shape × Shape) × (Shape × Shape) × Seen × Pop
abbrev Series := AddMonoidAlgebra ℤ Frame

def unitAt {α : Type} [DecidableEq α] (i : α) : α → ℕ :=
  fun j => if i = j then 1 else 0

def arm (c : Fin 4) (x : Leaf) : Shape :=
  if c = 0 then unitAt (depth x.val) else 0

def visit (u z y : Leaf) : Frame :=
  let c := Mean.clsN 0 u.val 0
  let d := Mean.clsN 0 u.val 2
  let e := Mean.nt 0 c 0 z.val
  let f := Mean.nt 0 d 0 z.val
  ((arm c z, arm d z), (arm e y,arm f y),
    (if e ≤ 1 then unitAt y else 0), unitAt (Mean.nt 1 e 0 y.val))

def mask (o : Seen) :=
  (range 4).filter fun j => ∀ x ∈ sibling (origin 1) j, 0 < o (Fin.ofNat 16 x)

def asLeaf (x : Branch 1) : Leaf := x

def frame (v : Start q) (z : Leaves q 0) (y : Leaves q 1) : Frame :=
  ((shape (left v) z,shape (right v) z),
    (shape (child (left v) z) y,shape (child (right v) z) y),
    (fun x => ((group (child (left v) z)).filter fun i => asLeaf (y i) = x).card),
    finalPop v z y)

theorem arms {r : Fin 15} (κ : State q) (z : Leaves q r) (w : Fin q → Leaf)
    (hw : ∀ i, (w i).val = (z i).val) :
    (∑ i, arm (κ i) (w i)) = shape κ z := by
  funext d
  simp only [Finset.sum_apply,shape,layer,filter_filter,card_filter,arm,ite_apply,unitAt,
    Pi.zero_apply,hw,ite_and]

theorem frame_sum (x : Fin q → Visit) :
    (∑ i, visit (x i).1 (x i).2.1 (x i).2.2) =
      frame ((columns q x).1) ((columns q x).2.1) ((columns q x).2.2) := by
  let v := (columns q x).1
  let z := (columns q x).2.1
  let y := (columns q x).2.2
  simp only [Prod.fst_sum,Prod.snd_sum,frame,Prod.ext_iff]
  refine ⟨⟨arms (left v) z (fun i => (x i).2.1) (fun _ => rfl),
    arms (right v) z (fun i => (x i).2.1) (fun _ => rfl)⟩,
    ⟨arms (child (left v) z) y (fun i => (x i).2.2) (fun _ => rfl),
    arms (child (right v) z) y (fun i => (x i).2.2) (fun _ => rfl)⟩,?_,?_⟩
  · funext j
    change (∑ i, if child (left v) z i ≤ 1 then unitAt (asLeaf (y i)) else 0) j =
      ((group (child (left v) z)).filter fun i => asLeaf (y i) = j).card
    simp only [Finset.sum_apply,group,filter_filter,card_filter,ite_apply,unitAt,
      Pi.zero_apply,ite_and]
  · funext c
    change (∑ i, unitAt (child (child (left v) z) y i)) c = finalPop v z y c
    simp only [Finset.sum_apply,unitAt,finalPop,population,card_filter]

theorem seen_eq (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    mask (frame v z y).2.2.1 = shared v z y := by
  classical
  unfold mask shared full
  apply filter_congr
  intro j _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have hx' : x < 16 := mem_range.mp (mem_filter.mp hx).1
  have eq : ∀ i, asLeaf (y i) = Fin.ofNat 16 x ↔ (y i).val = x := by
    intro i
    rw [Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt hx']
    rfl
  simp only [frame,card_pos,Finset.Nonempty,mem_filter,group,mem_univ,true_and,eq]

theorem seen_size (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    ∑ i, (frame v z y).2.2.1 i = (group (child (left v) z)).card := by
  simp only [frame,card_filter]
  rw [sum_comm]
  simp

def passes (p : Frame) :=
  0 < size p.2.1.1 ∧ 0 < size p.2.1.2 ∧ size p.1.1 ≤ 7 ∧ size p.1.2 ≤ 7 ∧
  ∑ i, p.2.2.1 i ≤ 6 ∧ p.2.2.2 0 + p.2.2.2 1 ≤ 6

theorem passes_iff (v : Start q) (z : Leaves q 0) (y : Leaves q 1) :
    passes (frame v z y) ↔ cut 7 6 v z y := by
  classical
  rw [passes,seen_size,cut,decide_eq_true_eq]
  simp only [frame,size_shape,card_pos,Finset.Nonempty,layer,mem_filter,mem_univ,true_and,active,and_assoc]

abbrev Quote := Shape → Shape → Finset ℕ → Shape → Shape → ℤ

def books (s t : Bool) (k : ℕ) : Quote := fun x y m z w =>
  priceZ s k 0 ∅ x * priceZ t k 0 ∅ y * (priceZ s k 1 m z * priceZ t k 1 m w)

def common (k : ℕ) (rate : Finset ℕ → Shape → ℤ) : Quote := fun x y m z w =>
  priceZ false k 0 ∅ x * priceZ false k 0 ∅ y * (rate m z * rate m w)

def amount (F : Quote) (m : Finset ℕ) (p : Frame) : ℤ :=
  let slots := size p.1.1 + size p.1.2 + (size p.2.1.1 + size p.2.1.2)
  F p.1.1 p.1.2 m p.2.1.1 p.2.1.2 * 512^(20 - slots)

open Classical in
def fixed (F : Quote) (a b h : ℕ) (m : Finset ℕ) (p : Frame) : ℤ :=
  if p.2.2.2 0 = a ∧ p.2.2.2 1 = b ∧ p.2.2.2 2 = h then
    if passes p then amount F m p else 0
  else 0

def charge (F : Quote) (a b h : ℕ) (p : Frame) := fixed F a b h (mask p.2.2.1) p

def quoted (F : Quote) (x : Fin q → Visit) :=
  let v := (columns q x).1
  let z := (columns q x).2.1
  let y := (columns q x).2.2
  if cut 7 6 v z y then
    F (shape (left v) z) (shape (right v) z) (shared v z y)
      (shape (child (left v) z) y) (shape (child (right v) z) y) * 512^(20 - slots v z)
  else 0

def totalAt (F : Quote) (q a b h : ℕ) :=
  ∑ x : Fin q → Visit, if pop x 0 = a ∧ pop x 1 = b ∧ pop x 2 = h then quoted F x else 0

theorem charge_eq (F : Quote) (a b h : ℕ) (x : Fin q → Visit) :
    charge F a b h (∑ i, visit (x i).1 (x i).2.1 (x i).2.2) =
      if pop x 0 = a ∧ pop x 1 = b ∧ pop x 2 = h then quoted F x else 0 := by
  rw [frame_sum,charge,fixed]
  simp only [passes_iff,amount,seen_eq]
  simp only [frame,size_shape,pop,quoted,slots]
  congr 1

def point (p : Frame) : Series := AddMonoidAlgebra.single p 1

def applyPrice (f : Frame → ℤ) : Series →+ ℤ :=
  liftNC (AddMonoidHom.id ℤ) (fun x => f x.toAdd)

theorem apply_point (f : Frame → ℤ) (p : Frame) : applyPrice f (point p) = f p := by
  rw [applyPrice,point,liftNC_single]
  exact one_mul _

def draw : Series :=
  ∑ i : Visit, point (visit i.1 i.2.1 i.2.2)

theorem power (q : ℕ) :
    draw^q = ∑ x : Fin q → Visit, point (∑ i, visit (x i).1 (x i).2.1 (x i).2.2) := by
  rw [show draw^q = ∏ _i : Fin q, draw by simp]
  unfold draw point
  rw [Fintype.prod_sum (κ := fun _ : Fin q => Visit)]
  simp only [prod_single,prod_const_one]

def bill (F : Quote) (a b h : ℕ) := applyPrice (charge F a b h)

theorem bill_eq (F : Quote) (q a b h : ℕ) :
    totalAt F q a b h = bill F a b h (draw^q) := by
  simp only [power,bill,map_sum,apply_point,charge_eq,totalAt]

theorem point_add (x y : Frame) : point (x+y) = point x * point y := by
  rw [point,point,point,single_mul_single,one_mul]

/-- Variables for first and second exact owners, occupancy and suffix classes. -/
def start (a b : Shape) := point ((a,b),0,0,0)
def nextArm (a b : Shape) := point (0,(a,b),0,0)
def leaf (i : Leaf) := point (0,0,unitAt i,0)
def endAt (i : Fin 4) := point (0,0,0,unitAt i)

def nextVisit (e f : Fin 4) (y : Leaf) : Series :=
  point (0,(arm e y,arm f y),if e ≤ 1 then unitAt y else 0,unitAt (Mean.nt 1 e 0 y.val))

def step (e f : Fin 4) := ∑ y : Leaf, nextVisit e f y

def row (c d : Fin 4) := ∑ z : Leaf,
  start (arm c z) (arm d z) * step (Mean.nt 0 c 0 z.val) (Mean.nt 0 d 0 z.val)

theorem visit_eq (u z y : Leaf) :
    point (visit u z y) =
      let c := Mean.clsN 0 u.val 0
      let d := Mean.clsN 0 u.val 2
      start (arm c z) (arm d z) * nextVisit (Mean.nt 0 c 0 z.val) (Mean.nt 0 d 0 z.val) y := by
  simp only [visit,start,nextVisit,← point_add,Prod.mk_add_mk,zero_add,add_zero]

theorem draw_eq : draw = ∑ u : Leaf, row (Mean.clsN 0 u.val 0) (Mean.clsN 0 u.val 2) := by
  change (∑ i : Leaf × Leaf × Leaf, point (visit i.1 i.2.1 i.2.2)) = _
  simp only [Fintype.sum_prod_type,visit_eq,row,step,mul_sum]

section
variable {R : Type} [CommRing R]

theorem sixteen (f : Leaf → R) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem labels (g : Fin 4 → Fin 4 → R) :
    (∑ u : Leaf, g (Mean.clsN 0 u.val 0) (Mean.clsN 0 u.val 2)) =
    g 0 2 + g 2 0 + (6*g 2 2 + 8*g 3 3) := by
  rw [sixteen]
  change g 0 2 + (g 3 3 + (g 2 0 + (g 3 3 + (g 2 2 + (g 3 3 + (g 2 2 + (g 3 3 +
    (g 2 2 + (g 3 3 + (g 2 2 + (g 3 3 + (g 2 2 + (g 3 3 + (g 2 2 + g 3 3)))))))))))))) = _
  ring

def side (A : Fin 5 → R) (hit low far : R) :=
  A 4 * hit + (2*A 0 + A 1) * low + (6*A 0 + 3*A 1 + 2*A 2 + A 3) * far

theorem owner (A : Fin 5 → R) (g : Fin 4 → Fin 4 → R) :
    (∑ z : Leaf, A (depth z.val) * g (Mean.nt 0 0 0 z.val) (Mean.nt 0 2 0 z.val)) =
    side A (g 0 1) (g 2 2) (g 3 3) := by
  rw [sixteen]
  change A 4 * g 0 1 + (A 3 * g 3 3 + (A 2 * g 3 3 + (A 2 * g 3 3 +
    (A 1 * g 2 2 + (A 1 * g 3 3 + (A 1 * g 3 3 + (A 1 * g 3 3 +
    (A 0 * g 2 2 + (A 0 * g 3 3 + (A 0 * g 3 3 + (A 0 * g 3 3 +
    (A 0 * g 2 2 + (A 0 * g 3 3 + (A 0 * g 3 3 + A 0 * g 3 3)))))))))))))) = _
  unfold side
  ring

theorem other (g : Fin 4 → Fin 4 → R) :
    6 * (∑ z : Leaf, g (Mean.nt 0 2 0 z.val) (Mean.nt 0 2 0 z.val)) +
    8 * (∑ z : Leaf, g (Mean.nt 0 3 0 z.val) (Mean.nt 0 3 0 z.val)) =
      6 * g 1 1 + 50 * g 2 2 + 168 * g 3 3 := by
  rw [sixteen,sixteen]
  change 6 * (g 1 1 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 +
    (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + g 3 3))))))))))))))) +
    8 * (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 +
    (g 2 2 + (g 3 3 + (g 3 3 + (g 3 3 + (g 2 2 + (g 3 3 + (g 3 3 + g 3 3))))))))))))))) = _
  ring
end

theorem blank : point 0 = 1 := rfl
theorem start_zero : start 0 0 = 1 := blank
theorem next_zero : nextArm 0 0 = 1 := blank

def L (i : Fin 5) := start (unitAt i) 0
def R (i : Fin 5) := start 0 (unitAt i)
def U (i : Fin 5) := nextArm (unitAt i) 0
def V (i : Fin 5) := nextArm 0 (unitAt i)

theorem first : draw =
    side L (step 0 1) (step 2 2) (step 3 3) +
    side R (step 1 0) (step 2 2) (step 3 3) +
    (6 * step 1 1 + 50 * step 2 2 + 168 * step 3 3) := by
  rw [draw_eq,labels row,← owner L step,← owner R (fun i j => step j i),← other step]
  simp [row,arm,L,R,start_zero]

section
variable {A : Type} [CommRing A]

def openStep (B : Fin 5 → A) (Y : Leaf → A) (F : Fin 4 → A) :=
  B 4 * (Y 0 * F 0) + B 3 * (Y 1 * F 3) +
  B 2 * ((Y 2 + Y 3) * F 3) + B 1 * ((Y 4 + Y 5 + Y 6 + Y 7) * F 3) +
  B 0 * (Y 8 * F 2 + (Y 9 + Y 10 + Y 11 + Y 12 + Y 13 + Y 14 + Y 15) * F 3)

theorem opened (B : Fin 5 → A) (Y : Leaf → A) (F : Fin 4 → A) :
    (∑ y : Leaf, B (depth y.val) * (Y y * F (Mean.nt 1 0 0 y.val))) = openStep B Y F := by
  rw [sixteen]
  change B 4 * (Y 0 * F 0) + (B 3 * (Y 1 * F 3) + (B 2 * (Y 2 * F 3) +
    (B 2 * (Y 3 * F 3) + (B 1 * (Y 4 * F 3) + (B 1 * (Y 5 * F 3) +
    (B 1 * (Y 6 * F 3) + (B 1 * (Y 7 * F 3) + (B 0 * (Y 8 * F 2) +
    (B 0 * (Y 9 * F 3) + (B 0 * (Y 10 * F 3) + (B 0 * (Y 11 * F 3) +
    (B 0 * (Y 12 * F 3) + (B 0 * (Y 13 * F 3) + (B 0 * (Y 14 * F 3) +
    B 0 * (Y 15 * F 3))))))))))))))) = _
  unfold openStep
  ring

theorem outside (F : Fin 4 → A) (e : Fin 4) :
    (∑ y : Leaf, F (Mean.nt 1 e 0 y.val)) =
    F (Mean.nt 1 e 0 0) + F 2 + 14 * F 3 := by
  rw [sixteen]
  change F (Mean.nt 1 e 0 0) + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 +
    (F 2 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + (F 3 + F 3)))))))))))))) = _
  ring
end

theorem next_eq (e f : Fin 4) (y : Leaf) :
    nextVisit e f y = nextArm (arm e y) (arm f y) *
      ((if e ≤ 1 then leaf y else 1) * endAt (Mean.nt 1 e 0 y.val)) := by
  unfold nextVisit nextArm endAt leaf
  split <;> simp only [← blank,← point_add,Prod.mk_add_mk,zero_add,add_zero]

theorem same_hit (y : Leaf) : Mean.nt 1 1 0 y.val = Mean.nt 1 0 0 y.val := by
  unfold Mean.nt
  split <;> rfl

theorem second_left : step 0 1 = openStep U leaf endAt := by
  rw [← opened]
  simp [step,next_eq,arm,U]

theorem second_right : step 1 0 = openStep V leaf endAt := by
  rw [← opened]
  simp [step,next_eq,arm,V,same_hit]

theorem second_other : step 1 1 = openStep (fun _ => 1) leaf endAt := by
  rw [← opened]
  simp [step,next_eq,arm,same_hit,next_zero]

def low := endAt 1 + endAt 2 + 14 * endAt 3
def far := endAt 2 + endAt 2 + 14 * endAt 3

theorem second_low : step 2 2 = low := by
  rw [step]
  simp [next_eq,arm,next_zero,show ¬(2:Fin 4) ≤ 1 by decide,outside]
  rfl

theorem second_far : step 3 3 = far := by
  rw [step]
  simp [next_eq,arm,next_zero,show ¬(3:Fin 4) ≤ 1 by decide,outside]
  rfl

def leftSide := side L (openStep U leaf endAt) low far
def rightSide := side R (openStep V leaf endAt) low far
def background := 6 * openStep (fun _ => 1) leaf endAt + 50 * low + 168 * far

theorem grouped : draw = leftSide + rightSide + background := by
  rw [first,second_left,second_right,second_other,second_low,second_far]
  rfl

def weight (q i j : ℕ) := q.choose i * (q-i).choose j

def allocated (q i j : ℕ) :=
  leftSide^i * rightSide^j * background^(q-i-j)

theorem split_pow {A : Type} [CommRing A] (x y z : A) (q : ℕ) :
    (x+y+z)^q = ∑ i ∈ range (q+1), ∑ j ∈ range (q-i+1),
      (weight q i j : A) * (x^i * y^j * z^(q-i-j)) := by
  rw [add_assoc,add_pow]
  apply sum_congr rfl
  intro i _
  rw [add_pow,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [weight,Nat.cast_mul]
  ring

theorem bill_scale (F : Quote) (a b h n : ℕ) (u : Series) :
    bill F a b h (n * u) = (n:ℤ) * bill F a b h u := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem total_split (F : Quote) (q a b h : ℕ) :
    totalAt F q a b h = ∑ i ∈ range (q+1), ∑ j ∈ range (q-i+1),
      (weight q i j : ℤ) * bill F a b h (allocated q i j) := by
  rw [bill_eq,grouped,split_pow]
  simp only [map_sum,bill_scale,allocated]

/-- Test the support by arbitrary additive functionals. This also handles
intermediate polynomials with signed weights. -/
def carries (P : Frame → Prop) (u : Series) :=
  ∀ f : Series →+ ℤ, (∀ p, P p → f (point p) = 0) → f u = 0

variable {P Q W : Frame → Prop} {u v : Series}

theorem atom {p : Frame} (hp : P p) : carries P (point p) :=
  fun _ h => h p hp

theorem carries.plus (hu : carries P u) (hv : carries P v) : carries P (u+v) := by
  intro f h
  rw [map_add,hu f h,hv f h,add_zero]

theorem carries.change (hu : carries P u) (h : ∀ p, P p → Q p) : carries Q u :=
  fun f h0 => hu f fun p hp => h0 p (h p hp)

theorem carries.times (hu : carries P u) (hv : carries Q v)
    (h : ∀ p r, P p → Q r → W (p+r)) : carries W (u*v) := by
  intro f h0
  refine hu (f.comp (AddMonoidHom.mulRight v)) ?_
  intro p hp
  refine hv (f.comp (AddMonoidHom.mulLeft (point p))) ?_
  intro r hr
  change f (point p * point r) = 0
  rw [← point_add,h0 _ (h p r hp hr)]

theorem carries.scale (hu : carries P u) (n : ℕ) : carries P (n*u) := by
  intro f h
  rw [← nsmul_eq_mul,map_nsmul,hu f h,smul_zero]

theorem carries_sum {α : Type} [Fintype α] {f : α → Series} (h : ∀ i, carries P (f i)) :
    carries P (∑ i, f i) := by
  intro g h0
  rw [map_sum]
  exact sum_eq_zero fun i _ => h i g h0

def degree (i j : ℕ) (p : Frame) := size p.1.1 = i ∧ size p.1.2 = j

theorem plus_size (x y : Shape) : size (x+y) = size x + size y := by
  simp [size,sum_add_distrib]

theorem degree_add {i j l m : ℕ} {p r : Frame} (h : degree i j p) (e : degree l m r) :
    degree (i+l) (j+m) (p+r) := by
  simp only [degree,Prod.fst_add,Prod.snd_add,plus_size,h.1,h.2,e.1,e.2,and_self]

theorem power_degree {i j : ℕ} (hu : carries (degree i j) u) (n : ℕ) :
    carries (degree (n*i) (n*j)) (u^n) := by
  induction n with
  | zero =>
    rw [pow_zero,← blank]
    apply atom
    simp [degree,size]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    exact ih.times hu fun _ _ => degree_add

theorem step_degree (e f : Fin 4) : carries (degree 0 0) (step e f) := by
  apply carries_sum
  intro i
  apply atom
  simp [degree,size]

theorem row_degree (c d : Fin 4) :
    carries (degree (if c = 0 then 1 else 0) (if d = 0 then 1 else 0)) (row c d) := by
  have E (c : Fin 4) (x : Leaf) : size (arm c x) = if c = 0 then 1 else 0 := by
    unfold arm
    split <;> simp [size,unitAt]
  apply carries_sum
  intro z
  have h : carries (degree (if c = 0 then 1 else 0) (if d = 0 then 1 else 0))
      (start (arm c z) (arm d z)) := atom ⟨E c z,E d z⟩
  exact h.times (step_degree _ _) fun _ _ => degree_add

theorem sides_eq : leftSide = row 0 2 ∧ rightSide = row 2 0 ∧
    background = 6 * row 2 2 + 8 * row 3 3 := by
  unfold leftSide rightSide background
  rw [← second_left,← second_right,← second_other,← second_low,← second_far,
    ← owner L step,← owner R (fun i j => step j i),← other step]
  simp [row,arm,L,R,start_zero]

theorem degree_allocated (q i j : ℕ) : carries (degree i j) (allocated q i j) := by
  rw [allocated,sides_eq.1,sides_eq.2.1,sides_eq.2.2]
  have hi : carries (degree i 0) (row 0 2 ^ i) := by
    simpa using power_degree (row_degree 0 2) i
  have hj : carries (degree 0 j) (row 2 0 ^ j) := by
    simpa using power_degree (row_degree 2 0) j
  have hb : carries (degree 0 0) ((6 * row 2 2 + 8 * row 3 3)^(q-i-j)) := by
    have hu : carries (degree 0 0) (row 2 2) := row_degree 2 2
    have hv : carries (degree 0 0) (row 3 3) := row_degree 3 3
    simpa using power_degree ((hu.scale 6).plus (hv.scale 8)) (q-i-j)
  exact (hi.times hj (W := degree i j) fun _ _ a b => by
    simpa using degree_add a b).times hb fun _ _ => degree_add

theorem trim (F : Quote) (q a b h i j : ℕ) (bad : 7 < i ∨ 7 < j) :
    bill F a b h (allocated q i j) = 0 := by
  apply degree_allocated
  intro p hp
  have no : ¬passes p := by
    intro e
    rw [← hp.1,← hp.2] at bad
    exact bad.elim (not_lt_of_ge e.2.2.1) (not_lt_of_ge e.2.2.2.1)
  simp [bill,apply_point,charge,fixed,no]

theorem trim_range {f : ℕ → ℤ} {n : ℕ} (hn : 8 ≤ n) (h : ∀ i, 7 < i → f i = 0) :
    ∑ i ∈ range n, f i = ∑ i ∈ range 8, f i := by
  symm
  apply sum_subset (range_mono hn)
  intro x _ hx
  exact h x (by simp only [mem_range] at hx; omega)

def short (F : Quote) (q a b h : ℕ) :=
  ∑ i ∈ range 8, ∑ j ∈ range 8,
    (weight q i j : ℤ) * bill F a b h (allocated q i j)

theorem short_eq (hq : 14 ≤ q) (F : Quote) (a b h : ℕ) :
    totalAt F q a b h = short F q a b h := by
  rw [total_split]
  refine (trim_range (by omega) ?_).trans ?_
  · intro i hi
    exact sum_eq_zero fun j _ => by rw [trim _ _ _ _ _ _ _ (.inl hi),mul_zero]
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact trim_range (by omega) fun j hj => by rw [trim _ _ _ _ _ _ _ (.inr hj),mul_zero]

/-! Mask inversion. Only seven leaves can contribute a full sibling. -/
def one : Finset Leaf := {1}
def two : Finset Leaf := {2,3}
def four : Finset Leaf := {4,5,6,7}
def eight : Finset Leaf := {8,9,10,11,12,13,14,15}

def fullAt (o : Seen) (S : Finset Leaf) := decide (∀ i ∈ S, 0 < o i)

def bits (b c d : Bool) : Finset ℕ :=
  (if b then {3} else ∅) ∪ (if c then {2} else ∅) ∪ (if d then {1} else ∅)

theorem no_eight (o : Seen) (h : ∑ i, o i ≤ 6) : ¬∀ i ∈ eight, 0 < o i := by
  intro e
  have H := calc
    8 = ∑ _i ∈ eight, (1:ℕ) := by simp; decide
    _ ≤ ∑ i ∈ eight, o i := sum_le_sum fun i hi => e i hi
    _ ≤ ∑ i, o i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ ≤ 6 := h
  omega

theorem mask_bits (o : Seen) (h : ∑ i, o i ≤ 6) :
    mask o = bits (fullAt o one) (fullAt o two) (fullAt o four) := by
  have eq (j : ℕ) : j ∈ mask o ↔ j < 4 ∧
      fullAt o ((sibling (origin 1) j).image (Fin.ofNat 16)) = true := by
    simp [mask,fullAt]
  have e0 : (sibling (origin 1) 0).image (Fin.ofNat 16) = eight := by decide
  have e1 : (sibling (origin 1) 1).image (Fin.ofNat 16) = four := by decide
  have e2 : (sibling (origin 1) 2).image (Fin.ofNat 16) = two := by decide
  have e3 : (sibling (origin 1) 3).image (Fin.ofNat 16) = one := by decide
  have top : fullAt o eight = false := decide_eq_false (no_eight o h)
  have mem (j : ℕ) (b c d : Bool) : j ∈ bits b c d ↔
      (b = true ∧ j = 3) ∨ (c = true ∧ j = 2) ∨ (d = true ∧ j = 1) := by
    cases b <;> cases c <;> cases d <;> simp [bits]
  ext j
  rw [eq,mem]
  by_cases hj : j < 4
  · interval_cases j <;> simp [e0,e1,e2,e3,top]
  · omega

def miss (o : Seen) (S : Finset Leaf) : ℤ :=
  if ∀ i ∈ S, o i = 0 then 1 else 0

def sign (b : Bool) (n : ℕ) : ℤ :=
  if b then (-1)^n else (if n = 0 then 1 else 0) - (-1)^n

theorem positive_sum (o : Seen) (S : Finset Leaf) :
    ∑ t ∈ S.powerset, (-1:ℤ)^t.card * miss o t = if fullAt o S then 1 else 0 := by
  have e := prod_sub (fun _ : Leaf => (1:ℤ)) (fun i => if o i = 0 then 1 else 0) S
  have g : ∀ i, (1:ℤ) - (if o i = 0 then 1 else 0) = if 0 < o i then 1 else 0 := by
    intro i
    split_ifs <;> omega
  simp only [g,prod_boole,prod_const_one,mul_one] at e
  simp only [miss,fullAt,decide_eq_true_eq]
  refine Eq.trans ?_ (e.symm.trans (by congr 1))
  apply sum_congr rfl
  intro t _
  congr 2

theorem indicator (o : Seen) (S : Finset Leaf) (b : Bool) :
    ∑ t ∈ S.powerset, sign b t.card * miss o t = if fullAt o S = b then 1 else 0 := by
  cases b
  · have e : ∑ t ∈ S.powerset, (if t.card = 0 then 1 else (0:ℤ)) * miss o t = 1 := by
      rw [sum_eq_single_of_mem ∅ (by simp)]
      · simp [miss]
      · intro t _ ht
        simp [ht]
    simp only [sign,Bool.false_eq_true,if_false,sub_mul,sum_sub_distrib,e,positive_sum]
    cases fullAt o S <;> decide
  · exact positive_sum o S

def zeroAt (o : Seen) : Seen := fun i => if i = 0 then ∑ x, o x else 0
def flatten (p : Frame) : Frame := (p.1,p.2.1,zeroAt p.2.2.1,p.2.2.2)

theorem flatten_add (p r : Frame) : flatten (p+r) = flatten p + flatten r := by
  simp only [flatten,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
  congr 3
  funext i
  by_cases hi : i = 0 <;> simp [zeroAt,sum_add_distrib,hi]

def avoid (S : Finset Leaf) : Multiplicative Frame →* Series where
  toFun x := if ∀ i ∈ S, x.toAdd.2.2.1 i = 0 then point (flatten x.toAdd) else 0
  map_one' := by
    change (if ∀ i ∈ S, (0:Seen) i = 0 then point (flatten 0) else 0) = 1
    have e : flatten 0 = 0 := by simp [flatten]; funext; simp [zeroAt]
    simp [e,blank]
  map_mul' x y := by
    have eq : (x*y).toAdd = x.toAdd + y.toAdd := rfl
    simp only [eq,Prod.snd_add,Prod.fst_add,Pi.add_apply,
      Nat.add_eq_zero_iff,forall_and,flatten_add,point_add,ite_and]
    split_ifs <;> simp

def restrictTo (S : Finset Leaf) : Series →ₐ[ℤ] Series :=
  AddMonoidAlgebra.lift ℤ Series Frame (avoid S)

theorem project (S : Finset Leaf) (p : Frame) :
    restrictTo S (point p) = if ∀ i ∈ S, p.2.2.1 i = 0 then point (flatten p) else 0 := by
  rw [restrictTo,point,lift_single,one_smul]
  rfl

theorem avoided (S : Finset Leaf) (p : Frame) (f : Frame → ℤ) :
    applyPrice f (restrictTo S (point p)) = miss p.2.2.1 S * f (flatten p) := by
  rw [project,miss]
  split <;> simp [apply_point]

theorem miss_union (o : Seen) (S T : Finset Leaf) :
    miss o (S ∪ T) = miss o S * miss o T := by
  have e : (∀ i ∈ S ∪ T, o i = 0) ↔ (∀ i ∈ S, o i = 0) ∧ (∀ i ∈ T, o i = 0) := by
    simp [or_imp,forall_and]
  unfold miss
  rw [if_congr e rfl rfl]
  split_ifs <;> simp_all

def sieve (i j l : Bool) (f : Frame → ℤ) (x : Series) :=
  ∑ r ∈ one.powerset, ∑ s ∈ two.powerset, ∑ t ∈ four.powerset,
    sign i r.card * sign j s.card * sign l t.card *
      applyPrice f (restrictTo (r ∪ s ∪ t) x)

theorem sieve_point (i j l : Bool) (f : Frame → ℤ) (p : Frame) :
    sieve i j l f (point p) =
      (if fullAt p.2.2.1 one = i then 1 else 0) *
      (if fullAt p.2.2.1 two = j then 1 else 0) *
      (if fullAt p.2.2.1 four = l then 1 else 0) * f (flatten p) := by
  unfold sieve
  rw [← indicator,← indicator,← indicator]
  rw [sum_mul_sum,sum_mul]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  simp only [avoided,miss_union]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

def inverted (f : Finset ℕ → Frame → ℤ) (x : Series) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, sieve i j l (f (bits i j l)) x

theorem inverted_point (f : Finset ℕ → Frame → ℤ) (p : Frame) :
    inverted f (point p) =
      f (bits (fullAt p.2.2.1 one) (fullAt p.2.2.1 two) (fullAt p.2.2.1 four)) (flatten p) := by
  simp only [inverted,sieve_point,ite_mul,zero_mul,one_mul,sum_ite_irrel,
    sum_const_zero,sum_ite_eq,mem_univ,if_true]

theorem fixed_point (F : Quote) (a b h : ℕ) (p : Frame) :
    applyPrice (charge F a b h) (point p) = inverted (fixed F a b h) (point p) := by
  rw [apply_point,inverted_point]
  have ok : passes (flatten p) ↔ passes p := by simp [passes,flatten,zeroAt]
  unfold charge fixed
  split
  next e =>
    rw [if_pos (show (flatten p).2.2.2 0 = a ∧ (flatten p).2.2.2 1 = b ∧
        (flatten p).2.2.2 2 = h from e)]
    by_cases H : passes p
    · rw [if_pos H,if_pos (ok.mpr H),amount]
      simp only [mask_bits _ H.2.2.2.2.1]
      rfl
    · rw [if_neg H,if_neg (mt ok.mp H)]
  next e => rw [if_neg (show ¬((flatten p).2.2.2 0 = a ∧ (flatten p).2.2.2 1 = b ∧
        (flatten p).2.2.2 2 = h) from e)]

theorem inversion (F : Quote) (a b h : ℕ) (x : Series) :
    applyPrice (charge F a b h) x = inverted (fixed F a b h) x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of p => exact fixed_point _ _ _ _ p
  | add u v hu hv =>
    rw [map_add,hu,hv]
    simp only [inverted,sieve,map_add,mul_add,sum_add_distrib]
  | smul r u hu =>
    rw [map_zsmul,hu,zsmul_eq_mul]
    simp only [inverted,sieve,map_zsmul]
    simp only [zsmul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    exact mul_left_comm _ _ _

theorem unchanged (S : Finset Leaf) (p : Frame) (h : p.2.2.1 = 0) :
    restrictTo S (point p) = point p := by
  rw [project,if_pos (by simp [h])]
  have e : zeroAt p.2.2.1 = p.2.2.1 := by rw [h]; funext; simp [zeroAt]
  simp [flatten,e]

theorem projected_leaf (S : Finset Leaf) (y : Leaf) :
    restrictTo S (leaf y) = if y ∈ S then 0 else leaf 0 := by
  have E : zeroAt (unitAt y) = unitAt (0 : Leaf) := by
    funext j
    simp [zeroAt,unitAt,eq_comm]
  unfold leaf
  rw [project]
  by_cases h : y ∈ S
  · rw [if_pos h,if_neg]
    exact fun e => by simpa [unitAt] using e y h
  · rw [if_neg h,if_pos]
    · simp [flatten,E]
    · intro i hi
      exact if_neg (by rintro rfl; contradiction)

theorem projected_group {S T r : Finset Leaf} (hr : T ∩ S = r) :
    restrictTo S (∑ y ∈ T, leaf y) = ((T.card - r.card : ℕ) : Series) * leaf 0 := by
  have he : T \ S = T \ r := by rw [← hr]; ext; simp
  have sub : r ⊆ T := hr ▸ inter_subset_left
  rw [map_sum,← card_sdiff_of_subset sub,← he,← nsmul_eq_mul,← sum_const]
  rw [sdiff_eq_filter,sum_filter]
  exact sum_congr rfl fun i _ => by rw [projected_leaf,ite_not]

def smallStep (B : Fin 5 → Series) (r s t : ℕ) :=
  B 4 * (leaf 0 * endAt 0) + B 3 * (((1-r : ℕ) : Series) * leaf 0 * endAt 3) +
  B 2 * (((2-s : ℕ) : Series) * leaf 0 * endAt 3) +
  B 1 * (((4-t : ℕ) : Series) * leaf 0 * endAt 3) +
  B 0 * (leaf 0 * endAt 2 + (7 * leaf 0) * endAt 3)

theorem projected_step {r s t : Finset Leaf} (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four)
    (B : Fin 5 → Series) (h : ∀ i, restrictTo (r ∪ s ∪ t) (B i) = B i) :
    restrictTo (r ∪ s ∪ t) (openStep B leaf endAt) = smallStep B r.card s.card t.card := by
  let S := r ∪ s ∪ t
  have split : one ∩ S = r ∧ two ∩ S = s ∧ four ∩ S = t := by
    have d : Disjoint one two := by decide
    have e : Disjoint one four := by decide
    have g : Disjoint two four := by decide
    simp only [disjoint_left] at d e g
    refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [S,mem_union,mem_inter] <;> grind
  have outside (i : Leaf) (hi : i = 0 ∨ 8 ≤ i.val) : restrictTo S (leaf i) = leaf 0 := by
    rw [projected_leaf,if_neg]
    have sub : S ⊆ one ∪ two ∪ four := union_subset_union (union_subset_union hr hs) ht
    have E : ∀ i : Leaf, i = 0 ∨ 8 ≤ i.val → i ∉ one ∪ two ∪ four := by decide
    exact fun hin => E i hi (sub hin)
  have he (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
  have ho : restrictTo S (leaf 1) = ((1-r.card : ℕ) : Series) * leaf 0 := by
    simpa [one] using projected_group split.1
  have hw : restrictTo S (leaf 2 + leaf 3) = ((2-s.card : ℕ) : Series) * leaf 0 := by
    have eq : leaf 2 + leaf 3 = ∑ i ∈ two, leaf i := by simp [two]
    rw [eq]
    exact projected_group split.2.1
  have hf : restrictTo S (leaf 4 + leaf 5 + leaf 6 + leaf 7) =
      ((4-t.card : ℕ) : Series) * leaf 0 := by
    have eq : leaf 4 + leaf 5 + leaf 6 + leaf 7 = ∑ i ∈ four, leaf i := by
      simp [four,add_assoc]
    rw [eq]
    exact projected_group split.2.2
  have big : restrictTo S (leaf 9 + leaf 10 + leaf 11 + leaf 12 + leaf 13 + leaf 14 + leaf 15)
      = 7 * leaf 0 := by
    simp only [map_add,outside 9 (by decide),outside 10 (by decide),outside 11 (by decide),
      outside 12 (by decide),outside 13 (by decide),outside 14 (by decide),outside 15 (by decide)]
    ring
  change restrictTo S _ = _
  unfold openStep smallStep
  change ∀ i, restrictTo S (B i) = B i at h
  simp only [map_add] at hw hf big
  simp only [map_add,map_mul,h,he,outside 0 (by decide),outside 8 (by decide),ho,hw,hf,big]

def reduced (q i j r s t : ℕ) :=
  side L (smallStep U r s t) low far ^ i *
  side R (smallStep V r s t) low far ^ j *
  (6 * smallStep (fun _ => 1) r s t + 50 * low + 168 * far) ^ (q-i-j)

theorem projected_allocated (q i j : ℕ) {r s t : Finset Leaf}
    (hr : r ⊆ one) (hs : s ⊆ two) (ht : t ⊆ four) :
    restrictTo (r ∪ s ∪ t) (allocated q i j) = reduced q i j r.card s.card t.card := by
  let S := r ∪ s ∪ t
  have left (i : Fin 5) : restrictTo S (L i) = L i := unchanged S _ rfl
  have right (i : Fin 5) : restrictTo S (R i) = R i := unchanged S _ rfl
  have final (i : Fin 4) : restrictTo S (endAt i) = endAt i := unchanged S _ rfl
  have a : restrictTo S (openStep U leaf endAt) = smallStep U r.card s.card t.card :=
    projected_step hr hs ht U fun _ => unchanged S _ rfl
  have b : restrictTo S (openStep V leaf endAt) = smallStep V r.card s.card t.card :=
    projected_step hr hs ht V fun _ => unchanged S _ rfl
  have c : restrictTo S (openStep (fun _ => 1) leaf endAt) =
      smallStep (fun _ => 1) r.card s.card t.card :=
    projected_step hr hs ht _ fun _ => map_one _
  change restrictTo S _ = _
  simp only [allocated,leftSide,rightSide,background,reduced,side,low,far,map_pow,map_mul,map_add,
    map_ofNat,left,right,final,a,b,c]

def contract (i j l : Bool) (g : ℕ → ℕ → ℕ → ℤ) :=
  ∑ r ∈ range 2, (1:ℕ).choose r •
    ∑ s ∈ range 3, (2:ℕ).choose s •
      ∑ t ∈ range 5, (4:ℕ).choose t • (sign i r * sign j s * sign l t * g r s t)

theorem contract_eq (i j l : Bool) (g : ℕ → ℕ → ℕ → ℤ) :
    (∑ r ∈ one.powerset, ∑ s ∈ two.powerset, ∑ t ∈ four.powerset,
      sign i r.card * sign j s.card * sign l t.card * g r.card s.card t.card) =
      contract i j l g := by
  let F (r s t : ℕ) := sign i r * sign j s * sign l t * g r s t
  rw [sum_powerset_apply_card (x := one)
    (fun r => ∑ s ∈ two.powerset, ∑ t ∈ four.powerset, F r s.card t.card),
    show one.card = 1 by decide,contract]
  apply sum_congr rfl
  intro r _
  rw [sum_powerset_apply_card (x := two) (fun s => ∑ t ∈ four.powerset, F r s t.card),
    show two.card = 2 by decide]
  apply congrArg (_ • ·)
  apply sum_congr rfl
  intro s _
  rw [sum_powerset_apply_card (x := four) (F r s),show four.card = 4 by decide]

theorem contracted (i j l : Bool) (f : Frame → ℤ) (q x y : ℕ) :
    sieve i j l f (allocated q x y) =
      contract i j l (fun r s t => applyPrice f (reduced q x y r s t)) := by
  rw [← contract_eq,sieve]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
  rw [projected_allocated _ _ _ (mem_powerset.mp hr) (mem_powerset.mp hs) (mem_powerset.mp ht)]

def invoice (F : Quote) (q a b h x y : ℕ) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, contract i j l fun r s t =>
    applyPrice (fixed F a b h (bits i j l)) (reduced q x y r s t)

def evaluate (F : Quote) (q a b h : ℕ) :=
  ∑ x ∈ range 8, ∑ y ∈ range 8, (weight q x y : ℤ) * invoice F q a b h x y

theorem evaluate_eq (hq : 14 ≤ q) (F : Quote) (a b h : ℕ) :
    totalAt F q a b h = evaluate F q a b h := by
  rw [short_eq hq]
  simp only [short,bill,inversion,inverted,contracted,evaluate,invoice]

def collected (q k a b h : ℕ) :=
  ∑ v : Bool × Bool, (multiplicity v : ℤ) * evaluate (books v.1 v.2 k) q a b h

theorem collected_eq (hq : 14 ≤ q) (k a b h : ℕ) :
    numerator q k a b h = collected q k a b h := by
  simp only [collected,← evaluate_eq hq]
  rfl

def bounds (q : ℕ) (lo hi : Table) :=
  ∀ a < 8, ∀ b < 7-a, ∀ h < q+1-a-b,
    (lo a b h : ℤ) ≤ collected q 2 a b h ∧ collected q 0 a b h ≤ hi a b h

theorem checks_iff (hq : 14 ≤ q) (lo hi : Table) : Checks q lo hi ↔ bounds q lo hi := by
  simp only [Checks,bounds,collected_eq hq]


/-! Expand a second-column arm by its five shape counts before applying
the sieve. Once the three shapes are added, each sibling contributes
just one scalar depending on its width, population and mask bit. -/

def ways (n a b c d : ℕ) :=
  weight n a b * weight (n-a-b) c d

def enumerate (n : ℕ) {A : Type} [CommRing A] (g : Shape → A) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
  ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
    (ways n a b c d : A) * g ![n-a-b-c-d,d,c,b,a]

def monomial {A : Type} [CommRing A] (B : Fin 5 → A) (v : Shape) :=
  B 4 ^ v 4 * B 3 ^ v 3 * B 2 ^ v 2 * B 1 ^ v 1 * B 0 ^ v 0

theorem five_pow {A : Type} [CommRing A] (B : Fin 5 → A) (n : ℕ) :
    (B 4 + B 3 + B 2 + B 1 + B 0)^n = enumerate n (monomial B) := by
  rw [show B 4 + B 3 + B 2 + B 1 + B 0 = B 4 + B 3 + (B 2 + B 1 + B 0) by ring,
    split_pow,enumerate]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [split_pow]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [ways,Nat.cast_mul]
  change _ = _ * (B 4^a * B 3^b * B 2^c * B 1^d * B 0^(n-a-b-c-d))
  ring

def choices (r s t : ℕ) (v : Shape) :=
  (1-r)^v 3 * (2-s)^v 2 * (4-t)^v 1

def basis (B : Fin 5 → Series) : Fin 5 → Series :=
  ![B 0 * (leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3), B 1 * (leaf 0 * endAt 3),
    B 2 * (leaf 0 * endAt 3), B 3 * (leaf 0 * endAt 3), B 4 * (leaf 0 * endAt 0)]

def scaled (B : Fin 5 → Series) (r s t : ℕ) : Fin 5 → Series :=
  ![B 0,((4-t : ℕ):Series)*B 1,((2-s : ℕ):Series)*B 2,((1-r : ℕ):Series)*B 3,B 4]

theorem scaled_eq (B : Fin 5 → Series) (v : Shape) (r s t : ℕ) :
    monomial (scaled B r s t) v = (choices r s t v : Series) * monomial B v := by
  simp only [monomial,choices,Nat.cast_mul,Nat.cast_pow]
  change B 4 ^ v 4 * (((1-r : ℕ):Series)*B 3) ^ v 3 *
    (((2-s : ℕ):Series)*B 2) ^ v 2 * (((4-t : ℕ):Series)*B 1) ^ v 1 * B 0 ^ v 0 = _
  simp only [mul_pow]
  ring

theorem small_power (B : Fin 5 → Series) (n r s t : ℕ) :
    smallStep B r s t ^ n =
      enumerate n (fun v => (choices r s t v : Series) * monomial (basis B) v) := by
  simp_rw [← scaled_eq,← five_pow]
  apply congrArg (· ^ n)
  change _ = B 4 * (leaf 0 * endAt 0) + ((1-r : ℕ):Series)*(B 3 * (leaf 0 * endAt 3)) +
    ((2-s : ℕ):Series)*(B 2 * (leaf 0 * endAt 3)) + ((4-t : ℕ):Series)*(B 1 * (leaf 0 * endAt 3)) +
    B 0 * (leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3)
  unfold smallStep
  ring

theorem choices_add (r s t : ℕ) (v w : Shape) :
    choices r s t (v+w) = choices r s t v * choices r s t w := by
  simp only [choices,Pi.add_apply,pow_add]
  ring

def openings (n hits : ℕ) (b : Bool) : ℤ :=
  ∑ i ∈ range (n+1), (n.choose i : ℤ) * sign b i * ((n-i : ℕ):ℤ)^hits

def sharedWeight (i j l : Bool) (v : Shape) :=
  openings 1 (v 3) i * openings 2 (v 2) j * openings 4 (v 1) l

theorem contract_choices (i j l : Bool) (v : Shape) (x : ℤ) :
    contract i j l (fun r s t => (choices r s t v : ℤ) * x) = sharedWeight i j l v * x := by
  unfold contract choices sharedWeight openings
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  rw [sum_mul_sum,sum_mul]
  simp only [sum_mul]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

theorem shared_shapes (i j l : Bool) (f : Frame → ℤ) (x : Series)
    (A B C : Fin 5 → Series) (u v w : Shape) :
    contract i j l (fun r s t => applyPrice f
      (x * ((choices r s t u : Series) * monomial A u) *
           ((choices r s t v : Series) * monomial B v) *
           ((choices r s t w : Series) * monomial C w))) =
      sharedWeight i j l (u+v+w) * applyPrice f (x * monomial A u * monomial B v * monomial C w) := by
  rw [← contract_choices]
  apply congrArg (contract i j l)
  funext r s t
  rw [← nsmul_eq_mul (choices r s t (u+v+w)),← map_nsmul,nsmul_eq_mul]
  apply congrArg (applyPrice f)
  rw [choices_add,choices_add,Nat.cast_mul,Nat.cast_mul]
  ring


theorem enumerate_right (n : ℕ) (g : Shape → Series) (x : Series) :
    enumerate n g * x = enumerate n (fun v => g v * x) := by
  simp only [enumerate,sum_mul,mul_assoc]

theorem enumerate_left (n : ℕ) (g : Shape → Series) (x : Series) :
    x * enumerate n g = enumerate n (fun v => x * g v) := by
  rw [mul_comm,enumerate_right]
  exact congrArg (enumerate n) (funext fun _ => mul_comm _ _)

abbrev Family := ℕ → ℕ → ℕ → Series
def scan (i j l : Bool) (f : Frame → ℤ) : Family →+ ℤ where
  toFun g := contract i j l fun r s t => applyPrice f (g r s t)
  map_zero' := by simp [contract]
  map_add' x y := by
    simp only [Pi.add_apply,contract,map_add,mul_add,smul_add,sum_add_distrib]

theorem scan_sum (i j l : Bool) (f : Frame → ℤ) (n : ℕ) (g : ℕ → Family) :
    scan i j l f (fun r s t => ∑ a ∈ range n, g a r s t) =
      ∑ a ∈ range n, scan i j l f (g a) := by
  rw [← map_sum]
  apply congrArg (scan i j l f)
  funext r s t
  simp only [Finset.sum_apply]

theorem scan_shapes (i j l : Bool) (f : Frame → ℤ) (n : ℕ) (g : Shape → Family) :
    scan i j l f (fun r s t => enumerate n (fun v => g v r s t)) =
      enumerate n (fun v => scan i j l f (g v)) := by
  unfold enumerate
  rw [scan_sum i j l f _ (fun a r s t => ∑ b ∈ range (n-a+1),
     ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro a _
  rw [scan_sum i j l f _ (fun b r s t => ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro b _
  rw [scan_sum i j l f _ (fun c r s t => ∑ d ∈ range (n-a-b-c+1),
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro c _
  rw [scan_sum i j l f _ (fun d r s t =>
      (ways n a b c d : Series) * g ![n-a-b-c-d,d,c,b,a] r s t)]
  apply sum_congr rfl
  intro d _
  rw [← nsmul_eq_mul,← map_nsmul]
  apply congrArg (scan i j l f)
  funext r s t
  simp only [Pi.smul_apply,nsmul_eq_mul]

theorem joint_shapes (i j l : Bool) (f : Frame → ℤ) (x : Series) (a b c : ℕ) :
    contract i j l (fun r s t => applyPrice f
      (x * smallStep U r s t ^ a * smallStep V r s t ^ b *
       smallStep (fun _ => 1) r s t ^ c)) =
    enumerate a fun u => enumerate b fun v => enumerate c fun w =>
      sharedWeight i j l (u+v+w) * applyPrice f
        (x * monomial (basis U) u * monomial (basis V) v * monomial (basis (fun _ => 1)) w) := by
  let G (B : Fin 5 → Series) (u : Shape) (r s t : ℕ) :=
    (choices r s t u : Series) * monomial (basis B) u
  change scan i j l f (fun r s t => x * smallStep U r s t ^ a *
    smallStep V r s t ^ b * smallStep (fun _ => 1) r s t ^ c) = _
  simp only [small_power U,enumerate_left,enumerate_right]
  simp only [small_power V,enumerate_left,enumerate_right]
  simp only [small_power,enumerate_left]
  rw [scan_shapes i j l f a (fun u r s t => enumerate b fun v => enumerate c fun w =>
    x * G U u r s t * G V v r s t * G (fun _ => 1) w r s t)]
  apply congrArg (enumerate a)
  funext u
  rw [scan_shapes i j l f b (fun v r s t => enumerate c fun w =>
    x * G U u r s t * G V v r s t * G (fun _ => 1) w r s t)]
  apply congrArg (enumerate b)
  funext v
  rw [scan_shapes i j l f c (fun w r s t =>
    x * G U u r s t * G V v r s t * G (fun _ => 1) w r s t)]
  apply congrArg (enumerate c)
  funext w
  exact shared_shapes i j l f x (basis U) (basis V) (basis (fun _ => 1)) u v w

end
end Pair54.Row.Live.Pairs.Early.Collect
