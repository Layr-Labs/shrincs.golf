-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveCollect

/-! Separate the two first-column prices and the common second-column mask
from the polynomial in the suffix classes. All sums still count labelled draws. -/
namespace Pair54.Row.Live.Pairs.Early.Collect.Terms
open Finset AddMonoidAlgebra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000

theorem size_eq (v : Shape) : size v = v 4 + v 3 + v 2 + v 1 + v 0 := by
  rw [size,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change v 0 + (v 1 + (v 2 + (v 3 + v 4))) = _
  omega

theorem enum_congr {A : Type} [CommRing A] (n : ℕ) {f g : Shape → A}
    (e : ∀ v, size v = n → f v = g v) : enumerate n f = enumerate n g := by
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc =>
    sum_congr rfl fun d hd => congrArg (_ * ·) (e _ ?_)
  rw [size_eq]
  change a + b + c + d + (n-a-b-c-d) = n
  simp only [mem_range] at *
  omega

theorem lift_mark (f : Shape → Frame) (hf : ∀ u v, f (u+v) = f u + f v) (hz : f 0 = 0)
    (v : Shape) : monomial (fun i => point (f (unitAt i))) v = point (f v) := by
  have pow (i : Fin 5) (m : ℕ) : point (f (unitAt i))^m = point (f (m • unitAt i)) := by
    induction m with
    | zero => rw [pow_zero,zero_smul,hz,blank]
    | succ m ih => rw [pow_succ,ih,succ_nsmul,hf,point_add]
  simp only [monomial,pow,← point_add,← hf]
  apply congrArg (fun u => point (f u))
  funext i
  fin_cases i <;> simp [unitAt]

def mix := low + 3 * far
def crowd := 50 * low + 168 * far
def broad := endAt 2 + 7 * endAt 3
def near (v : Shape) := v 0 + v 1
def outer (v : Shape) := v 2 + v 3
def factor (v : Shape) : ℕ := 2^(v 0 + v 2)
def tail (v : Shape) := mix^near v * far^outer v

def basis₀ (A : Fin 5 → Series) (H : Series) : Fin 5 → Series :=
  ![A 0 * (2 * mix), A 1 * mix, A 2 * (2 * far), A 3 * far, A 4 * H]

theorem arm_pow (A : Fin 5 → Series) (H : Series) (i : ℕ) :
    side A H low far ^ i = enumerate i fun v =>
      (factor v : Series) * (monomial A v * tail v * H^(v 4)) := by
  have hs : side A H low far =
      basis₀ A H 4 + basis₀ A H 3 + basis₀ A H 2 + basis₀ A H 1 + basis₀ A H 0 := by
    change _ = A 4 * H + A 3 * far + A 2 * (2*far) + A 1 * mix + A 0 * (2*mix)
    unfold side mix
    ring
  rw [hs,five_pow]
  apply congrArg (enumerate i)
  funext v
  change (A 4 * H)^v 4 * (A 3 * far)^v 3 * (A 2 * (2*far))^v 2 *
    (A 1 * mix)^v 1 * (A 0 * (2*mix))^v 0 = _
  simp only [tail,near,outer,monomial,factor,mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

def finish (v : Shape) :=
  endAt 0 ^ v 4 * broad ^ v 0 * endAt 3 ^ (v 1 + v 2 + v 3)

theorem finish_add (v w : Shape) : finish (v+w) = finish v * finish w := by
  simp only [finish,Pi.add_apply,pow_add]
  ring

theorem second_shape (B : Fin 5 → Series) (v : Shape) :
    monomial (basis B) v = monomial B v * leaf 0 ^ size v * finish v := by
  change (B 4 * (leaf 0 * endAt 0))^v 4 * (B 3 * (leaf 0 * endAt 3))^v 3 *
    (B 2 * (leaf 0 * endAt 3))^v 2 * (B 1 * (leaf 0 * endAt 3))^v 1 *
    (B 0 * (leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3))^v 0 = _
  rw [show leaf 0 * endAt 2 + 7 * leaf 0 * endAt 3 = leaf 0 * broad by unfold broad; ring]
  simp only [finish,size_eq,monomial,mul_pow,pow_add]
  ring

theorem marksL (v : Shape) : monomial L v = start v 0 :=
  lift_mark (fun w => ((w,0),0,0,0)) (by intros; simp) rfl v
theorem marksR (v : Shape) : monomial R v = start 0 v :=
  lift_mark (fun w => ((0,w),0,0,0)) (by intros; simp) rfl v
theorem marksU (v : Shape) : monomial U v = nextArm v 0 :=
  lift_mark (fun w => (0,(w,0),0,0)) (by intros; simp) rfl v
theorem marksV (v : Shape) : monomial V v = nextArm 0 v :=
  lift_mark (fun w => (0,(0,w),0,0)) (by intros; simp) rfl v

def suffix (p : Frame) := p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = 0

theorem closed {x y : Series} (hx : carries suffix x) (hy : carries suffix y) :
    carries suffix (x*y) := hx.times hy (by
  rintro p r ⟨a,b,c⟩ ⟨d,e,f⟩
  simp [suffix,a,b,c,d,e,f])

theorem degree_zero {x : Series} (hx : carries suffix x) (n : ℕ) :
    carries suffix (x^n) := by
  induction n with
  | zero => rw [pow_zero,← blank]; exact atom ⟨rfl,rfl,rfl⟩
  | succ n ih => rw [pow_succ]; exact closed ih hx

theorem ends (i : Fin 4) : carries suffix (endAt i) := atom ⟨rfl,rfl,rfl⟩
theorem low_ok : carries suffix low :=
  ((ends 1).plus (ends 2)).plus (by simpa using (ends 3).scale 14)
theorem far_ok : carries suffix far :=
  ((ends 2).plus (ends 2)).plus (by simpa using (ends 3).scale 14)
theorem mix_ok : carries suffix mix :=
  low_ok.plus (by simpa using far_ok.scale 3)
theorem crowd_ok : carries suffix crowd := by
  simpa [crowd] using (low_ok.scale 50).plus (far_ok.scale 168)
theorem tail_ok (v : Shape) : carries suffix (tail v) :=
  closed (degree_zero mix_ok _) (degree_zero far_ok _)
theorem finish_ok (v : Shape) : carries suffix (finish v) :=
  closed (closed (degree_zero (ends 0) _)
    (degree_zero (show carries suffix broad from
      (ends 2).plus (by simpa using (ends 3).scale 7)) _)) (degree_zero (ends 3) _)


abbrev Rate := Finset ℕ → Shape → ℤ

def front (k : ℕ) (u : Shape) :=
  if size u ≤ 7 then priceZ false k 0 ∅ u * 512^(7-size u) else 0

def rear (rate : Rate) (m : Finset ℕ) (n : ℕ) (v w : Shape) :=
  if 0 < size v ∧ 0 < size w ∧ n ≤ 6 then
    rate m v * rate m w * 512^(6-(size v + size w)) else 0

def select (a b h : ℕ) (p : Frame) : ℤ :=
  if p.2.2.2 0 = a ∧ p.2.2.2 1 = b ∧ p.2.2.2 2 = h ∧ a+b ≤ 6 then 1 else 0

def stamp (u v x y : Shape) (n : ℕ) : Frame :=
  ((u,v),(x,y),n • unitAt 0,0)

theorem padding (a b h A B H i j x y n : ℕ) (hn : x+y ≤ n) (r s t : ℤ) :
    (if A = a ∧ B = b ∧ H = h then
      if 0 < x ∧ 0 < y ∧ i ≤ 7 ∧ j ≤ 7 ∧ n ≤ 6 ∧ A + B ≤ 6 then
        r * s * t * 512^(20-(i+j+(x+y))) else 0 else 0) =
    (if i ≤ 7 then r * 512^(7-i) else 0) * (if j ≤ 7 then s * 512^(7-j) else 0) *
    (if 0 < x ∧ 0 < y ∧ n ≤ 6 then t * 512^(6-(x+y)) else 0) *
    (if A = a ∧ B = b ∧ H = h ∧ a+b ≤ 6 then 1 else 0) := by
  by_cases ok : A = a ∧ B = b ∧ H = h ∧ 0 < x ∧ 0 < y ∧ i ≤ 7 ∧ j ≤ 7 ∧ n ≤ 6 ∧ a + b ≤ 6
  · obtain ⟨rfl,rfl,rfl,hx,hy,hi,hj,hn',hab⟩ := ok
    simp only [hx,hy,hi,hj,hn',hab,and_self,if_true]
    rw [show 20-(i+j+(x+y)) = (7-i)+(7-j)+(6-(x+y)) by omega,pow_add,pow_add]
    ring
  · split_ifs <;> solve | simp only [zero_mul,mul_zero] | omega

theorem stamp_eq (k a b h : ℕ) (rate : Rate) (m : Finset ℕ) (u v x y : Shape)
    (n : ℕ) (hn : size x + size y ≤ n) (p : Frame) (hp : suffix p) :
    fixed (common k rate) a b h m (stamp u v x y n + p) =
      front k u * front k v * rear rate m n x y * select a b h p := by
  classical
  have sm : ∑ i : Leaf, (n • unitAt (0 : Leaf)) i = n := by simp [unitAt]
  simp only [fixed,stamp,Prod.fst_add,Prod.snd_add,hp.1,hp.2.1,hp.2.2,zero_add,add_zero,
    passes,sm,amount,common,select,front,rear]
  exact padding _ _ _ _ _ _ _ _ _ _ _ hn _ _ _

theorem strip (k a b h : ℕ) (rate : Rate) (m : Finset ℕ) (u v x y : Shape)
    (n : ℕ) (hn : size x + size y ≤ n) {P : Series} (ok : carries suffix P) :
    applyPrice (fixed (common k rate) a b h m) (point (stamp u v x y n) * P) =
      front k u * front k v * rear rate m n x y * applyPrice (select a b h) P := by
  let f := (applyPrice (fixed (common k rate) a b h m)).comp
    (AddMonoidHom.mulLeft (point (stamp u v x y n)))
  let g := (AddMonoidHom.mulLeft (front k u * front k v * rear rate m n x y)).comp
    (applyPrice (select a b h))
  apply sub_eq_zero.mp
  refine ok (f-g) fun p hp => ?_
  change applyPrice _ (point _ * point p) - _ * applyPrice _ (point p) = (0:ℤ)
  rw [← point_add,apply_point,apply_point,stamp_eq k a b h rate m u v x y n hn _ hp,sub_self]

theorem leaf_power (n : ℕ) : leaf 0 ^ n = point (0,0,n • unitAt 0,0) := by
  induction n with
  | zero => simp [← blank]; rfl
  | succ n ih =>
    rw [pow_succ,ih,leaf,← point_add,succ_nsmul]
    simp

def base (u v : Shape) (P : Series) := monomial L u * monomial R v * P

theorem join (u v x y z : Shape) (P : Series) :
    base u v P * monomial (basis U) x * monomial (basis V) y *
      monomial (basis (fun _ => 1)) z =
    point (stamp u v x y (size (x+y+z))) * (P * finish (x+y+z)) := by
  have hg : monomial (fun _ => (1:Series)) z = 1 := by simp [monomial]
  have hw : point (stamp u v x y (size (x+y+z))) =
      start u 0 * start 0 v * nextArm x 0 * nextArm 0 y * leaf 0 ^ size (x+y+z) := by
    rw [leaf_power]
    simp only [start,nextArm,← point_add,stamp,Prod.mk_add_mk,zero_add,add_zero]
  rw [hw,base,second_shape,second_shape,second_shape,hg,marksL,marksR,marksU,marksV,
    finish_add,finish_add,plus_size,plus_size,pow_add,pow_add]
  ring

def secondCost (rate : Rate) (i j l : Bool) (x y z : Shape) :=
  sharedWeight i j l (x+y+z) * rear rate (bits i j l) (size (x+y+z)) x y

def lastSum (rate : Rate) (i j l : Bool) (a b h X Y Z : ℕ) (P : Series) :=
  enumerate X fun x => enumerate Y fun y => enumerate Z fun z =>
    secondCost rate i j l x y z * applyPrice (select a b h) (P * finish (x+y+z))

theorem enum_mul (n : ℕ) (g : Shape → ℤ) (x : ℤ) :
    x * enumerate n g = enumerate n (fun v => x * g v) := by
  simp only [enumerate,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem billed (rate : Rate) (i j l : Bool) (k a b h X Y Z : ℕ) (u v : Shape)
    {P : Series} (ok : carries suffix P) :
    contract i j l (fun r s t => applyPrice (fixed (common k rate) a b h (bits i j l))
      (base u v P * smallStep U r s t ^ X * smallStep V r s t ^ Y *
       smallStep (fun _ => 1) r s t ^ Z)) =
    front k u * front k v * lastSum rate i j l a b h X Y Z P := by
  rw [joint_shapes,lastSum]
  simp only [enum_mul]
  refine enum_congr _ fun x _ => enum_congr _ fun y _ => enum_congr _ fun z _ => ?_
  rw [join,strip _ _ _ _ _ _ _ _ _ _ _ (by rw [plus_size,plus_size]; omega)
    (closed ok (finish_ok _)),secondCost]
  ring


set_option maxHeartbeats 150000
def remainder (u v : Shape) (f z : ℕ) := tail u * tail v * crowd^(f-z)
def term (u v : Shape) (f z : ℕ) : Family := fun r s t =>
  base u v (remainder u v f z) * smallStep U r s t ^ u 4 *
    smallStep V r s t ^ v 4 * smallStep (fun _ => 1) r s t ^ z

def scalar (u v : Shape) (f z : ℕ) := factor u * factor v * f.choose z * 6^z

theorem distribute_aux (a b f : ℕ) (l r x y u v w d e : Series) :
    ((a:Series) * (l * x * u)) * ((b:Series) * (r * y * v)) * (6 * w + d + e)^f =
    ∑ z ∈ range (f+1), ((a * b * f.choose z * 6^z : ℕ) : Series) *
      (l * r * (x * y * (d+e)^(f-z)) * u * v * w^z) := by
  rw [add_assoc (6*w),add_pow,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  ring

theorem distribute (u v : Shape) (f r s t : ℕ) :
    ((factor u : Series) * (monomial L u * tail u * smallStep U r s t ^ u 4)) *
    ((factor v : Series) * (monomial R v * tail v * smallStep V r s t ^ v 4)) *
    (6 * smallStep (fun _ => 1) r s t + 50 * low + 168 * far) ^ f =
    ∑ z ∈ range (f+1), (scalar u v f z : Series) * term u v f z r s t := by
  exact distribute_aux (factor u) (factor v) f (monomial L u) (monomial R v)
    (tail u) (tail v) (smallStep U r s t ^ u 4) (smallStep V r s t ^ v 4)
    (smallStep (fun _ => 1) r s t) (50*low) (168*far)

theorem unpack (q X Y r s t : ℕ) :
    reduced q X Y r s t = enumerate X fun u => enumerate Y fun v =>
      ∑ z ∈ range (q-X-Y+1), (scalar u v (q-X-Y) z : Series) *
        term u v (q-X-Y) z r s t := by
  simp only [reduced,arm_pow L,enumerate_right]
  simp only [arm_pow R,enumerate_left,enumerate_right]
  exact congrArg (enumerate X) (funext fun u => congrArg (enumerate Y)
    (funext fun v => distribute u v (q-X-Y) r s t))

theorem scan_scale (i j l : Bool) (f : Frame → ℤ) (n : ℕ) (g : Family) :
    scan i j l f (fun r s t => (n:Series)*g r s t) = (n:ℤ)*scan i j l f g := by
  rw [← nsmul_eq_mul,← map_nsmul]
  apply congrArg (scan i j l f)
  funext r s t
  simp only [Pi.smul_apply,nsmul_eq_mul]

def pre (k : ℕ) (u : Shape) := (factor u : ℤ) * front k u

def chunk (rate : Rate) (i j l : Bool) (a b h f : ℕ) (u v : Shape) :=
  ∑ z ∈ range (f+1), ((f.choose z : ℤ) * 6^z) *
    lastSum rate i j l a b h (u 4) (v 4) z (remainder u v f z)

theorem slice_eq (rate : Rate) (i j l : Bool) (k q a b h X Y : ℕ) :
    contract i j l (fun r s t => applyPrice (fixed (common k rate) a b h (bits i j l))
      (reduced q X Y r s t)) =
    enumerate X fun u => enumerate Y fun v =>
      pre k u * pre k v * chunk rate i j l a b h (q-X-Y) u v := by
  let f := fixed (common k rate) a b h (bits i j l)
  let N := q-X-Y
  let g (u v : Shape) (z : ℕ) (r s t : ℕ) :=
    (scalar u v N z : Series) * term u v N z r s t
  change scan i j l f (reduced q X Y) = _
  have E : reduced q X Y = fun r s t => enumerate X fun u => enumerate Y fun v =>
      ∑ z ∈ range (N+1), g u v z r s t := funext fun r => funext fun s =>
    funext fun t => unpack _ _ _ _ _ _
  rw [E,scan_shapes i j l f X (fun u r s t => enumerate Y fun v =>
    ∑ z ∈ range (N+1), g u v z r s t)]
  refine enum_congr _ fun u _ => ?_
  rw [scan_shapes i j l f Y (fun v r s t => ∑ z ∈ range (N+1), g u v z r s t)]
  refine enum_congr _ fun v _ => ?_
  rw [scan_sum i j l f _ (g u v),chunk,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [scan_scale i j l f _ (term u v N z)]
  have he : scan i j l f (term u v N z) =
      front k u * front k v * lastSum rate i j l a b h (u 4) (v 4) z (remainder u v N z) :=
    billed rate i j l k a b h _ _ _ u v (closed (closed (tail_ok _) (tail_ok _))
      (degree_zero crowd_ok _))
  rw [he]
  simp only [scalar,pre,N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring


set_option maxHeartbeats 600000

/-! Partition by two small coordinates. Their sum cannot exceed the
number of visitors. Carry multiplicities in both partitions. -/
theorem sum_enum {α : Type} (S : Finset α) (n : ℕ) (g : α → Shape → ℤ) :
    (∑ i ∈ S, enumerate n (g i)) = enumerate n fun v => ∑ i ∈ S, g i v := by
  unfold enumerate
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]

theorem right_enum (n : ℕ) (g : Shape → ℤ) (x : ℤ) :
    enumerate n g * x = enumerate n (fun v => g v * x) := by
  simp only [enumerate,sum_mul,mul_assoc]

def restrict (p q i j : ℕ) (x : ℤ) := if p = i ∧ q = j then x else 0

theorem regroup {n p q : ℕ} (h : p+q ≤ n) (x : ℤ) (g : ℕ → ℕ → ℤ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), restrict p q i j x * g i j) =
    x * g p q := by
  rw [sum_eq_single_of_mem p (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem q (mem_range.mpr (by omega))]
    · simp [restrict]
    · intro j _ hj
      simp [restrict,Ne.symm hj]
  · intro i _ hi
    simp [restrict,Ne.symm hi]

def firstTable (k n p d : ℕ) :=
  enumerate n fun u => restrict (u 4) (near u) p d (pre k u)

theorem first_grouped (k n : ℕ) (g : ℕ → ℕ → ℤ) :
    (enumerate n fun u => pre k u * g (u 4) (near u)) =
    ∑ p ∈ range (n+1), ∑ d ∈ range (n-p+1), firstTable k n p d * g p d := by
  simp only [firstTable,right_enum,sum_enum]
  refine enum_congr n fun u hu => (regroup ?_ _ _).symm
  rw [size_eq] at hu
  unfold near
  omega

def both (rate : Rate) (x y z : Shape) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, secondCost rate i j l x y z

def secondTable (rate : Rate) (X Y Z p d : ℕ) :=
  enumerate X fun x => enumerate Y fun y => enumerate Z fun z =>
    restrict ((x+y+z) 4) ((x+y+z) 0) p d (both rate x y z)

def terminal (n p d : ℕ) := endAt 0 ^ p * broad ^ d * endAt 3 ^ (n-p-d)

theorem terminal_eq (v : Shape) :
    terminal (size v) (v 4) (v 0) = finish v := by
  rw [terminal,finish,show size v - v 4 - v 0 = v 1 + v 2 + v 3 by rw [size_eq]; omega]

def secondSum (rate : Rate) (a b h X Y Z : ℕ) (P : Series) :=
  ∑ p ∈ range (X+Y+Z+1), ∑ d ∈ range (X+Y+Z-p+1),
    secondTable rate X Y Z p d *
    applyPrice (select a b h) (P * terminal (X+Y+Z) p d)

theorem second_grouped (rate : Rate) (a b h X Y Z : ℕ) (P : Series) :
    (∑ i : Bool, ∑ j : Bool, ∑ l : Bool, lastSum rate i j l a b h X Y Z P) =
    secondSum rate a b h X Y Z P := by
  simp only [lastSum,secondSum,secondTable,right_enum,sum_enum]
  refine enum_congr X fun x hx => enum_congr Y fun y hy => enum_congr Z fun z hz => ?_
  have eq : size (x+y+z) = X+Y+Z := by rw [plus_size,plus_size,hx,hy,hz]
  have bd : (x+y+z) 4 + (x+y+z) 0 ≤ X+Y+Z := by
    rw [size_eq] at eq
    omega
  rw [regroup bd (both rate x y z)
    (fun p d => applyPrice (select a b h) (P * terminal (X+Y+Z) p d))]
  simp only [← eq,terminal_eq,both,sum_mul]

theorem absent (rate : Rate) (a b h X Y Z : ℕ) (P : Series)
    (bad : X = 0 ∨ Y = 0 ∨ 6 < X+Y+Z) :
    secondSum rate a b h X Y Z P = 0 := by
  rw [← second_grouped]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
  have zero (n : ℕ) : enumerate n (fun _ => (0:ℤ)) = 0 := by simp [enumerate]
  rw [lastSum,← zero X]
  refine enum_congr X fun x hx => ?_
  rw [← zero Y]
  refine enum_congr Y fun y hy => ?_
  rw [← zero Z]
  refine enum_congr Z fun z hz => ?_
  simp only [secondCost,rear,plus_size,hx,hy,hz,
    if_neg (by omega : ¬ (0 < X ∧ 0 < Y ∧ X+Y+Z ≤ 6)),mul_zero,zero_mul]


def outsidePart (n p d : ℕ) := mix^d * far^(n-p-d)
def spare (X Y p d q e f z : ℕ) :=
  outsidePart X p d * outsidePart Y q e * crowd^(f-z)

theorem tail_eq (u : Shape) (X : ℕ) (h : size u = X) :
    tail u = outsidePart X (u 4) (near u) := by
  rw [tail,outsidePart,show X-u 4-near u = outer u by
    rw [size_eq] at h
    unfold near outer
    omega]

def rest (rate : Rate) (a b h X Y p d q e f : ℕ) :=
  ∑ z ∈ range (f+1), ((f.choose z : ℤ) * 6^z) *
    secondSum rate a b h p q z (spare X Y p d q e f z)

theorem all_masks (rate : Rate) (a b h X Y f : ℕ) (u v : Shape)
    (hu : size u = X) (hv : size v = Y) :
    (∑ i : Bool, ∑ j : Bool, ∑ l : Bool, chunk rate i j l a b h f u v) =
    rest rate a b h X Y (u 4) (near u) (v 4) (near v) f := by
  have move (g : Bool → ℕ → ℤ) :
      (∑ i : Bool, ∑ z ∈ range (f+1), g i z) =
      ∑ z ∈ range (f+1), ∑ i : Bool, g i z := sum_comm
  simp only [chunk,move,← mul_sum,second_grouped,rest,spare,remainder,
    tail_eq u X hu,tail_eq v Y hv]

theorem pair_grouped (k X Y : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℤ) :
    (enumerate X fun u => enumerate Y fun v =>
      pre k u * pre k v * g (u 4) (near u) (v 4) (near v)) =
    ∑ p ∈ range (X+1), ∑ d ∈ range (X-p+1),
      firstTable k X p d * (∑ q ∈ range (Y+1), ∑ e ∈ range (Y-q+1),
        firstTable k Y q e * g p d q e) := by
  rw [← first_grouped k X (fun p d => ∑ q ∈ range (Y+1), ∑ e ∈ range (Y-q+1),
    firstTable k Y q e * g p d q e)]
  refine enum_congr _ fun u _ => ?_
  rw [← first_grouped k Y (g (u 4) (near u)),enum_mul]
  simp only [mul_assoc]

theorem full_invoice (k Q a b h X Y : ℕ) (rate : Rate) :
    invoice (common k rate) Q a b h X Y =
    ∑ p ∈ range (X+1), ∑ d ∈ range (X-p+1),
      firstTable k X p d * (∑ q ∈ range (Y+1), ∑ e ∈ range (Y-q+1),
        firstTable k Y q e * rest rate a b h X Y p d q e (Q-X-Y)) := by
  simp only [invoice,slice_eq,sum_enum,← mul_sum]
  rw [← pair_grouped k X Y (fun p d q e => rest rate a b h X Y p d q e (Q-X-Y))]
  refine enum_congr _ fun u hu => enum_congr _ fun v hv => ?_
  rw [all_masks rate a b h X Y _ u v hu hv]

def shortRest (rate : Rate) (a b h X Y p d q e f : ℕ) :=
  if 0 < p ∧ 0 < q ∧ p+q ≤ 6 then
    ∑ z ∈ range (min f (6-p-q)+1), ((f.choose z : ℤ) * 6^z) *
      secondSum rate a b h p q z (spare X Y p d q e f z)
  else 0

theorem shortRest_eq (rate : Rate) (a b h X Y p d q e f : ℕ) :
    rest rate a b h X Y p d q e f = shortRest rate a b h X Y p d q e f := by
  rw [rest,shortRest]
  split
  next ok =>
    symm
    refine sum_subset (range_mono (by omega)) fun z hz1 hz => ?_
    rw [mem_range] at hz hz1
    rw [absent _ _ _ _ _ _ _ _ (by omega),mul_zero]
  next bad =>
    refine sum_eq_zero fun z _ => ?_
    rw [absent _ _ _ _ _ _ _ _ (by omega),mul_zero]


/-! The low and outside classes have a common linear factor. A low
visitor together with three outside choices has polynomial B + 7(H + 8O).
An outside visitor alone has polynomial 2(H + 7O). -/

theorem far_eq : far = 2 * broad := by unfold far broad; ring
theorem mix_eq : mix = endAt 1 + 7 * (endAt 2 + 8 * endAt 3) := by
  unfold mix low far
  ring
theorem crowd_eq : crowd = 50 * mix + 36 * broad := by
  unfold crowd mix
  rw [far_eq]
  ring

def basisTerm (a b h o : ℕ) :=
  endAt 0 ^ a * endAt 1 ^ b * endAt 2 ^ h * endAt 3 ^ o

theorem end_pow (i : Fin 4) (n : ℕ) : endAt i ^ n = point (0,0,0,n • unitAt i) := by
  induction n with
  | zero => simp [← blank]; rfl
  | succ n ih =>
    rw [pow_succ,ih,endAt,← point_add,succ_nsmul]
    simp

theorem select_term (a b h p d t o : ℕ) (hab : a+b ≤ 6) :
    applyPrice (select a b h) (basisTerm p d t o) =
    if p = a ∧ d = b ∧ t = h then 1 else 0 := by
  simp only [basisTerm,end_pow,← point_add,apply_point]
  simp [select,unitAt,hab]

theorem scale_sum (A : Series →+ ℤ) (x : Series) (n : ℕ) :
    A ((n:Series)*x) = (n:ℤ)*A x := by rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem expand_bin (A : Series →+ ℤ) (x y P : Series) (c d n : ℕ) :
    A (((c:Series)*x + (d:Series)*y)^n * P) =
    ∑ i ∈ range (n+1), ((n.choose i : ℤ)*c^i*d^(n-i)) * A (x^i * y^(n-i) * P) := by
  rw [add_pow,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((c:Series)*x)^i * ((d:Series)*y)^(n-i) * ↑(n.choose i) * P =
    ((↑(n.choose i * c^i * d^(n-i)):Series)) * (x^i * y^(n-i) * P) by
      simp only [mul_pow,Nat.cast_mul,Nat.cast_pow]; ring,scale_sum]
  simp only [Nat.cast_mul,Nat.cast_pow]

def line (n m h : ℕ) : ℤ :=
  ∑ r ∈ range (n+1), ((n.choose r : ℤ)*8^(n-r)) *
    ∑ s ∈ range (m+1), ((m.choose s : ℤ)*7^(m-s)) * (if r+s = h then 1 else 0)

def coefficient (n m b h : ℕ) : ℤ :=
  (n.choose b : ℤ) * 7^(n-b) * line (n-b) m h

def segment (p n m o : ℕ) := mix^n * broad^m * endAt 0^p * endAt 3^o

theorem mixed_line (a b h p d n m o : ℕ) (hab : a+b ≤ 6) :
    applyPrice (select a b h)
      ((endAt 2 + 8 * endAt 3)^n * (endAt 1^d * broad^m * endAt 0^p * endAt 3^o)) =
    if p = a ∧ d = b then line n m h else 0 := by
  have E (A : Series →+ ℤ) (P : Series) (c t : ℕ) :
      A ((endAt 2 + (c:Series) * endAt 3)^t * P) =
      ∑ i ∈ range (t+1), ((t.choose i : ℤ)*c^(t-i)) *
        A (endAt 2^i * endAt 3^(t-i) * P) := by
    simpa using expand_bin A (endAt 2) (endAt 3) P 1 c t
  have F (r : ℕ) : endAt 2^r * endAt 3^(n-r) * (endAt 1^d * broad^m * endAt 0^p * endAt 3^o) =
      broad^m * (endAt 1^d * endAt 0^p * endAt 2^r * endAt 3^(n-r) * endAt 3^o) := by ring
  have F₁ := E (applyPrice (select a b h)) (endAt 1^d * broad^m * endAt 0^p * endAt 3^o) 8 n
  norm_num only [Nat.cast_ofNat] at F₁
  rw [F₁]
  have F₂ (P : Series) := E (applyPrice (select a b h)) P 7 m
  have G (P : Series) :
      applyPrice (select a b h) (broad^m * P) =
        ∑ i ∈ range (m+1), ((m.choose i : ℤ)*7^(m-i)) *
          applyPrice (select a b h) (endAt 2^i * endAt 3^(m-i) * P) := by
    simpa only [broad,Nat.cast_ofNat] using F₂ P
  have H (r s : ℕ) : endAt 2^s * endAt 3^(m-s) *
      (endAt 1^d * endAt 0^p * endAt 2^r * endAt 3^(n-r) * endAt 3^o) =
      basisTerm p d (r+s) (n-r+(m-s)+o) := by simp only [basisTerm,pow_add]; ring
  simp only [F,G,H,select_term _ _ _ _ _ _ _ hab]
  by_cases eq : p = a ∧ d = b
  · simp [eq.1,eq.2,line]
  · simp only [← and_assoc,eq, false_and, if_false,mul_zero,sum_const_zero]

theorem segment_eq (a b h p n m o : ℕ) (hab : a+b ≤ 6) :
    applyPrice (select a b h) (segment p n m o) =
      if p = a then coefficient n m b h else 0 := by
  have E := expand_bin (applyPrice (select a b h)) (endAt 1) (endAt 2 + 8 * endAt 3)
    (broad^m * endAt 0^p * endAt 3^o) 1 7 n
  simp only [Nat.cast_one,one_mul,one_pow,mul_one,Nat.cast_ofNat,← mix_eq] at E
  have F (d : ℕ) : endAt 1^d * (endAt 2 + 8 * endAt 3)^(n-d) * (broad^m * endAt 0^p * endAt 3^o) =
      (endAt 2 + 8 * endAt 3)^(n-d) * (endAt 1^d * broad^m * endAt 0^p * endAt 3^o) := by ring
  rw [segment,mul_assoc (mix^n) (broad^m),mul_assoc (mix^n),E]
  simp only [F,mixed_line a b h _ _ _ _ _ hab]
  rw [sum_eq_single b]
  · simp [coefficient,mul_ite]
  · intro j _ hj
    simp [hj]
  · intro hb
    rw [Nat.choose_eq_zero_of_lt (by simp at hb; omega)]
    simp


def outsideSlots (X Y p d q e : ℕ) := (X-p-d)+(Y-q-e)
def spread (j w c D b h : ℕ) :=
  (2:ℤ)^j * ∑ r ∈ range (c+1), ((c.choose r : ℤ)*50^r*36^(c-r)) *
    coefficient (w+r) (j+D+(c-r)) b h

theorem spare_eq (X Y p d q e f z n A D : ℕ) :
    spare X Y p d q e f z * terminal n A D =
    ((2 ^ outsideSlots X Y p d q e : ℕ):Series) *
      ((50 * mix + 36 * broad)^(f-z) *
        (mix^(d+e) * broad^(outsideSlots X Y p d q e + D) * endAt 0^A * endAt 3^(n-A-D))) := by
  simp only [spare,terminal,outsidePart,outsideSlots,far_eq,crowd_eq,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,mul_pow]
  ring

theorem extract (a b h X Y p d q e f z n A D : ℕ) (hab : a+b ≤ 6) :
    applyPrice (select a b h) (spare X Y p d q e f z * terminal n A D) =
    if A = a then spread (outsideSlots X Y p d q e) (d+e) (f-z) D b h else 0 := by
  let j := outsideSlots X Y p d q e
  have E := expand_bin (applyPrice (select a b h)) mix broad
    (mix^(d+e) * broad^(j+D) * endAt 0^A * endAt 3^(n-A-D)) 50 36 (f-z)
  simp only [Nat.cast_ofNat] at E
  have F (r : ℕ) : mix^r * broad^(f-z-r) *
      (mix^(d+e) * broad^(j+D) * endAt 0^A * endAt 3^(n-A-D)) =
      segment A (d+e+r) (j+D+(f-z-r)) (n-A-D) := by
    simp only [segment,pow_add]
    ring
  rw [spare_eq,scale_sum,E]
  simp only [F,segment_eq a b h _ _ _ _ hab,Nat.cast_pow,Nat.cast_ofNat]
  split <;> simp_all only [spread,j,mul_zero,sum_const_zero]

abbrev First := ℕ → ℕ → ℕ → ℤ
abbrev Second := ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

def pay (T : Second) (a b h X Y p d q e f z : ℕ) :=
  if a ≤ p+q+z then
    ∑ D ∈ range (p+q+z-a+1), T p q z a D *
      spread (outsideSlots X Y p d q e) (d+e) (f-z) D b h
  else 0

theorem pay_eq (rate : Rate) (a b h X Y p d q e f z : ℕ) (hab : a+b ≤ 6) :
    secondSum rate a b h p q z (spare X Y p d q e f z) =
    pay (secondTable rate) a b h X Y p d q e f z := by
  simp only [secondSum,extract a b h _ _ _ _ _ _ _ _ _ _ _ hab]
  rw [pay]
  split
  next ok =>
    rw [sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · simp
    · intro A _ ne
      simp [ne]
  next bad =>
    refine sum_eq_zero fun A hA => ?_
    rw [mem_range] at hA
    simp [show A ≠ a by omega]

def groupSum (T : Second) (a b h X Y p d q e f : ℕ) :=
  if 0 < p ∧ 0 < q ∧ p+q ≤ 6 then
    ∑ z ∈ range (min f (6-p-q)+1), ((f.choose z : ℤ) * 6^z) *
      pay T a b h X Y p d q e f z
  else 0

def counts (S : First) (T : Second) (Q a b h : ℕ) :=
  ∑ X ∈ range 8, ∑ Y ∈ range 8, (weight Q X Y : ℤ) *
    (∑ p ∈ range (X+1), ∑ d ∈ range (X-p+1),
      S X p d * (∑ q ∈ range (Y+1), ∑ e ∈ range (Y-q+1),
        S Y q e * groupSum T a b h X Y p d q e (Q-X-Y)))

theorem counts_eq (k Q a b h : ℕ) (rate : Rate) (hab : a+b ≤ 6) :
    evaluate (common k rate) Q a b h =
      counts (firstTable k) (secondTable rate) Q a b h := by
  simp only [evaluate,full_invoice,shortRest_eq,shortRest,pay_eq rate a b h _ _ _ _ _ _ _ _ hab,
    counts,groupSum]

theorem total_eq (k Q a b h : ℕ) (rate : Rate) (hq : 14 ≤ Q) (hab : a+b ≤ 6) :
    totalAt (common k rate) Q a b h =
      counts (firstTable k) (secondTable rate) Q a b h :=
  (evaluate_eq hq _ _ _ _).trans (counts_eq _ _ _ _ _ _ hab)


/-! Evaluate every b,h coefficient of a fixed a at two integer arguments.
The bound on the total degree keeps all terms within the square 0..Q. -/
def valueAt (Q : ℕ) (B H : ℤ) (g : ℕ → ℕ → ℤ) :=
  ∑ b ∈ range (Q+1), B^b * ∑ h ∈ range (Q+1), H^h * g b h

theorem value_sum (Q : ℕ) (B H : ℤ) (n : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    valueAt Q B H (fun b h => ∑ i ∈ range n, g i b h) =
    ∑ i ∈ range n, valueAt Q B H (g i) := by
  unfold valueAt
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [← mul_sum]
  rw [sum_comm]
  simp only [mul_sum]

theorem value_scale (Q : ℕ) (B H x : ℤ) (g : ℕ → ℕ → ℤ) :
    valueAt Q B H (fun b h => x * g b h) = x * valueAt Q B H g := by
  simp only [valueAt,mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun h _ => ?_
  ring

theorem value_zero (Q : ℕ) (B H : ℤ) : valueAt Q B H (fun _ _ => 0) = 0 := by
  simp [valueAt]

theorem line_eval (Q n m : ℕ) (H : ℤ) (bd : n+m ≤ Q) :
    (∑ h ∈ range (Q+1), H^h * line n m h) = (H+8)^n * (H+7)^m := by
  simp only [line,mul_sum]
  rw [sum_comm,add_pow,add_pow,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_range] at hr hs
  rw [sum_eq_single_of_mem (r+s) (mem_range.mpr (by omega))]
  · rw [if_pos rfl,pow_add]
    ring
  · intro j _ hj
    simp [Ne.symm hj]

theorem coeff_eval (Q n m : ℕ) (B H : ℤ) (bd : n+m ≤ Q) :
    valueAt Q B H (coefficient n m) = (B+7*(H+8))^n * (H+7)^m := by
  rw [valueAt,add_pow,sum_mul]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (by omega : n+1 ≤ Q+1)) ?_)
  swap
  · intro b _ hb
    simp only [mem_range] at hb
    simp [coefficient,Nat.choose_eq_zero_of_lt (by omega : n < b)]
  · refine sum_congr rfl fun b _ => ?_
    have E := line_eval Q (n-b) m H (by omega)
    simp only [coefficient,mul_left_comm (H^_) ((n.choose b : ℤ)*7^(n-b)),← mul_sum,E,mul_pow]
    ring

def alpha (B H : ℤ) := B+7*(H+8)
def beta (H : ℤ) := H+7
def gamma (B H : ℤ) := 50*alpha B H + 36*beta H

theorem spread_eval (Q j w c D : ℕ) (B H : ℤ) (bd : j+w+c+D ≤ Q) :
    valueAt Q B H (fun b h => spread j w c D b h) =
    (2*beta H)^j * alpha B H ^ w * beta H ^ D * gamma B H ^ c := by
  simp only [spread,value_scale,value_sum]
  rw [gamma,add_pow,mul_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have h := mem_range.mp hr
  rw [coeff_eval _ _ _ _ _ (by omega)]
  simp only [alpha,beta,mul_pow,pow_add]
  ring

def firstEval (S : First) (B H : ℤ) (X p : ℕ) :=
  ∑ d ∈ range (X-p+1), S X p d * (alpha B H ^ d * (2*beta H)^(X-p-d))

def secondEval (T : Second) (H : ℤ) (p q z a : ℕ) :=
  if a ≤ p+q+z then ∑ D ∈ range (p+q+z-a+1), T p q z a D * beta H ^ D else 0

def groupEval (T : Second) (B H : ℤ) (p q a f : ℕ) :=
  if 0 < p ∧ 0 < q ∧ p+q ≤ 6 then
    ∑ z ∈ range (min f (6-p-q)+1),
      ((f.choose z : ℤ) * 6^z) * gamma B H ^ (f-z) * secondEval T H p q z a
  else 0

def elem (B H : ℤ) (X p d : ℕ) := alpha B H ^ d * (2*beta H)^(X-p-d)

theorem pay_eval (T : Second) (Q a X Y p d q e f z : ℕ) (B H : ℤ)
    (hx : p+d ≤ X) (hy : q+e ≤ Y) (hz : z ≤ f) (ht : X+Y+f ≤ Q) :
    valueAt Q B H (fun b h => pay T a b h X Y p d q e f z) =
    elem B H X p d * elem B H Y q e * gamma B H ^ (f-z) * secondEval T H p q z a := by
  by_cases ha : a ≤ p+q+z
  · simp only [pay,secondEval,if_pos ha,value_sum,value_scale]
    rw [mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have h := mem_range.mp hD
    rw [spread_eval _ _ _ _ _ _ _ (by unfold outsideSlots; omega)]
    simp only [outsideSlots,elem,pow_add]
    ring
  · simp only [pay,secondEval,if_neg ha,value_zero,mul_zero]


theorem group_eval (T : Second) (Q a X Y p d q e f : ℕ) (B H : ℤ)
    (hx : p+d ≤ X) (hy : q+e ≤ Y) (ht : X+Y+f ≤ Q) :
    valueAt Q B H (fun b h => groupSum T a b h X Y p d q e f) =
    elem B H X p d * elem B H Y q e * groupEval T B H p q a f := by
  by_cases ok : 0 < p ∧ 0 < q ∧ p+q ≤ 6
  · simp only [groupSum,groupEval,if_pos ok,value_sum,value_scale]
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have h := mem_range.mp hz
    rw [pay_eval _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy (by omega) ht]
    ring
  · simp only [groupSum,groupEval,if_neg ok,value_zero,mul_zero]

def packed (S : First) (T : Second) (Q a : ℕ) (B H : ℤ) :=
  ∑ X ∈ range 8, ∑ Y ∈ range 8, (weight Q X Y : ℤ) *
    (∑ p ∈ range (X+1), ∑ q ∈ range (Y+1),
      firstEval S B H X p * firstEval S B H Y q * groupEval T B H p q a (Q-X-Y))

theorem packed_eq (S : First) (T : Second) (Q a : ℕ) (B H : ℤ) (hq : 14 ≤ Q) :
    valueAt Q B H (counts S T Q a) = packed S T Q a B H := by
  unfold counts packed
  simp only [value_sum,value_scale]
  refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => congrArg (_ * ·)
    (sum_congr rfl fun p hp => ?_)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq' => ?_
  rw [firstEval,firstEval,sum_mul,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun e he => ?_
  simp only [mem_range] at hX hY hp hq' hd he
  rw [group_eval T Q _ _ _ _ _ _ _ _ B H (by omega) (by omega) (by omega)]
  unfold elem
  ring


/-! Two nested radix expansions. A single evaluation at (1,1) bounds
all digits once both tables have been checked for nonnegativity. -/
def word (K : ℤ) (n : ℕ) (g : ℕ → ℤ) := ∑ i ∈ range n, K^i * g i
def read (K w : ℤ) (i : ℕ) := w / K^i % K

theorem word_succ (K : ℤ) (n : ℕ) (g : ℕ → ℤ) :
    word K (n+1) g = g 0 + K * word K n (fun i => g (i+1)) := by
  rw [word,word,sum_range_succ',add_comm,pow_zero,one_mul,mul_sum]
  simp only [pow_succ',mul_assoc]

theorem word_bound {K : ℤ} (hk : 0 < K) {n : ℕ} (g : ℕ → ℤ)
    (ok : ∀ i < n, 0 ≤ g i ∧ g i < K) : 0 ≤ word K n g ∧ word K n g < K^n := by
  induction n generalizing g with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ,pow_succ']
    have low := ok 0 (by omega)
    have high := ih (fun i => g (i+1)) (fun i h => ok _ (by omega))
    have h := mul_le_mul_of_nonneg_left (show word K n (fun i => g (i+1)) + 1 ≤ K^n by omega)
      hk.le
    rw [mul_add,mul_one] at h
    exact ⟨add_nonneg low.1 (mul_nonneg hk.le high.1),by omega⟩

theorem read_word {K : ℤ} (hk : 0 < K) {n : ℕ} (g : ℕ → ℤ)
    (ok : ∀ i < n, 0 ≤ g i ∧ g i < K) {i : ℕ} (hi : i < n) :
    read K (word K n g) i = g i := by
  induction n generalizing g i with
  | zero => omega
  | succ n ih =>
    have h := ok 0 (by omega)
    rw [word_succ]
    cases i with
    | zero =>
      rw [read,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h.1 h.2]
    | succ i =>
      rw [read,pow_succ',← Int.ediv_ediv_of_nonneg hk.le,Int.add_mul_ediv_left _ _ hk.ne',
        Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]
      exact ih (fun i => g (i+1)) (fun i h => ok _ (by omega)) (by omega : i < n)

def PositiveFirst (S : First) := ∀ X < 8, ∀ p ≤ X, ∀ d ≤ X-p, 0 ≤ S X p d
def PositiveSecond (T : Second) (a : ℕ) :=
  ∀ p q z, 0 < p → 0 < q → p+q+z ≤ 6 → a ≤ p+q+z →
    ∀ D ≤ p+q+z-a, 0 ≤ T p q z a D

theorem coeff_nonneg (n m b h : ℕ) : 0 ≤ coefficient n m b h := by
  unfold coefficient
  refine mul_nonneg (by positivity) ?_
  refine sum_nonneg fun r _ => mul_nonneg (by positivity) ?_
  refine sum_nonneg fun s _ => mul_nonneg (by positivity) ?_
  split <;> simp

theorem nonneg {S : First} {T : Second} {a : ℕ}
    (hs : PositiveFirst S) (ht : PositiveSecond T a) (Q b h : ℕ) :
    0 ≤ counts S T Q a b h := by
  refine sum_nonneg fun X hX => sum_nonneg fun Y hY => mul_nonneg (by positivity) ?_
  refine sum_nonneg fun p hp => sum_nonneg fun d hd =>
    mul_nonneg (hs X (mem_range.mp hX) p (Nat.le_of_lt_succ (mem_range.mp hp))
      d (Nat.le_of_lt_succ (mem_range.mp hd))) ?_
  refine sum_nonneg fun q hq => sum_nonneg fun e he =>
    mul_nonneg (hs Y (mem_range.mp hY) q (Nat.le_of_lt_succ (mem_range.mp hq))
      e (Nat.le_of_lt_succ (mem_range.mp he))) ?_
  unfold groupSum
  split
  next ok =>
    refine sum_nonneg fun z hz => mul_nonneg (by positivity) ?_
    unfold pay
    split
    next ha =>
      have hz' := mem_range.mp hz
      refine sum_nonneg fun D hD => mul_nonneg
        (ht p q z ok.1 ok.2.1 (by omega) ha D (Nat.le_of_lt_succ (mem_range.mp hD))) ?_
      unfold spread
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (coeff_nonneg _ _ _ _))
    exact le_rfl
  exact le_rfl

def decode (K : ℤ) (Q : ℕ) (w : ℤ) (b h : ℕ) :=
  read K (read (K^(Q+1)) w b) h

theorem decode_value {Q : ℕ} {K : ℤ} (g : ℕ → ℕ → ℤ)
    (hk : 0 < K) (positive : ∀ b h, 0 ≤ g b h)
    (bound : valueAt Q 1 1 g < K) {b h : ℕ} (hb : b ≤ Q) (hh : h ≤ Q) :
    decode K Q (valueAt Q (K^(Q+1)) K g) b h = g b h := by
  simp only [valueAt,one_pow,one_mul] at bound
  have sm (b : ℕ) (hb : b < Q+1) (h : ℕ) (hh : h < Q+1) :
      0 ≤ g b h ∧ g b h < K := by
    refine ⟨positive b h,lt_of_le_of_lt ?_ bound⟩
    exact (single_le_sum (fun i _ => positive b i) (mem_range.mpr hh)).trans
      (single_le_sum (f := fun i => ∑ j ∈ range (Q+1), g i j) (fun i _ => sum_nonneg fun j _ => positive i j) (mem_range.mpr hb))
  let row (b : ℕ) := word K (Q+1) (g b)
  change read K (read (K^(Q+1)) (word (K^(Q+1)) (Q+1) row) b) h = _
  rw [read_word (i := b) (K := K^(Q+1)) (n := Q+1) (by positivity) row (fun i hi => word_bound hk _ (sm i hi)) (by omega)]
  exact read_word hk (g b) (sm b (by omega)) (by omega : h < Q+1)

theorem decode_eq {S : First} {T : Second} {Q a : ℕ} {K : ℤ}
    (hq : 14 ≤ Q) (hk : 0 < K) (hs : PositiveFirst S) (ht : PositiveSecond T a)
    (bound : packed S T Q a 1 1 < K) {b h : ℕ} (hb : b ≤ Q) (hh : h ≤ Q) :
    decode K Q (packed S T Q a (K^(Q+1)) K) b h = counts S T Q a b h := by
  rw [← packed_eq _ _ _ _ _ _ hq] at bound ⊢
  exact decode_value _ hk (nonneg hs ht Q) bound hb hh

theorem read_mod (K w : ℤ) (hk : 0 < K) {n b : ℕ} (hb : b < n) :
    read K (w % K^n) b = read K w b := by
  obtain ⟨m,hm⟩ := pow_dvd_pow K (show b+1 ≤ n from hb)
  have e := Int.emod_add_mul_ediv w (K^n)
  let r := w % K^n
  have he : w = r + K^b * (K * (m * (w / K^n))) := by
    rw [← mul_assoc (K^b),← pow_succ,← mul_assoc,← hm]
    exact e.symm
  change r / K^b % K = w / K^b % K
  conv => rhs; rw [he,Int.add_mul_ediv_left _ _ (by positivity),Int.add_mul_emod_self_left]

/-- Only the entries used by nonempty, retained groups need rank proofs. -/
structure Tables (k : ℕ) (rate : Rate) (S : First) (T : Second) : Prop where
  left : ∀ X < 8, ∀ p ≤ X, 0 < p → p ≤ 5 → ∀ d ≤ X-p,
    S X p d = firstTable k X p d
  right : ∀ p q z, 0 < p → 0 < q → p+q+z ≤ 6 → ∀ a, 1 ≤ a → a ≤ 4 →
    a ≤ p+q+z → ∀ D ≤ p+q+z-a, T p q z a D = secondTable rate p q z a D
  pos : PositiveFirst S
  pos' : ∀ a, 1 ≤ a → a ≤ 4 → PositiveSecond T a

variable {k Q a b h : ℕ} {rate : Rate} {S : First} {T : Second}

theorem Tables.exact_count (ok : Tables k rate S T) (ha : 1 ≤ a) (hu : a ≤ 4)
    (Q b h : ℕ) :
    counts S T Q a b h = counts (firstTable k) (secondTable rate) Q a b h := by
  unfold counts
  refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => congrArg (_ * ·)
    (sum_congr rfl fun p hp => sum_congr rfl fun d hd => ?_)
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun e he => ?_
  simp only [mem_range] at hX hY hp hd hq he
  unfold groupSum
  split
  next valid =>
    rw [ok.left X hX p (by omega) valid.1 (by omega) d (by omega),
      ok.left Y hY q (by omega) valid.2.1 (by omega) e (by omega)]
    refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun z hz => ?_))
    congr 1
    have lz := mem_range.mp hz
    unfold pay
    split
    next valid' =>
      refine sum_congr rfl fun D hD => ?_
      rw [ok.right p q z valid.1 valid.2.1 (by omega) a ha hu valid' D
        (Nat.le_of_lt_succ (mem_range.mp hD))]
    rfl
  simp only [mul_zero]

/-- The caller needs just the low 7-a rows of each packed evaluation. -/
def residue (K : ℤ) (S : First) (T : Second) (Q a : ℕ) :=
  packed S T Q a (K^(Q+1)) K % (K^(Q+1))^(7-a)

theorem Tables.recover {K : ℤ} (ok : Tables k rate S T) (hq : 14 ≤ Q)
    (ha : 1 ≤ a) (hu : a ≤ 4) (hk : 0 < K) (bound : packed S T Q a 1 1 < K)
    (hb : b < 7-a) (hh : h < Q+1-a-b) :
    totalAt (common k rate) Q a b h = decode K Q (residue K S T Q a) b h := by
  rw [total_eq _ _ _ _ _ _ hq (by omega),← ok.exact_count ha hu, residue, decode,
    read_mod _ _ (by positivity) hb]
  exact (decode_eq hq hk ok.pos (ok.pos' a ha hu) bound (by omega : b ≤ Q) (by omega : h ≤ Q)).symm

end
end Pair54.Row.Live.Pairs.Early.Collect.Terms

