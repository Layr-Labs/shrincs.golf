-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.CrownParcel
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.Weights
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Thin46
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200
section
section
namespace A156.G2.ClipBridge.Pop.Parcel
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
abbrev Color:=Fin (52^12) × Fin 78
def shades : Mean Color:=joint (uniform (52^12) (by decide)) (uniform 78 (by decide))
def residues {n : Nat} (w : Fin n→ Ink):=fun i=>(w i).2
def rootsOf {n : Nat} (w : Fin n→ Ink):=fun i=>(w i).1
theorem switch_colors : Switch shades:=Switch.joint
 (flip_uniform (by decide : 0 < 52^12)) (flip_uniform (by decide : 0 < 78))
theorem distinct (n : Nat) (f : (Fin n→ Root)→ Prop) (g : (Fin n→ Color)→ Prop) :
  (paints.iid n).prob (fun w=>f (rootsOf w)∧g (residues w)) =
   (rootMean.iid n).prob f * (shades.iid n).prob g:=by
 have e (a : Fin n→ Root) (b : Fin n→ Color) :
   rootsOf (applyAt Prod.mk a b)=a∧residues (applyAt Prod.mk a b)=b:=⟨rfl,rfl⟩
 rw [Mean.prob,show paints=mix rootMean shades Prod.mk from rfl,
  batch rootMean shades switch_colors Prod.mk]
 simp only [(e _ _).1,(e _ _).2,ind_and,Mean.scale,Mean.right,Mean.prob]
variable {p : Position} {q : Nat}
def rootOK (a : Path p) (H : Fin q→ Path p) (w : Fin (q+1)→ Ink) :=
 RootOK (fun i=>write p (H i) (w i.succ)) (write p a (w 0))
theorem billed (a : Path p) (H : Fin q→ Path p) (R : (Fin (q+1)→ Color)→ Prop) :
  (paints.iid (q+1)).prob (fun w=>rootOK a H w∧R (residues w)) =
   atRoot (cursor a) H * (shades.iid (q+1)).prob R:=by
 let f:=fun v : Fin (q+1)→ Root=>answers (cursor a) H (v 0) (rest v)
 have h : (fun w=>rootOK a H w∧R (residues w)) =
   fun w=>f (rootsOf w)∧R (residues w):=by
  funext w
  exact propext (and_congr (actual a H (w 0) (rest w)) Iff.rfl)
 rw [h,distinct]
 have z (x : Root) (y : Fin q→ Root) :
   f (Fin.cases x y)=answers (cursor a) H x y:=by
  have k : rest (Fin.cases x y)=y:=by funext i; simp [rest]
  simp only [f,k,Fin.cases_zero]
 simp only [Mean.prob,Mean.iid,Mean.bind,Mean.point,z,atRoot]
end
end A156.G2.ClipBridge.Pop.Parcel
end
section
namespace A156.G2.ClipBridge.Pop.Parcel
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Crown
open A156.G2.ClipBridge.Pop.Crown.Volumes
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat}
def payment (g : Fin 2) (C : Fin q→ Ticket p) :=
 amount C * shift p q (schedule C) (dyadic g) 0 0
theorem conditional (t : Mark) (C : Fin q→ Ticket p) (a : ∀ i,Sound t (C i)) :
  feeFor t C ≤ payment (parity t.leaf) C:=by
 rw [fee_round]
 exact comparison C a _ (step_bound _) 0 0
def jointEvent (a : Path p) (C : Fin q→ Ticket p) (R : (Fin (q+1)→ Color)→ Prop) :=
 ((traces p).iid q).run fun H=>(paints.iid (q+1)).prob fun w =>
  tests C H∧rootOK a H w∧R (residues w)
theorem separate (a : Path p) (C : Fin q→ Ticket p) (R : (Fin (q+1)→ Color)→ Prop) :
  jointEvent a C R=feeFor (cursor a) C * (shades.iid (q+1)).prob R:=by
 have h (H : Fin q→ Path p) :
   (paints.iid (q+1)).prob (fun w=>tests C H∧rootOK a H w∧R (residues w)) =
    ind (tests C H) * (paints.iid (q+1)).prob (fun w=>rootOK a H w∧R (residues w)):=by
  rw [Mean.prob,Mean.prob]
  simp only [ind_and,Mean.scale]
 simp only [jointEvent,h,billed,← Rat.mul_assoc,Mean.right,feeFor]
theorem result :
  ∀ (p : Position) (q : Nat) (a : Path p) (C : Fin q→ Ticket p)
   (R : (Fin (q+1)→ Color)→ Prop),(∀ i,Sound (cursor a) (C i))→
   jointEvent a C R ≤
    payment (parity (cursor a).leaf) C * (shades.iid (q+1)).prob R :=
 fun _ _ a C R h=>by
  rw [separate]
  exact Rat.mul_le_mul_of_nonneg_right (conditional (cursor a) C h) (Mean.nonneg _ _)
end
end A156.G2.ClipBridge.Pop.Parcel
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def tint (p : Position) (z : Bool):=move p (.relative z)
theorem swap (p : Position) (z w : Bool) (t : Parcel.Grid) :
  tint p z (tint p w t)=tint p w (tint p z t):=by
 funext i j
 simp only [tint,move,Rat.mul_add]
 rw [harvest (1-blend p z) (1-blend p w),harvest (1-blend p z) (blend p w),
  harvest (blend p z) (1-blend p w),harvest (blend p z) (blend p w)]
 grind
def repeatTint (p : Position) (z : Bool) : Nat→ Parcel.Grid→ Parcel.Grid
 | 0,f=>f
 | n+1,f=>tint p z (repeatTint p z n f)
theorem switch (p : Position) (z w : Bool) (n : Nat) (f : Parcel.Grid) :
  tint p z (repeatTint p w n f)=repeatTint p w n (tint p z f):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [repeatTint,swap,ih,repeatTint]
def ordered (p : Position) (b k : Nat) (f : Parcel.Grid) :=
 repeatTint p true k (repeatTint p false b f)
theorem add_simple (p : Position) (b k : Nat) (f : Parcel.Grid) :
  tint p false (ordered p b k f)=ordered p (b+1) k f:=by
 rw [ordered,switch]
 rfl
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
structure Totals where
 exacts : Nat
 ordinary : Nat
 earlier : Nat
def plusOne (w : Totals) : Band→ Totals
 | .skip=>w
 | .exactLeaf=>{w with exacts:=w.exacts+1}
 | .relative false=>{w with ordinary:=w.ordinary+1}
 | .relative true=>{w with earlier:=w.earlier+1}
def numbers : (q : Nat)→ (Fin q→ Band)→ Totals
 | 0,_=>⟨0,0,0⟩
 | q+1,a=>plusOne (numbers q (rest a)) (a 0)
def Totals.others (w : Totals):=w.ordinary + w.earlier
theorem within (q : Nat) (a : Fin q→ Band) :
  (numbers q a).exacts + (numbers q a).others ≤ q:=by
 induction q with
 | zero=>exact Nat.le_refl _
 | succ q ih =>
  have h:=ih (rest a)
  rw [numbers]
  unfold Totals.others at *
  cases a 0 with
  | relative z=>cases z <;> simp only [plusOne] <;> omega
  | _=>simp only [plusOne]; omega
def sorted (p : Position) (w : Totals) (f : Parcel.Grid) : Parcel.Grid :=
 fun i j=>ordered p w.ordinary w.earlier f (i+w.exacts) j
theorem next (p : Position) (w : Totals) (f : Parcel.Grid) (a : Band) :
   move p a (sorted p w f)=sorted p (plusOne w a) f:=by
 funext i j
 cases a with
 | skip=>rfl
 | exactLeaf =>
   simp only [move,sorted,plusOne,show i+1+w.exacts=i+(w.exacts+1) by omega]
 | relative z =>
   cases z
   · simp only [sorted,plusOne]
     rw [← add_simple]
     rfl
   · rfl
theorem compress (p : Position) (q : Nat) (a : Fin q→ Band) (f : Parcel.Grid) :
  Parcel.shift p q a f=sorted p (numbers q a) f:=by
 induction q with
 | zero=>rfl
 | succ q ih=>rw [Parcel.shift,ih,next,numbers]
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def divisor (p : Position):=owners p * 64
def portion (z : Bool):=if z then 252 else 63
theorem denom (p : Position) : 1024 ≤ divisor p∧divisor p ≤ 4096:=by
 unfold divisor owners arity
 split <;> split <;> decide
theorem part_le (p : Position) (z : Bool) : portion z ≤ divisor p:=by
 have k:=(denom p).1
 cases z <;> simp [portion] <;> omega
theorem blended (p : Position) (z : Bool) :
  (divisor p : Rat) * blend p z=(portion z : Rat):=by
 have u : owners p=16∨owners p=32∨owners p=64:=by
  unfold owners arity
  split <;> split <;> decide
 unfold divisor blend bias LeafPair.base
 rcases u with a | a | a <;> rw [a] <;> cases z <;> decide +kernel
theorem unblended (p : Position) (z : Bool) :
  (divisor p : Rat) * (1-blend p z)=((divisor p-portion z : Nat) : Rat):=by
 have b:=blended p z
 have a:=congrArg (fun k : Rat=>(divisor p : Rat) * k)
  (show 1-blend p z + blend p z=1 from Rat.sub_add_cancel)
 rw [Rat.mul_add,b,Rat.mul_one] at a
 have s : ((divisor p-portion z : Nat) : Rat) + (portion z : Rat)=(divisor p : Rat):=by
  rw [← Rat.natCast_add,Nat.sub_add_cancel (part_le p z)]
 grind
def worst (m j : Nat):=max (Volumes.quote64 0 m j) (Volumes.quote64 1 m j)
def rawGrid : Parcel.Grid:=fun m j=>(worst m j : Rat) * unit (2^64)
def blank (m j : Nat):=2^64 - worst m j
theorem dominated (g : Fin 2) (m j : Nat) :
   curve g m j ≤ rawGrid m j:=by
 refine Rat.le_trans (step_bound g m j) ?_
 apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (unit_pos (Nat.two_pow_pos _)))
 apply Rat.natCast_le_natCast.mpr
 rcases (show g=0∨g=1 by omega) with rfl|rfl
 · exact Nat.le_max_left _ _
 · exact Nat.le_max_right _ _
theorem start_value (m j : Nat) :
  ((2^64 : Nat) : Rat) * rawGrid m j + (blank m j : Rat)=((2^64 : Nat) : Rat):=by
 have a : worst m j ≤ 2^64 :=
  Nat.max_le.mpr ⟨(Volumes.grid_bound _ _ _).2,(Volumes.grid_bound _ _ _).2⟩
 have z:=Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos 64))
 rw [rawGrid,harvest,unit,Rat.mul_inv_cancel _ z,Rat.mul_one,← Rat.natCast_add,blank,
  Nat.add_sub_of_le a]
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
abbrev Row:=Nat→ Nat
def combine (d : Nat) (z : Bool) (a : Row) : Row :=
 fun i=>(d-portion z)*a i + portion z*a (i+1)
def Correct (f : Nat→ Rat) (a : Row) (D : Nat) :=
 ∀ i,(D : Rat)*f i + (a i : Rat)=(D : Rat)
theorem account (D A f x v r : Rat)
  (h : D*f + A=D) (k : v*r=x) :
  v*D*(r*f)+x*A=x*D:=by
 rw [← Rat.mul_assoc,Rat.mul_assoc v D r,Rat.mul_comm D r,
  ← Rat.mul_assoc v r,k,Rat.mul_assoc,← Rat.mul_add,h]
theorem exact_step (p : Position) (z : Bool) (f : Parcel.Grid) (m : Nat)
  (a : Row) (D : Nat) (h : Correct (f m) a D) :
  Correct (tint p z f m) (combine (divisor p) z a) (divisor p*D):=by
 intro i
 simp only [tint,move,combine,Rat.natCast_add,Rat.natCast_mul,Rat.mul_add]
 have t:=account _ _ _ _ _ _ (h i) (unblended p z)
 have u:=account _ _ _ _ _ _ (h (i+1)) (blended p z)
 have n:=congrArg (fun w : Rat=>w*(D:Rat))
  (show ((divisor p-portion z : Nat) : Rat) + (portion z : Rat)=(divisor p : Rat) by
   rw [← Rat.natCast_add,Nat.sub_add_cancel (part_le p z)])
 rw [Rat.add_mul] at n
 grind
def many (d : Nat) (z : Bool) : Nat→ Row→ Row
 | 0,a=>a
 | n+1,a=>combine d z (many d z n a)
theorem exact_many (p : Position) (z : Bool) (n : Nat) (f : Parcel.Grid) (m : Nat)
  (a : Row) (D : Nat) (h : Correct (f m) a D) :
  Correct (repeatTint p z n f m) (many (divisor p) z n a) ((divisor p)^n*D):=by
 induction n with
 | zero=>rwa [repeatTint,many,Nat.pow_zero,Nat.one_mul]
 | succ n ih =>
  rw [repeatTint,many,Nat.pow_succ',Nat.mul_assoc]
  exact exact_step p z _ _ _ _ ih
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def small (a : Row) (D : Nat) := ∀ i,a i ≤ D∧(8 ≤ i→ a i=0)
theorem starts (m : Nat) : small (blank m) (2^64):=by
 intro i
 refine ⟨Nat.sub_le _ _,?_⟩
 intro h
 simp [blank,worst,Volumes.quote64,show ¬i < 8 by omega]
theorem fits (d : Nat) (z : Bool) (a : Row) (D : Nat) (v : portion z ≤ d)
   (h : small a D) : small (combine d z a) (d*D):=by
 intro i
 refine ⟨?_,?_⟩
 · have u:=Nat.add_le_add (Nat.mul_le_mul_left (d-portion z) (h i).1)
     (Nat.mul_le_mul_left (portion z) (h (i+1)).1)
   rw [← Nat.add_mul,Nat.sub_add_cancel v] at u
   exact u
 intro e
 simp [combine,(h i).2 e,(h (i+1)).2 (by omega)]
theorem small_many (d n D : Nat) (a : Row) (z : Bool) (v : portion z ≤ d) (h : small a D) :
  small (many d z n a) (d^n*D):=by
 induction n with
 | zero=>rwa [many,Nat.pow_zero,Nat.one_mul]
 | succ n ih =>
  rw [many,Nat.pow_succ',Nat.mul_assoc]
  exact fits _ _ _ _ v ih
def radix:=2^896
theorem room (d n : Nat) (hd : d ≤ 4096) (hn : n ≤ 64) :
  d^n*2^64 < radix:=by
 have a:=Nat.pow_le_pow_left hd n
 have b:=Nat.pow_le_pow_right (by decide : 0 < 4096) hn
 exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans a b)) (by decide +kernel)
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def packRow (a : Row):=Volumes.series radix 8 a
theorem pad_one (x n : Nat) (a : Row) (h : a n=0) :
  Volumes.series x (n+1) a=Volumes.series x n a:=by
 induction n generalizing a with
 | zero=>simp [Volumes.series,h]
 | succ n ih =>
  rw [Volumes.series,Volumes.series]
  exact congrArg (fun z=>a 0 + x*z) (ih (fun k=>a (k+1)) h)
theorem slide (a : Row) (D : Nat) (h : small a D) (k : D < radix) :
  packRow a >>> 896=packRow (fun i=>a (i+1)):=by
 have f : a 0 < radix:=Nat.lt_of_le_of_lt (h 0).1 k
 have z : Volumes.series radix (7+1) (fun i=>a (i+1)) =
   Volumes.series radix 7 (fun i=>a (i+1)) :=
  pad_one _ _ _ ((h 8).2 (Nat.le_refl _))
 rw [packRow,packRow,Nat.shiftRight_eq_div_pow]
 change Volumes.series radix (7+1) a / radix=_
 rw [Volumes.series,Sampling.takeHigh f]
 exact z.symm
def push (d : Nat) (z : Bool) (w : Nat) :=
 (d-portion z)*w + portion z*(w >>> 896)
theorem packed (d : Nat) (z : Bool) (a : Row) (D : Nat) (h : small a D) (k : D < radix) :
  push d z (packRow a)=packRow (combine d z a):=by
 rw [push,slide _ _ h k]
 unfold packRow combine
 rw [Volumes.add _ _ (fun i=>(d-portion z)*a i) (fun i=>portion z*a (i+1)),
  Volumes.mul _ _ _ a,Volumes.mul _ _ (portion z) (fun i=>a (i+1))]
def distribute (d : Nat) (z : Bool) : Nat→ Nat→ Nat
 | 0,w=>w
 | n+1,w=>push d z (distribute d z n w)
theorem packed_many (d n : Nat) (z : Bool) (a : Row) (D : Nat) (h : small a D)
  (v : portion z ≤ d) (limit : ∀ m,m < n→ d^m*D < radix) :
  distribute d z n (packRow a)=packRow (many d z n a):=by
 induction n with
 | zero=>rfl
 | succ n ih =>
  rw [distribute,ih (fun m u=>limit m (by omega)),many]
  exact packed _ _ _ _ (small_many d n D a z v h) (limit n (by omega))
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def denomFor (d n : Nat):=d^n*2^64
def leftOver (d m b k : Nat) :=
 many d true k (many d false b (blank m))
def unused (d m b k : Nat) :=
 distribute d true k (distribute d false b (packRow (blank m))) % radix
def numerator (d m b k : Nat):=denomFor d (b+k) - unused d m b k
theorem exact_row (p : Position) (m b k : Nat) :
  Correct (ordered p b k rawGrid m) (leftOver (divisor p) m b k)
   (denomFor (divisor p) (b+k)):=by
 rw [denomFor,Nat.add_comm b k,Nat.pow_add,Nat.mul_assoc]
 exact exact_many p true k _ _ _ _ (exact_many p false b rawGrid m _ _ (start_value m))
theorem row_size (p : Position) (m b k : Nat) :
  small (leftOver (divisor p) m b k) (denomFor (divisor p) (b+k)):=by
 rw [denomFor,Nat.add_comm b k,Nat.pow_add,Nat.mul_assoc]
 exact small_many _ k _ _ true (part_le _ _)
  (small_many _ b _ _ false (part_le _ _) (starts m))
theorem unused_eq (p : Position) (m b k : Nat) (h : b+k ≤ 64) :
  unused (divisor p) m b k=leftOver (divisor p) m b k 0:=by
 have a (j : Nat) (w : j < b) : (divisor p)^j * 2^64 < radix :=
  room _ _ (denom p).2 (by omega)
 have c (j : Nat) (w : j < k) :
   (divisor p)^j * ((divisor p)^b * 2^64) < radix:=by
  rw [← Nat.mul_assoc,← Nat.pow_add]
  exact room _ _ (denom p).2 (by omega)
 have e:=packed_many _ _ _ _ _ (starts m) (part_le p false) a
 have f:=packed_many _ _ _ _ _
  (small_many _ b _ _ _ (part_le p false) (starts m)) (part_le p true) c
 rw [unused,e,f]
 have z:=row_size p m b k
 have v : denomFor (divisor p) (b+k) < radix:=room _ _ (denom p).2 h
 have y:=Volumes.read (n:=8) _ (fun i _=>Nat.lt_of_le_of_lt (z i).1 v) 0 (by decide)
 rw [Nat.pow_zero,Nat.div_one] at y
 exact y
theorem count_eq (p : Position) (m b k : Nat) (h : b+k ≤ 64) :
  (denomFor (divisor p) (b+k) : Rat) * ordered p b k rawGrid m 0 =
   (numerator (divisor p) m b k : Rat):=by
 have a:=exact_row p m b k 0
 have u:=(row_size p m b k 0).1
 rw [numerator,unused_eq p m b k h]
 exact (Volumes.subtract a.symm (by
  have z:=Rat.natCast_le_natCast.mpr u
  grind)).symm
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def roundUp (x y : Nat):=(x+y-1)/y
theorem lower_round (x y : Nat) (h : 0 < y) : x ≤ roundUp x y * y:=by
 unfold roundUp
 rw [Nat.mul_comm]
 have:=Nat.div_add_mod (x+y-1) y
 have:=Nat.mod_lt (x+y-1) h
 omega
def high : (Nat→ Nat)→ Nat→ Nat
 | f,0=>f 0
 | f,n+1=>max (high f n) (f (n+1))
theorem high_le (f : Nat→ Nat) (n j : Nat) (h : j ≤ n) : f j ≤ high f n:=by
 induction n with
 | zero =>
   rw [show j=0 by omega]
   exact Nat.le_refl _
 | succ n ih =>
   rw [high]
   by_cases a : j=n+1
   · rw [a]
     exact Nat.le_max_right _ _
   · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
def bid (d m n : Nat) :=
 high (fun k=>roundUp (numerator d m (n-k) k * 4^k) (d^n * 5^k)) n
theorem bound (p : Position) (m b k : Nat) :
   numerator (divisor p) m b k * 4^k ≤
     bid (divisor p) m (b+k) * (divisor p^(b+k) * 5^k):=by
 have z : 0 < divisor p:=Nat.lt_of_lt_of_le (by decide) (denom p).1
 have a:=high_le (fun u=>roundUp (numerator (divisor p) m (b+k-u) u * 4^u)
   (divisor p^(b+k) * 5^u)) (b+k) k (by omega)
 rw [Nat.add_sub_cancel] at a
 exact Nat.le_trans (lower_round _ _ (Nat.mul_pos (Nat.pow_pos z) (Nat.pow_pos (by decide))))
   (Nat.mul_le_mul_right _ a)
def price (d m n : Nat):=(bid d m n : Rat) * unit (2^64)
def premium (k : Nat):=((5^k : Nat) : Rat) * unit (4^k)
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
theorem round_le (x y c : Nat) (k : 0 < y) (a : x ≤ c*y) : roundUp x y ≤ c:=by
 apply Classical.byContradiction
 intro u
 have e : c+1 ≤ (x+y-1)/y:=by unfold roundUp at u; omega
 have h:=(Nat.le_div_iff_mul_le k).mp e
 rw [Nat.add_mul,Nat.one_mul] at h
 omega
theorem high_max (f : Nat→ Nat) (n c : Nat) (h : ∀ k ≤ n,f k ≤ c) : high f n ≤ c:=by
 induction n with
 | zero=>exact h 0 (Nat.le_refl _)
 | succ n ih =>
  rw [high]
  exact Nat.max_le.mpr ⟨ih (fun k a=>h k (by omega)),h _ (Nat.le_refl _)⟩
theorem bid_limit (d m n : Nat) (z : 0 < d) : bid d m n ≤ 2^64:=by
 apply high_max
 intro k h
 apply round_le _ _ _ (Nat.mul_pos (Nat.pow_pos z) (Nat.pow_pos (by decide)))
 have v : numerator d m (n-k) k ≤ d^n*2^64:=by
  rw [numerator,denomFor,Nat.sub_add_cancel h]
  exact Nat.sub_le _ _
 rw [← Nat.mul_assoc (2^64),Nat.mul_comm (2^64)]
 exact Nat.mul_le_mul v (Nat.pow_le_pow_left (by decide) _)
theorem denom_pos (p : Position) : 0 < divisor p :=
 Nat.lt_of_lt_of_le (by decide) (denom p).1
theorem denomFor_pos (p : Position) (n : Nat) : 0 < denomFor (divisor p) n :=
 Nat.mul_pos (Nat.pow_pos (denom_pos p)) (Nat.two_pow_pos _)
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
theorem cancel (r y c z w : Rat) (a : z ≠ 0) (b : w ≠ 0) :
  (r*z) * (y*z⁻¹ * (c*w⁻¹)) * w=y*(r*c):=by
 have h : r*z*(y*z⁻¹)=y*r:=by
  rw [harvest,Rat.mul_assoc r,Rat.mul_inv_cancel _ a,Rat.mul_one]
 rw [← Rat.mul_assoc (r*z),h,Rat.mul_assoc (y*r),Rat.mul_assoc c,
  Rat.inv_mul_cancel _ b,Rat.mul_one,Rat.mul_assoc]
theorem exact_upper (p : Position) (m b k : Nat) (s : b+k ≤ 64) (t : Nat)
  (h : bid (divisor p) m (b+k) ≤ t) :
  ordered p b k rawGrid m 0 ≤ (t : Rat) * unit (2^64) * premium k:=by
 have v:=Nat.le_trans (bound p m b k) (Nat.mul_le_mul_right _ h)
 have a:=Rat.natCast_le_natCast.mpr v
 rw [Rat.natCast_mul,Rat.natCast_mul t,Rat.natCast_mul (_^(b+k))] at a
 apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (denomFor_pos p (b+k)))
 apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=k) (by decide : 0 < 4)))
 rw [count_eq p m b k s,denomFor,Rat.natCast_mul (_^(b+k)),premium,unit,unit,
  cancel _ _ _ _ _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos 64)))
   (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos (n:=k) (by decide : 0 < 4))))]
 exact a
theorem inv_product (a b : Rat) (x : 0 < a) (y : 0 < b) :
  (a*b)⁻¹ = a⁻¹*b⁻¹ := by
 have k:=Rat.ne_of_gt (Rat.mul_pos x y)
 have h : a*b*(a⁻¹*b⁻¹)=1:=by
  rw [Rat.mul_assoc,harvest b,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt x),
   Rat.one_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt y)]
 exact calc
  _=(a*b)⁻¹ * (a*b*(a⁻¹*b⁻¹)):=by rw [h,Rat.mul_one]
  _=_:=by rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ k,Rat.one_mul]
theorem premium_succ (k : Nat) : premium (k+1)=(5/4 : Rat) * premium k:=by
 rw [premium,premium,Nat.pow_succ',Nat.pow_succ',unit,unit,Rat.natCast_mul,Rat.natCast_mul,
  inv_product _ _ (by decide +kernel) (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))]
 change 5 * _ * ((4 : Rat)⁻¹ * _)=(5/4 : Rat) * _
 rw [Rat.mul_assoc,harvest ((5^k : Nat) : Rat),← Rat.mul_assoc]
 rw [Rat.div_def]
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line16_0 : List Nat:=[
  0x0, 0x2e06060606061, 0x98212f79e4f0a, 0x11815562a32f48,
  0x194964d207bbac, 0x1fee5f71314099, 0x250098997ef73c, 0x28645f8a634036,
  0x2be1c8f704e132, 0x2f89b72e3b78f4, 0x3376c8277a6034, 0x37e68a5fb28f02,
  0x3c8c41908085fe, 0x41ae0f34872a6a, 0x4750eaa44e4635, 0x4d3f3664f24295,
  0x53edb314e9d150, 0x5b1d4e06fe5759, 0x62b50eaac498db, 0x6b61feaf919f86,
  0x749251bd3a41fb, 0x7e76a8aa918a06, 0x898f6a1564b929, 0x95568090a7a5d0,
  0xa2376ac43f2e9d, 0xb06c8957309b09, 0xbf8c7bf8473d1a, 0xcfafe162921c5a,
  0xe0f2e6aa39ed5b, 0xf3757125a8d3d7, 0x1075b403e704b0a, 0x11ccc06902c10a4,
  0x133f379e10c010e, 0x14d0159a4d48dd4, 0x168296bdf581844, 0x185a3705e19044b,
  0x1a5ab0a6175460b, 0x1c87fa0ec11cab6, 0x1ee64360aee9d7d, 0x2179f35816914b9,
  0x2447a3b5a5767b3, 0x27541d2f24917cb, 0x2aa452f1ed059cc, 0x2e3d5dc239554ac,
  0x322476c2fea4847, 0x365ef1f26c5dff3, 0x3af238677948024, 0x3fe3c25d0652714,
  0x453911171c17df2, 0x4af7a8aea34d8c0, 0x512509cfb56c08c, 0x57c6ab7644faf49,
  0x5ee1f4b46764640, 0x667c368d0042aee, 0x6e9aa5ecf2e2bed, 0x774255cc553d404,
  0x807831806ad61fc, 0x8a40f746707e7f5, 0x94a1330e7e70151, 0x9f9d398cff00982,
  0xab3923986f6e5bb, 0xb778c9d8580063a, 0xc45fc0c9a2adf94, 0xd1f1551bb5545c7,
  0xe0308868f7947d9]
theorem line16_0_eq : ∀ j : Fin 65,
  bid 1024 0 j.val=line16_0.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line16_1 : List Nat:=[
  0x14141414141415, 0xd80f7fac28f615, 0x173ab613c7af01c, 0x1e146ff4413abd2,
  0x2240088e7fa2034, 0x24fdce4dc88b95d, 0x27cf031518ac7c7, 0x2b2a1829a322ea3,
  0x2e9248343669530, 0x323c00a988e4fef, 0x3667375e0ceb2d9, 0x3aa3299d6915d18,
  0x3f654b7a08058f1, 0x4493043a9ec24e6, 0x49d625545b689eb, 0x500325a21b4a281,
  0x5671fa0d7a5b2a7, 0x5cfc3c6fb16148d, 0x63a099ded25bf53, 0x6a5de296ab0c7e3,
  0x71330c857c188b3, 0x781f35fdcafde72, 0x7f21a87bba42645, 0x8639db6c033cb91,
  0x8d6776e2dbc6fcd, 0x94aa5631b005215, 0x9c028a4b944c975, 0xa3705be99c3ce0e,
  0xaaf44d61c9cd4ae, 0xb28f1c24f9eb533, 0xba41c1da05d4971, 0xc20d750e3385384,
  0xc9f3a974f8b2872, 0xd1f60fb2f8a14f8, 0xda1694b1fcf3cf3, 0xe257607d6cf389f,
  0xeabad4a86fde1dc, 0xf3438a40709c156, 0xfbf44f50207151b, 0x104d023f858227ea,
  0x10dda3725522749e, 0x11715e2e7ac11780, 0x12086a879695450c, 0x12a302bf7d6ad98d,
  0x134162fdbacc0410, 0x13e3c90392b8fde6, 0x148a73dd2216bce9, 0x1535a3903e8b0d5e,
  0x15e598c9b63037c9, 0x169a94898d8d421b, 0x1754d7ced6bc52c8, 0x1814a343b7c9af4a,
  0x18da36ea304617ab, 0x19a5d1ca26f10dcb, 0x1a77b1a1406bf3a7, 0x1b501294f73d5666,
  0x1c2f2ee76431d5a7, 0x1d153eaf1c816177, 0x1e027792812d39eb, 0x1ef70c86d0ebf4f7,
  0x1ff32d9343c90ff0, 0x20f707986d76e873, 0x2202c41c194b827b, 0x23168919c90ed3f3,
  0x243278d7f63684db]
theorem line16_1_eq : ∀ j : Fin 65,
  bid 1024 1 j.val=line16_1.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line16_2 : List Nat:=[
  0x98b729ec3607605, 0xadde9c406b40682, 0xbaa82ae52b50ea5, 0xc90c11fd1b2a358,
  0xd90e740b52ee8c9, 0xe90197284a59c7a, 0xf8e445bd767de52, 0x108b5639ad2d48a1,
  0x11873ec7594e2c37, 0x1281ef2921c3367c, 0x137b59da61ac2f00, 0x1473729ff262650e,
  0x156a2e7f7b1d7b4a, 0x165f83bc1707cb17, 0x175369d88b316396, 0x1845d99f0e3d1e0d,
  0x1936cd2e6e997f29, 0x1a26400c341f16d9, 0x1b142f3b30a5d0f1, 0x1c009955d1714f1b,
  0x1ceb7eab69946c28, 0x1dd4e15f9b8e13aa, 0x1ebcc58afe08eb20, 0x1fa3315c1440def1,
  0x20882d37b566c196, 0x216bc3d8069f1acd, 0x224e02693818e9da, 0x232ef8a3465dda26,
  0x240eb8e01497cd81, 0x24ed582d4a5352ac, 0x25caee59768dc7fc, 0x26a795fc11fb6767,
  0x27836c7812d2260e, 0x285e91f8dc898512, 0x293929696d76ee4b, 0x2a135865c29da238,
  0x2aed47267f25419b, 0x2bc72066f8773987, 0x2ca11145d9d519c1, 0x2d7b4920a230c8fd,
  0x2e55f96a4d183dac, 0x2f31557d83980b32, 0x300d926abc131793, 0x30eae6c2b83a785e,
  0x31c98a5dd69dba4e, 0x32a9b620b1ce2885, 0x338ba3be89dfe4a2, 0x346f8d79f64e16a2,
  0x3555ade45e0b066c, 0x363e3f9cb1f22da0, 0x37297d0de30aea1b, 0x3817a02d8a308a97,
  0x3908e23b31e9f993, 0x39fd7b80ada1c5aa, 0x3af5a313e327396e, 0x3bf18e9a6489eaad,
  0x3cf1720f31186d06, 0x3df57f8aecacc0af, 0x3efde70ed497f017, 0x400ad652b1826876,
  0x411c7895fd8e442c, 0x4232f6746e0841fd, 0x434e75be080dc1bd, 0x446f1952dfd211d7,
  0x459501029aa9e7a2]
theorem line16_2_eq : ∀ j : Fin 65,
  bid 1024 2 j.val=line16_2.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line16_3 : List Nat:=[
  0x21163775636ad6f4, 0x2280522311a9e8e0, 0x23e5a180f753f245, 0x2546352c8364e911,
  0x26a21d03ef07c044, 0x27f9691b534e1c4d, 0x294c29b28b2630e2, 0x2a9a6f2bd5118c50,
  0x2be44a03966bfc22, 0x2d29cac9da11e4d6, 0x2e6b021e35019f7b, 0x2fa800aeb1288b8b,
  0x30e0d73a4252e903, 0x3215969722743d8c, 0x33464fbd46bc4593, 0x347313d4f2448957,
  0x359bf4494087b4af, 0x36c102de5b4c568f, 0x37e251caee83d3a9, 0x38fff3d4518cb4df,
  0x3a19fc6cc894fd51, 0x3b307fd332790977, 0x3c4393336f22dd27, 0x3d534cc6c7a68704,
  0x3e5fc3f3a38f9b84, 0x3f69116bdd664104, 0x406f4f4912b4de2a, 0x41729926591ede33,
  0x42730c36d1bed7d9, 0x4370c758a5694c98, 0x446beb2407077039, 0x456499f5ec7ea26d,
  0x465af7f6420f9d3a, 0x474f2b196f5cc8f3, 0x48415b1d180164f5, 0x4931b18013895892,
  0x4a205975a96f4537, 0x4b0d7fd42d5c5ef6, 0x4bf952ff2617ec3b, 0x4ce402cd364a1673,
  0x4dcdc06a095f7cb2, 0x4eb6be349071c9e5, 0x4f9f2f99e31dd3b3, 0x508748ed1ea83bbf,
  0x516f3f3ca2ca43cb, 0x525748250f09f5a7, 0x533f99a265aee906, 0x542869dfba4e930d,
  0x5511ef05d1a8ed2c, 0x55fc5f09173a9117, 0x56e7ef774a9f2ac2, 0x57d4d54543b9b215,
  0x58c3449d28b283f5, 0x59b370ad6c510047, 0x5aa58b78e620dd4e, 0x5b99c5a8504bfa97,
  0x5c904e5d7130065b, 0x5d895308309241ed, 0x5e84ff3dd20024f6, 0x5f837c92877d0484,
  0x6084f2758925170a, 0x6189860fd7fd6b19, 0x62915a25cbcd43d4, 0x639c8efb85a4c6dc,
  0x64ab423c5aaa625d]
theorem line16_3_eq : ∀ j : Fin 65,
  bid 1024 3 j.val=line16_3.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line32_0 : List Nat:=[
  0x0, 0x1703030303031, 0x38711b14153ea, 0x5bb1e88a0241d,
  0x7bb49acb708d8, 0x95d78543bcace, 0xa9166fe07bc41, 0xb78468e619b21,
  0xc679fc40dafef, 0xd7580047b59be, 0xe960c15495553, 0xfc7265d674820,
  0x11228bfaa2aec1, 0x128b3a2478588b, 0x141c8840727469, 0x15cecea6c18325,
  0x179608a199c41f, 0x19a02ebc230409, 0x1bbf235c761fd0, 0x1e17192ebb94d5,
  0x20a3f76c3f5c9b, 0x234f893e8f16b4, 0x265f6494396ad2, 0x298fd1a58293c0,
  0x2ce0e8bc3164fc, 0x3052c8777c6ba5, 0x33e597281193e5, 0x37998443d986ba,
  0x3b6ec9f06400c7, 0x3f65aea2b12ceb, 0x437e86d2d7e8b8, 0x47b9b6c1d9f5a2,
  0x4c17b44fcd92f9, 0x509908e05fdb80, 0x553e534b947f4d, 0x5a0849d88dfb17,
  0x5ef7bc40152251, 0x640d95b48787c8, 0x694adeecc9d892, 0x6eb0c02fd55f1b,
  0x7440835e7663d3, 0x79fb95f8d3bd91, 0x7fe38b1d5e5a2e, 0x85fa1d7ed19272,
  0x8c41314efa7490, 0x92bad61c0c8f6f, 0x9969489e5de77a, 0xa04ef4747955da,
  0xa76e75cb8e5fd7, 0xaeca9af25f51b5, 0xb66665d4e9d60c, 0xbe450d5f232027,
  0xc669fec53ed118, 0xced8deb016c931, 0xd7958a4c69e33b, 0xe0a4183bc7ef16,
  0xea08d96621f4d4, 0xf3c859ab16a8fd, 0xfde7607233daed, 0x1086af119865dff,
  0x113584b41f25810, 0x11eb4eaf8edd8ff, 0x12a8688bf5706df, 0x136d3196d3de504,
  0x143a0cdf297ae43]
theorem line32_0_eq : ∀ j : Fin 65,
  bid 2048 0 j.val=line32_0.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line32_1 : List Nat:=[
  0x14141414141415, 0x740fc7de1c8313, 0xb68ddb63ff21ad, 0xe0ccd0349df9db,
  0xf7e04308dc13c7, 0x10bace4345dfd8c, 0x121a210b5a3c163, 0x137eceb0faa91e4,
  0x151584c69be54d9, 0x16cb894207cdc70, 0x188845c0da4804f, 0x1a921d5ca09c256,
  0x1cb4363bb9ede41, 0x1edebd3e501e2b3, 0x217beaed992f937, 0x2424c0f4f8aa01a,
  0x26d82aec3e761a1, 0x2995e248ab76fdf, 0x2c5da228b288e71, 0x2f2f2753070aa60,
  0x320a3037117de85, 0x34ee7ceed4868d1, 0x37dbcf4248a6446, 0x3ad1eaac312b836,
  0x3dd0946068f86ba, 0x40d79353a214301, 0x43e6b0448f7202f, 0x46fdb5c66d03fe1,
  0x4a1c704cd715428, 0x4d42ae38df09c06, 0x50703fe749073a7, 0x53a4f7bfdbb49e7,
  0x56e0aa45a92bf27, 0x5a232e2836705d4, 0x5d6c5c556534be4, 0x60bc100c027edf2,
  0x641226eedbb5de6, 0x676e81183aede32, 0x6ad1012daac4ff1, 0x6e398c73e1e2760,
  0x71a80ae2b61f671, 0x751c6738f78ab54, 0x78968f1013d69ed, 0x7c1672ef63492a1,
  0x7f9c065f00fdd30, 0x83273ffa112316b, 0x86b8198058de017, 0x8a4e8fe70c9d2db,
  0x8deaa368bae029e, 0x918c57943acc9d5, 0x9533b35a87545f8, 0x98e0c11b712be2b,
  0x9c938eb1135baf4, 0xa04c2d79f7cf4a6, 0xa40ab261dae4f34, 0xa7cf35e8fea9721,
  0xab99d42a0017483, 0xaf6aacde225e8a5, 0xb341e36005e84f4, 0xb71f9eacc273e3e,
  0xbb0409635d52f15, 0xbeef51c2966ab2b, 0xc2e1a9a50839a64, 0xc6db467b98b1585,
  0xcadc61463a39aa4]
theorem line32_1_eq : ∀ j : Fin 65,
  bid 2048 1 j.val=line32_1.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line32_2 : List Nat:=[
  0x98b729ec3607605, 0xa0cb0d18c008849, 0xa8dc330497cace7, 0xb0ea6a317dd004f,
  0xb8f5830a69c2895, 0xc0fd4fd4f39c2cc, 0xc901a4a32378612, 0xd1025745a55b57b,
  0xd8ff3f3e66d7897, 0xe0f835b3aafcc1a, 0xe8ed1563a5aa6c3, 0xf0ddba98b27e344,
  0xf8ca031e3d64684, 0x100b1ce36737f231, 0x10894fc90d2dbfb5, 0x110737041ae70a25,
  0x1184d0cbaba3b2ef, 0x12021b6c4b14c1dd, 0x127f1547a250b8c6, 0x12fbbcd438252750,
  0x1378109d45609e22, 0x13f40f429d8006f9, 0x146fb778abf9a6be, 0x14eb0808862f89d3,
  0x1565ffd011e38d40, 0x15e09dc23fd9406d, 0x165ae0e75a25fb2e, 0x16d4c85d65862472,
  0x174e535894e818a5, 0x17c78123ce39a2e2, 0x184051213f64bdd2, 0x18b8c2cb024b6f7d,
  0x1930d5b3ce791db6, 0x19a88987b729b582, 0x1a1fde0cf434688c, 0x1a96d324b4588c23,
  0x1b0d68cbf75f378e, 0x1b839f1c6e7b819a, 0x1bf9764d614d8ed8, 0x1c6eeeb495e9df3c,
  0x1ce408c73a464ba9, 0x1d58c51acd70c04e, 0x1dcd246606f8ccbd, 0x1e412781bafc70cc,
  0x1eb4cf69b951f10b, 0x1f281d3da653c860, 0x1f9b1241cbe0d156, 0x200dafdfe1315356,
  0x207ff7a7c8319278, 0x20f1eb503f23a834, 0x21638cb7855c9ea7, 0x21d4dde3f203de2e,
  0x2245e1047bcfcf49, 0x22b6987130cefbad, 0x232706ab9d61d5ba, 0x23972e5f219e7b61,
  0x24071261346d299e, 0x2476b5b193c189e1, 0x24e61b7a616a6f63, 0x255547102c06e5b2,
  0x25c43bf1e3c48385, 0x2632fdc8ba9fb759, 0x26a19067eff32218, 0x270ff7cc8736fcd8,
  0x277e381ce9e4e8fc]
theorem line32_2_eq : ∀ j : Fin 65,
  bid 2048 2 j.val=line32_2.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line32_3 : List Nat:=[
  0x21163775636ad6f4, 0x21cb44cc3a8a5fea, 0x227f1f4f1f84a6be, 0x2331c8f1c0392a2f,
  0x23e343abd72a58ca, 0x24939178d42b4e93, 0x2542b457883e8b49, 0x25f0ae49d48ca6e0,
  0x269d81545cc85614, 0x27492f7e3da83755, 0x27f3bad0c85aa687, 0x289d255743ff9ee6,
  0x2945711eb64b8572, 0x29eca035b47e480e, 0x2a92b4ac3dd6f69a, 0x2b37b093a09efe9f,
  0x2bdb95fe6ad36498, 0x2c7e670067576137, 0x2d2025aea87c2521, 0x2dc0d41fa08678c1,
  0x2e60746b48b595a5, 0x2eff08ab5727e8c7, 0x2f9c92fb83d33c5d, 0x30391579dc9ec884,
  0x30d4924728877331, 0x316f0b875991984e, 0x320883620d2871e4, 0x32a0fc031a69fa05,
  0x3338779b2dbf25c8, 0x33cef8607103d502, 0x3464808f3f67e8a7, 0x34f9126ae41bba62,
  0x358cb03e62c5b7c5, 0x361f5c5d48ad2e88, 0x36b1192485776156, 0x3741e8fb4a47baf9,
  0x37d1ce53ee0a575a, 0x3860cbacd5a9091f, 0x38eee3915ee66654, 0x397c189acc982164,
  0x3a086d7132f9e627, 0x3a93e4cc62d3fbe8, 0x3b1e8174d234e97e, 0x3ba846448183247c,
  0x3c313627dbb34b88, 0x3cb9541e90786929, 0x3d40a33c674e1bd1, 0x3dc726aa0a481cda,
  0x3e4ce1a5c79f57b6, 0x3ed1d7844902718d, 0x3f560bb13fbe26ab, 0x3fd981b004e11dd5,
  0x405c3d1c2c8ea28c, 0x40de41aa0bc400e1, 0x415f93272fe4e32d, 0x41e0357ac773f8b8,
  0x42602ca5fb6e3b1b, 0x42df7cc438d046ac, 0x435e2a0b69de529a, 0x43dc38cc1ed85289,
  0x4459ad71a5d49a8e, 0x44d68c82118bed81, 0x4552da9e2ef21cbf, 0x45ce9c81698640da,
  0x4649d7019e550713]
theorem line32_3_eq : ∀ j : Fin 65,
  bid 2048 3 j.val=line32_3.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line64_0 : List Nat:=[
  0x0, 0xb81818181819, 0x1750ae5fd350e, 0x21ead0275bdbc,
  0x2a8fe783cb4e6, 0x30fcf954bb044, 0x356054556e9c7, 0x39edbac4e5cff,
  0x3ea536d3f8311, 0x43f2c0f825346, 0x49a3df178cdc9, 0x4f9be7372147f,
  0x5678247c8e73c, 0x5d960194994fe, 0x656cd678b68ba, 0x6e00c5cfb8447,
  0x76e6b1f669086, 0x812c230dc6c61, 0x8be5dcb8ca409, 0x978a7cdcfbd6f,
  0xa473d6dece1fc, 0xb1dd05216e10f, 0xbfc62d1d8e162, 0xce2f71e8db198,
  0xdd18f463c9b52, 0xec82d36b5354f, 0xfc6d2c0ee384b, 0x10cd819cab2628,
  0x11dc3b6c6c5a71, 0x12f301c1acdf1b, 0x1411d6217120e6, 0x1538ba09295cad,
  0x1667aef3ea5aa2, 0x179eb65ffec662, 0x18ddd1d4d32b7e, 0x1a2502e93e55b3,
  0x1b744b4a278b5f, 0x1ccbacc18bcf82, 0x1e2b293de30fd1, 0x1f92c2d9e5da9f,
  0x21027be4b3f08e, 0x227a56ea5bbed6, 0x23fa56bcc288e1, 0x25827e7cecc37c,
  0x2712d1a4a5e063, 0x28ab5410868787, 0x2a4c0a0a57fb8f, 0x2bf4f853d32912,
  0x2da62431b9a45c, 0x2f5f9377469f86, 0x31214c91f5ab5a, 0x32eb56959ce003,
  0x34bdb948d7d7b1, 0x36987d31c0b4d2, 0x387baba2f43f4b, 0x3a674ec8ddf89d,
  0x3c5b71b748dd9d, 0x3e5820773165d6, 0x405d6814d52c87, 0x426b56adfc8d8d,
  0x4481fb807a617e, 0x46a166f8dde77f, 0x48c9aac152d168, 0x4afad9d0ab4eec,
  0x4d3508798fdf5e]
theorem line64_0_eq : ∀ j : Fin 65,
  bid 4096 0 j.val=line64_0.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line64_1 : List Nat:=[
  0x14141414141415, 0x420febf7164992, 0x5f4696cea80010, 0x70018d189b9d47,
  0x7963f9b6be09e4, 0x82e106b73eb2b2, 0x8cd277cf3a5be6, 0x988adeb34a45b3,
  0xa464956a189da8, 0xb10bf81974be81, 0xbfaf2f06b2879b, 0xce7c12eaedc7fc,
  0xde955863d7f602, 0xf0dd403641a28c, 0x103594bbb95c6ab, 0x11608d1cbd22c43,
  0x128eb2b1974de79, 0x13bffb22d06b607, 0x14f45c360ceadd2, 0x162bcbcdcb1a8be,
  0x17663fe92425103, 0x18a3aea3904b081, 0x19e40e34ae911a5, 0x1b2754f0101a205,
  0x1c6d7945076338b, 0x1db671be7b9579e, 0x1f023502c01e9b3, 0x2050b9d370bf480,
  0x21a1f70d523afa0, 0x22f5e3a837d22a0, 0x244c76b6edac764, 0x25a5a767285506e,
  0x27016d017968059, 0x285fbee9498c790, 0x29c0949cd7d2392, 0x2b23e5b53e880f3,
  0x2c89a9e67d9a683, 0x2df1d8ff8a8753a, 0x2f5c6aea65f0dc4, 0x30c957ac36d3216,
  0x323897656b5ff97, 0x33aa2251df7e529, 0x351df0c908e8039, 0x3693fb3e28dd4a3,
  0x380c3a408361d56, 0x3986a67b9bf3edc, 0x3b0338b777ab1d4, 0x3c81e9d8e4a89a8,
  0x3e02b2e1c6c0bd0, 0x3f858cf16941db2, 0x410a7144d5ba2ad, 0x429159372f9b936,
  0x441a3e421499d45, 0x45a519fe019cf7d, 0x4731e622bc1fbb5, 0x48c09c87bfcf6c0,
  0x4a513724b040a8c, 0x4be3b011ce8a8f6, 0x4d7801887298109, 0x4f0e25e387fd7a7,
  0x50a617a00e1ec14, 0x523fd15d9b71a37, 0x53db4ddee3a57c2, 0x5578880a40796fa,
  0x57177aea3d0890e]
theorem line64_1_eq : ∀ j : Fin 65,
  bid 4096 1 j.val=line64_1.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line64_2 : List Nat:=[
  0x98b729ec3607605, 0x9cc11b827b07f27, 0xa0ca5dc89378ce0, 0xa4d2ea8eb76a2bd,
  0xa8dabbc3b25ece6, 0xace1cb746e9538a, 0xb0e813cb81eb91c, 0xb4ed8f10bc58ca2,
  0xb8f237a8b7fe337, 0xbcf608146adc509, 0xc0f8faf0ba3c34f, 0xc4fb0af60fe4762,
  0xc8fc32f7f13581b, 0xccfc6de4984d325, 0xd0fbb6c48f54c96, 0xd4fa08ba4e1f158,
  0xd8f75f01da3e8f8, 0xdcf3b4f069bca9a, 0xe0ef05f4089c77f, 0xe4e94d9341534b8,
  0xe8e2876cc861dd0, 0xecdaaf372b38428, 0xf0d1c0c0828e2dc, 0xf4c7b7ee2857e49,
  0xf8bc90bc717f08b, 0xfcb0473e6b84ae8, 0x100a2d79d9e306a7, 0x104943e19d16df87,
  0x108847708d778eb1, 0x10c737ed65b73781, 0x110615203b482faf, 0x1144ded27bd8a330,
  0x118394ceeb19694b, 0x11c236e1a0d1348b, 0x1200c4d8073d1a98, 0x123f3e80d9bf43aa,
  0x127da3ac23dc63cd, 0x12bbf42b4088725c, 0x12fa2fd0d9c2e686, 0x13385670e8829233,
  0x137667e0b4f107bf, 0x13b463f6d6f54a79, 0x13f24a8b370d5e31, 0x14301b770f761f39,
  0x146dd694eda0a24d, 0x14ab7bc0b3f432fd, 0x14e90ad79bdbdf6b, 0x152683b8381e59b3,
  0x1563e642777ed21e, 0x15a13257a7a54954, 0x15de67da784cb76a, 0x161b86aefeb54388,
  0x16588ebab958a88f, 0x16957fe493dec50b, 0x16d25a14eb50386c, 0x170f1d359284d4b3,
  0x174bc931d6cb926f, 0x17885df684c99d59, 0x17c4db71ed8df9cc, 0x18014193ebd72eec,
  0x183d904de9884e76, 0x1879c792e54aa201, 0x18b5e757785935c3, 0x18f1ef91dc736ad2,
  0x192de039f1f3ae59]
theorem line64_2_eq : ∀ j : Fin 65,
  bid 4096 2 j.val=line64_2.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def line64_3 : List Nat:=[
  0x21163775636ad6f4, 0x2170be20cefa9b6f, 0x21caf8173e010f62, 0x2224e597263a22a4,
  0x227e86df3e2bf409, 0x22d7dc2e7a6c3f52, 0x2330e5c40af28ef7, 0x2389a3df5876ffe8,
  0x23e216c001ddd38e, 0x243a3ea5d9b06d25, 0x24921bd0e3a4ab92, 0x24e9ae815233d93b,
  0x2540f6f78442a8e4, 0x2597f57402dbe9dd, 0x25eeaa377effc80c, 0x26451582cf898d96,
  0x269b3796ef2df5bb, 0x26f110b4fa943272, 0x2746a11e2e8bd22d, 0x279be913e661b885,
  0x27f0e8d79a565c8a, 0x2845a0aade377a6c, 0x289a10cf601f5c6e, 0x28ee3986e75bd17d,
  0x29421b13537ed62a, 0x2995b5b69b9ae030, 0x29e909b2cdaca4fc, 0x2a3c174a0e341990,
  0x2a8edebe97fe4db0, 0x2ae16052bc21a5f3, 0x2b339c48e22dd85f, 0x2b8592e38890ee0d,
  0x2bd74465453269b6, 0x2c28b110c6458ff0, 0x2c79d928d353a9e3, 0x2ccabcf04e7ef6d0,
  0x2d1b5caa35fedc30, 0x2d6bb899a5d5bf61, 0x2dbbd101d9c0cf1f, 0x2e0ba6262f61de98,
  0x2e5b384a28a34fae, 0x2eaa87b16e55e65a, 0x2ef9949fd3083bee, 0x2f485f5956176685,
  0x2f96e82226f8474f, 0x2fe52f3ea8b8d168, 0x303334f375b87b22, 0x3080f9856396ec8b,
  0x30ce7d398757e042, 0x311bc05539bb0ea2, 0x3168c31e1bc6dfc9, 0x31b585da1b84866b,
  0x320208cf78ec0c00, 0x324e4c44cafebef1, 0x329a5081050e5c64, 0x32e615cb7c2f39d6,
  0x33319c6becd39e60, 0x337ce4aa808e6873, 0x33c7eecfd3fb0b35, 0x3412bb24fcc8de2c,
  0x345d49f38fe7aabf, 0x34a79b85a7d3552d, 0x34f1b025eafc7213, 0x353b881f924b8e1e,
  0x358523be6fbce375]
theorem line64_3_eq : ∀ j : Fin 65,
  bid 4096 3 j.val=line64_3.getD j.val (2^64):=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
def values (d m : Nat) : List Nat :=
 if d=1024 then
  match m with
  | 0=>line16_0
  | 1=>line16_1
  | 2=>line16_2
  | 3=>line16_3
  | _=>[]
 else if d=2048 then
  match m with
  | 0=>line32_0
  | 1=>line32_1
  | 2=>line32_2
  | 3=>line32_3
  | _=>[]
 else if d=4096 then
  match m with
  | 0=>line64_0
  | 1=>line64_1
  | 2=>line64_2
  | 3=>line64_3
  | _=>[]
 else []
def lookup (d m n : Nat) : Nat:=(values d m).getD n (2^64)
theorem cases_d (p : Position) :
  divisor p=1024∨divisor p=2048∨divisor p=4096:=by
 unfold divisor owners arity
 split <;> split <;> decide
theorem via (d m n : Nat) (L : List Nat) (r : n < 65) (a : values d m=L)
  (k : ∀ j : Fin 65,bid d m j.val=L.getD j.val (2^64)) :
  bid d m n ≤ lookup d m n:=by
 rw [lookup,a]
 exact Nat.le_of_eq (k ⟨n,r⟩)
theorem table (p : Position) (m n : Nat) (v : n ≤ 64) :
   bid (divisor p) m n ≤ lookup (divisor p) m n:=by
 by_cases h : 4 ≤ m
 · have z (d : Nat) : values d m=[]:=by
     obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
     rw [Nat.add_comm]
     unfold values
     split <;> first | rfl | (split <;> first | rfl | split <;> rfl)
   simp only [lookup,z,List.getD,List.getElem?_nil,Option.getD_none]
   exact bid_limit _ _ _ (denom_pos p)
 have w : m=0∨m=1∨m=2∨m=3:=by omega
 have r : n < 65:=by omega
 rcases cases_d p with a | a | a <;> rw [a]
 · rcases w with rfl | rfl | rfl | rfl
   · exact via 1024 0 n line16_0 r rfl line16_0_eq
   · exact via 1024 1 n line16_1 r rfl line16_1_eq
   · exact via 1024 2 n line16_2 r rfl line16_2_eq
   · exact via 1024 3 n line16_3 r rfl line16_3_eq
 · rcases w with rfl | rfl | rfl | rfl
   · exact via 2048 0 n line32_0 r rfl line32_0_eq
   · exact via 2048 1 n line32_1 r rfl line32_1_eq
   · exact via 2048 2 n line32_2 r rfl line32_2_eq
   · exact via 2048 3 n line32_3 r rfl line32_3_eq
 · rcases w with rfl | rfl | rfl | rfl
   · exact via 4096 0 n line64_0 r rfl line64_0_eq
   · exact via 4096 1 n line64_1 r rfl line64_1_eq
   · exact via 4096 2 n line64_2 r rfl line64_2_eq
   · exact via 4096 3 n line64_3 r rfl line64_3_eq
def rate (d m n : Nat):=(lookup d m n : Rat) * unit (2^64)
theorem sum_bound (p : Position) (m b k : Nat) (h : b+k ≤ 64) :
  ordered p b k rawGrid m 0 ≤ rate (divisor p) m (b+k) * premium k :=
 exact_upper p m b k h _ (table p m (b+k) h)
end
end A156.G2.ClipBridge.Pop.Uptake
end
section
namespace A156.G2.ClipBridge.Pop.Uptake
noncomputable section
open scoped Classical
open A156.Tail A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.LeafPair
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.Crown
variable {p : Position} {q : Nat}
def charge (p : Position) (w : Totals) :=
 rate (divisor p) w.exacts w.others * premium w.earlier
theorem priced (t : Partition.Mark) (C : Fin q→ Ticket p)
  (a : ∀ i,Sound t (C i)) (v : q ≤ 64) :
  feeFor t C ≤ amount C * charge p (numbers q (schedule C)):=by
 rw [fee_round]
 refine Rat.le_trans (comparison C a rawGrid (dominated _) 0 0) ?_
 apply Rat.mul_le_mul_of_nonneg_left _ (amount_nn C a)
 have e:=within q (schedule C)
 have h : (numbers q (schedule C)).others ≤ 64:=by omega
 rw [compress,sorted,Nat.zero_add]
 exact sum_bound _ _ _ _ h
theorem result :
  ∀ (p : Position) (q : Nat) (a : Path p) (C : Fin q→ Ticket p)
   (R : (Fin (q+1)→ Color)→ Prop),q ≤ 64→ (∀ i,Sound (cursor a) (C i))→
   jointEvent a C R ≤ amount C * charge p (numbers q (schedule C)) *
    (shades.iid (q+1)).prob R :=
 fun _ _ a C R v h=>by
  rw [separate]
  exact Rat.mul_le_mul_of_nonneg_right (priced (cursor a) C h v) (Mean.nonneg _ _)
end
end A156.G2.ClipBridge.Pop.Uptake
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.SharedRows.Variable
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipTail
def numer (g : Owner) (q : Nat):=(B1.N-q) * g.slot
def denom (g : Owner) (q : Nat):=(q+1-46) * (B1.Y1-g.slot)
def back (g : Owner) (q : Nat) : Nat × Nat→ Nat × Nat
 | (a,b)=>((a+b) * numer g q,b * denom g q)
def weight (g : Owner) (q : Nat) (u : Nat) : Nat→ Nat × Nat
 | 0=>(u,1)
 | n+1=>back g q (weight g (q+1) u n)
def Enough (g : Owner) (k d r : Nat) :=
 let p:=weight g k 1 (112-k)
 d*p.1 ≤ r*p.2
def Bracket (g : Owner) (k d r : Nat) :=
 let p:=weight g k 0 (112-k)
 Enough g k d r∧(r-1)*p.2 < d*p.1
theorem den_pos (g : Owner) {q : Nat} (h : 46 ≤ q) : 0 < denom g q:=by
  have hw : g.slot < B1.Y1:=by cases g <;> decide
  exact Nat.mul_pos (by omega) (by omega)
theorem link {x y f d a b c t : Rat} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (grow : a*d ≤ b*f) (balance : x*t=y*b*c) :
    (a*c)*(y*d) ≤ t*(x*f):=by
  calc
    (a*c)*(y*d)=(y*c)*(a*d):=by grind
    _ ≤ (y*c)*(b*f):=Rat.mul_le_mul_of_nonneg_left grow (Rat.mul_nonneg hy hc)
    _=(y*b*c)*f:=by grind
    _=t*(x*f):=by rw [← balance]; grind
theorem ratio {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {q : Nat}
    (lo : 46 ≤ q) (hi : q ≤ B1.N) :
    (denom g q : Rat) * ShortTail.cost s g (q+1) ≤
      (numer g q : Rat) * ShortTail.cost s g q:=by
  have b:=pmf_balance B1.N g.slot s q (Nat.lt_of_lt_of_le y1_pos hs)
    (Nat.le_trans (slot_small g) hs) hi
  rw [Rat.mul_assoc] at b
  have grow:=Deletion.growth (canonical g) q
  rw [← show ((46 : Nat) : Rat)=46 by rfl,← cast_diff (by omega : 46 ≤ q+1)] at grow
  have a:=link (mass_nn_at s hs g (q+1)) Rat.natCast_nonneg grow b
  rw [numer,Rat.natCast_mul]
  apply Rat.le_trans _ a
  have up : denom g q ≤ (q+1-46)*(s-g.slot):=Nat.mul_le_mul_left _ (by omega)
  have w:=Rat.natCast_le_natCast.mpr up
  rw [Rat.natCast_mul] at w
  exact Rat.mul_le_mul_of_nonneg_right w (Rat.mul_nonneg (mass_nn_at s hs g (q+1))
    (direct_nonneg (canonical g) _))
theorem back_formula (g : Owner) (q : Nat) (p : Nat × Nat) :
  back g q p=((p.1+p.2) * numer g q,p.2 * denom g q):=by
 cases p
 rfl
theorem weight_pos (g : Owner) (u n : Nat) {q : Nat} (lo : 46 ≤ q) :
    0 < (weight g q u n).2:=by
  induction n generalizing q with
  | zero=>exact Nat.zero_lt_one
  | succ n ih =>
    rw [weight,back_formula]
    exact Nat.mul_pos (ih (by omega)) (den_pos g lo)
theorem prepend {a b h t x y z : Rat}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (m : h*y ≤ t*x) (l : b*z ≤ a*y) :
    b*h*(y+z) ≤ (a+b)*t*x:=by
  have p : b*(y+z) ≤ (a+b)*y:=by grind
  calc
    b*h*(y+z)=h*(b*(y+z)):=by grind
    _ ≤ h*((a+b)*y):=Rat.mul_le_mul_of_nonneg_left p hh
    _=(a+b)*(h*y):=by grind
    _ ≤ (a+b)*(t*x):=Rat.mul_le_mul_of_nonneg_left m (by grind)
    _=(a+b)*t*x:=by grind
theorem single (f : Nat→ Rat) (q : Nat) : spanSum f q (q+1)=f q:=by
 rw [spanSum,Nat.add_sub_cancel_left,total,total,Rat.zero_add,Nat.add_zero]
def rest (s : Nat) (g : Owner) (q : Nat) :=
 spanSum (ShortTail.cost s g) (q+1) (B1.N+1)
theorem collapse {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {q n : Nat} (lo : 46 ≤ q)
    (last : q+n=112) :
    ((weight g q 1 n).2 : Rat) * rest s g q ≤
      ((weight g q 1 n).1 : Rat) * ShortTail.cost s g q:=by
  have top : 112 ≤ B1.N:=by decide
  induction n generalizing q with
  | zero =>
    have h : q=112:=by omega
    subst q
    have fit : ShortTail.Fits 112 1 g:=by
      unfold ShortTail.Fits
      cases g <;> decide +kernel
    change (1 : Rat) * rest s g 112 ≤ _
    rw [Rat.one_mul]
    exact ShortTail.remaining hs g fit top
  | succ n ih =>
    have more:=ih (q:=q+1) (by omega) (by omega)
    have step:=ratio hs g lo (by omega)
    have eq : rest s g q=ShortTail.cost s g (q+1) + rest s g (q+1):=by
      unfold rest
      rw [span_add (Nat.le_succ (q+1)) (by omega : q+1+1 ≤ B1.N+1),single]
    rw [weight,back_formula,eq]
    simp only [Rat.natCast_mul,Rat.natCast_add]
    exact prepend Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg step more
theorem rescale {a b t r x z : Rat} (p : 0 < b) (nt : 0 ≤ t) (nx : 0 ≤ x)
    (h : b*z ≤ a*x) (c : t*a ≤ r*b) :
    t*z ≤ r*x:=by
  apply Rat.le_of_mul_le_mul_right _ p
  calc
    t*z*b=t*(b*z):=by grind
    _ ≤ t*(a*x):=Rat.mul_le_mul_of_nonneg_left h nt
    _=t*a*x:=by grind
    _ ≤ r*b*x:=Rat.mul_le_mul_of_nonneg_right c nx
    _=r*x*b:=by grind
theorem remainder {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {k d r : Nat}
    (lo : 46 ≤ k) (hi : k ≤ 112) (h : Enough g k d r) :
    (d : Rat)*rest s g k ≤ (r : Rat)*ShortTail.cost s g k:=by
  have up:=collapse hs g (n:=112-k) lo (by omega)
  have w:=Rat.natCast_le_natCast.mpr (show d*(weight g k 1 (112-k)).1 ≤
      r*(weight g k 1 (112-k)).2 from h)
  rw [Rat.natCast_mul,Rat.natCast_mul] at w
  exact rescale (Rat.natCast_pos.mpr (weight_pos g 1 _ lo)) Rat.natCast_nonneg
    (Rat.mul_nonneg (mass_nn_at s hs g k) (direct_nonneg (canonical g) _)) up w
theorem diff_le {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) (k : Nat) :
    spanSum (ShortTail.diff s g) (k+1) (B1.N+1) ≤ rest s g k:=by
  apply span_le
  intro q _ _
  have nn : 0 ≤ localMean g 28:=direct_nonneg (canonical g) _
  exact Rat.mul_le_mul_of_nonneg_left (show localMean g q - localMean g 28 ≤ localMean g q
    by grind) (mass_nn_at s hs g q)
theorem capped {s : Nat} (hs : B1.Y1 ≤ s) (g : Owner) {k d r : Nat}
    (lo : 46 ≤ k) (hi : k ≤ 112) (h : Enough g k d r) :
    (d : Rat)*exactTail s g ≤ factor g *
      ((d : Rat)*ShortTail.explicitSum s g k + (r : Rat)*ShortTail.cost s g k):=by
  have top : 112 ≤ B1.N:=by decide
  change (d : Rat) * (factor g * spanSum (ShortTail.diff s g) 29 (B1.N+1)) ≤ _
  rw [span_add (by omega : 29 ≤ k+1) (by omega : k+1 ≤ B1.N+1),
    ← Rat.mul_assoc,Rat.mul_comm (d : Rat),Rat.mul_assoc,Rat.mul_add]
  apply Rat.mul_le_mul_of_nonneg_left _ (factor_nn g)
  exact Rat.add_le_add_left.mpr (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (diff_le hs g k) Rat.natCast_nonneg)
    (remainder hs g lo hi h))
def charge (g : Owner) (k d r : Nat) :=
 d * dot (coeff g) (excesses g) 29 (k+1-29) + r * (coeff g k * means g k)
theorem charge_eq (g : Owner) (k d r : Nat) :
  (d : Rat) * running g k + (r : Rat) * boundary g k =
  (charge g k d r : Rat) * plainUnit:=by
 have run : running g k=(dot (coeff g) (excesses g) 29 (k+1-29) : Rat) * plainUnit :=
  dot_eq (coeff g) (excesses g) 29 (k+1-29)
 have edge : boundary g k=((coeff g k * means g k : Nat) : Rat) * plainUnit :=
  mul_value _ _
 rw [run,edge,charge,Rat.natCast_add,Rat.add_mul,Rat.natCast_mul d,Rat.natCast_mul r,
  Rat.mul_assoc,Rat.mul_assoc]
theorem owed (g : Owner) {k d r : Nat} (lo : 46 ≤ k) (hi : k ≤ 112)
    (h : Enough g k d r) :
    (d : Rat)*exactTail B1.Y1 g ≤ factor g * ((charge g k d r : Rat) * plainUnit):=by
  rw [← charge_eq]
  apply Rat.le_trans (capped (Nat.le_refl _) g lo hi h)
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add (Rat.mul_le_mul_of_nonneg_left (higher g (by omega)) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_left (edge g (by omega)) Rat.natCast_nonneg)) (factor_nn g)
def ledger (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) (g : Owner) :=
 charge g (k g) d (r g)
def expense (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 census (weighted (ledger k d r))
def Paid (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 (expense k d r : Int) ≤ ((d : Rat) * Frozen.loss / ownerUnit).floor
def Valid (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 0 < d ∧ ∀ g,46 ≤ k g∧k g ≤ 112∧Enough g (k g) d (r g)
theorem paid_iff (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :
   Paid k d r ↔ (expense k d r : Rat) * ownerUnit ≤ (d : Rat) * Frozen.loss:=by
 have hp : 0 < ownerUnit:=by decide +kernel
 rw [Paid,Rat.le_floor_iff,Rat.intCast_natCast]
 have e:=Rat.div_mul_cancel (a:=(d : Rat) * Frozen.loss) (Rat.ne_of_gt hp)
 constructor
 · intro h
   have v:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
   rwa [e] at v
 · intro h
   apply Rat.le_of_mul_le_mul_right _ hp
   rwa [e]
theorem full_scale (a : Row) (x : Rat) : x * full a=full (fun g ↦ x * a g):=by
 unfold full bill
 grind
theorem cert {k r : Owner→ Nat} {d : Nat} (v : Valid k d r) (h : Paid k d r) :
    Grid exactTail Frozen.loss:=by
  have b:=(paid_iff k d r).mp h
  rw [expense,← census_eq] at b
  unfold Grid
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v.1)
  rw [Rat.mul_comm _ (d : Rat),Rat.mul_comm Frozen.loss]
  rw [full_scale]
  apply Rat.le_trans _ b
  apply full_mono
  intro g
  obtain ⟨lo,hi,t⟩:=v.2 g
  rw [← weighted_eq]
  exact owed g lo hi t
theorem supply {k r : Owner→ Nat} {d : Nat} (v : Valid k d r) (lo : Low) (hi : Paid k d r) :
    DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
  clip_from_grid ⟨(low lo).1,(low lo).2,cert v hi⟩
def common : Nat:=0xe8d4a51000
def from46 : Owner→ Nat
 | .u16=>0x3c902026519a16
 | .u32=>0x1a92bc93d7757d8
 | .u64=>0x113741c87e11ba68
def fromEarly : Owner→ Nat
 | .u16=>3982392735039
 | .u32=>4301144780729
 | .u64=>4084090975117
def from64 : Owner→ Nat
 | .u16=>965967279081
 | .u32=>1384392038460
 | .u64=>2129056927591
def from74 : Owner→ Nat
 | .u16=>494169378972
 | .u32=>652874915311
 | .u64=>889545625385
def at46 : Owner→ Nat:=fun _ ↦ 46
def at64 : Owner→ Nat:=fun _ ↦ 64
def at74 : Owner→ Nat:=fun _ ↦ 74
theorem tight46 (g : Owner) : Bracket g 46 common (from46 g):=by
 unfold Bracket Enough
 cases g <;> decide +kernel
theorem tightEarly (g : Owner) : Bracket g (early g) common (fromEarly g):=by
 unfold Bracket Enough
 cases g <;> decide +kernel
theorem tight64 (g : Owner) : Bracket g 64 common (from64 g):=by
 unfold Bracket Enough
 cases g <;> decide +kernel
theorem tight74 (g : Owner) : Bracket g 74 common (from74 g):=by
 unfold Bracket Enough
 cases g <;> decide +kernel
theorem valid46 : Valid at46 common from46 :=
 ⟨by decide,fun g ↦ ⟨Nat.le_refl _,by unfold at46; decide,(tight46 g).1⟩⟩
theorem validEarly : Valid early common fromEarly :=
 ⟨by decide,fun g ↦ ⟨by cases g <;> decide,by cases g <;> decide,(tightEarly g).1⟩⟩
theorem valid64 : Valid at64 common from64 :=
 ⟨by decide,fun g ↦ ⟨by unfold at64; decide,by unfold at64; decide,(tight64 g).1⟩⟩
theorem valid74 : Valid at74 common from74 :=
 ⟨by decide,fun g ↦ ⟨by unfold at74; decide,by unfold at74; decide,(tight74 g).1⟩⟩
theorem prices (g : Owner) {k d r t : Nat} (h : r ≤ d*t) :
    charge g k d r ≤ d * highRow g k t:=by
  rw [charge,highRow,Nat.mul_add,← Nat.mul_assoc d t]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem cheaper {k r t : Owner→ Nat} {d : Nat} (h : ∀ g,r g ≤ d*t g) :
    expense k d r ≤ d * highTotal k t:=by
  have a (g : Owner) :
      g.fullPos * weighted (ledger k d r) g ≤ d*(g.fullPos * weighted (high k t) g):=by
    rw [weighted,weighted,ledger,high]
    have f:=Nat.mul_le_mul_left g.fullPos (Nat.mul_le_mul_left (C4.zNum*g.slot)
      (prices g (k:=k g) (h g)))
    apply Nat.le_trans f
    exact Nat.le_of_eq (by ac_rfl)
  rw [expense,highTotal,census,census,Nat.mul_add d,Nat.mul_add d]
  exact Nat.add_le_add (Nat.add_le_add (a .u16) (a .u32)) (a .u64)
theorem preserve {k r t : Owner→ Nat} {d : Nat} (h : ∀ g,r g ≤ d*t g)
    (b : Accepted k t) : Paid k d r:=by
  apply (paid_iff _ _ _).mpr
  have e:=Rat.natCast_le_natCast.mpr (cheaper (k:=k) h)
  rw [Rat.natCast_mul] at e
  have pos : 0 ≤ ownerUnit:=by decide +kernel
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e pos)
  rw [Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left ((floor_iff _ _).mp b) Rat.natCast_nonneg
theorem cheaperEarly (h : Accepted early multiple) : Paid early common fromEarly :=
 preserve (fun g ↦ by cases g <;> decide +kernel) h
theorem cheaper64 (h : Through64) : Paid at64 common from64 :=
 preserve (fun g ↦ by cases g <;> decide +kernel) h
theorem cheaper74 (h : Through74) : Paid at74 common from74 :=
 preserve (fun g ↦ by cases g <;> decide +kernel) h
def Sufficient (limit : Owner→ Nat) :=
 ∃ k r : Owner→ Nat,Valid k common r∧(∀ g,k g ≤ limit g)∧Paid k common r
theorem accepts_old (h : Accepted early multiple∨Through64∨Through74) :
   Sufficient at74:=by
 rcases h with a | b | c
 · exact ⟨early,fromEarly,validEarly,fun g ↦ by cases g <;> decide,cheaperEarly a⟩
 · exact ⟨at64,from64,valid64,fun g ↦ by unfold at64 at74; decide,cheaper64 b⟩
 · exact ⟨at74,from74,valid74,fun _ ↦ Nat.le_refl _,cheaper74 c⟩
theorem through46 (lo : Low) (hi : Paid at46 common from46) :
  DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
 supply valid46 lo hi
def ceiling (a b : Nat):=(a+b-1)/b
theorem ceiling_le (a b r : Nat) (p : 0 < b) :
  ceiling a b ≤ r ↔ a ≤ r*b:=by
 rw [ceiling,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p,Nat.succ_mul]
 omega
def least (g : Owner) (q : Nat) :=
 let p:=weight g q 1 (112-q)
 ceiling (common*p.1) p.2
theorem least_iff (g : Owner) (q r : Nat) (lo : 46 ≤ q) :
  least g q ≤ r ↔ Enough g q common r :=
 ceiling_le _ _ _ (weight_pos g 1 (112-q) lo)
def rowCost (g : Owner) (q : Nat):=charge g q common (least g q)
def pick (g : Owner) : Nat→ Nat
 | 0=>46
 | n+1 =>
   let a:=pick g n
   if rowCost g a ≤ rowCost g (46+n+1) then a else 46+n+1
theorem choice (g : Owner) (n : Nat) :
   46 ≤ pick g n∧pick g n ≤ 46+n ∧
   ∀ q,46 ≤ q→ q ≤ 46+n→ rowCost g (pick g n) ≤ rowCost g q:=by
 induction n with
 | zero =>
   rw [pick]
   exact ⟨Nat.le_refl _,Nat.le_refl _,fun q a b ↦ by
     rw [show q=46 by omega]
     exact Nat.le_refl _⟩
 | succ n ih =>
   obtain ⟨a,b,h⟩:=ih
   rw [pick]
   split
   · rename_i le
     refine ⟨a,by omega,?_⟩
     intro q lo hi
     by_cases t : q=46+n+1
     · rwa [t]
     exact h q lo (by omega)
   · rename_i gt
     refine ⟨by omega,by omega,?_⟩
     intro q lo hi
     by_cases t : q=46+n+1
     · rw [t]
       exact Nat.le_refl _
     exact Nat.le_trans (Nat.le_of_not_ge gt) (h q lo (by omega))
def chosen (limit : Owner→ Nat) (g : Owner):=pick g (min 112 (limit g) - 46)
def fee (limit : Owner→ Nat) (g : Owner):=least g (chosen limit g)
def Best (limit : Owner→ Nat):=Paid (chosen limit) common (fee limit)
theorem chosen_valid (limit : Owner→ Nat) : Valid (chosen limit) common (fee limit):=by
 refine ⟨by decide,fun g ↦ ?_⟩
 obtain ⟨lo,hi,_⟩:=choice g (min 112 (limit g) - 46)
 rw [chosen,fee,chosen]
 exact ⟨lo,by omega,(least_iff _ _ _ lo).mp (Nat.le_refl _)⟩
theorem cheapest (limit : Owner→ Nat) {k r : Owner→ Nat} (v : Valid k common r)
    (h : ∀ g,k g ≤ limit g) (g : Owner) :
    ledger (chosen limit) common (fee limit) g ≤ ledger k common r g:=by
  obtain ⟨lo,hi,en⟩:=v.2 g
  have a:=h g
  have b:=(choice g (min 112 (limit g) - 46)).2.2 (k g) lo (by omega)
  apply Nat.le_trans b
  rw [rowCost,ledger,charge,charge]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((least_iff _ _ _ lo).mpr en)) _
theorem best_of {limit : Owner→ Nat} (h : Sufficient limit) : Best limit:=by
  obtain ⟨k,r,v,le,p⟩:=h
  have a (g : Owner) :
      g.fullPos * weighted (ledger (chosen limit) common (fee limit)) g ≤
        g.fullPos * weighted (ledger k common r) g :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cheapest limit v le g))
  have b : expense (chosen limit) common (fee limit) ≤ expense k common r :=
    Nat.add_le_add (Nat.add_le_add (a .u16) (a .u32)) (a .u64)
  exact Int.le_trans (Int.ofNat_le.mpr b) p
theorem best_iff (limit : Owner→ Nat) (h : ∀ g,46 ≤ limit g) :
  Best limit ↔ Sufficient limit:=by
 refine ⟨fun p ↦ ⟨chosen limit,fee limit,chosen_valid limit,?_,p⟩,best_of⟩
 intro g
 have lo:=h g
 have u:=(choice g (min 112 (limit g) - 46)).2.1
 unfold chosen
 omega
theorem use_best (limit : Owner→ Nat) (lo : Low) (hi : Best limit) :
  DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
 supply (chosen_valid limit) lo hi
theorem upgrade :
   (Best at74 ↔ Sufficient at74) ∧
   ((Accepted early multiple∨Through64∨Through74)→ Best at74) ∧
   (Low→ Best at74→ DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss) ∧
   (Low→ Paid at46 common from46→ DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss) :=
 ⟨best_iff at74 (fun _ ↦ by unfold at74; decide),fun h ↦ best_of (accepts_old h),
   use_best at74,through46⟩
end A156.G2.ClipBridge.Pop.SharedRows.Variable
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.LiftMean
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open A156.G2.ClipBridge.Pop.Weights
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipTail
open Candidate.Scheme.A156.ClipMean
def chance (s w : Nat):=(w : Rat) / (s : Rat)
theorem window {s w : Nat} (p : 0 < s) (h : w ≤ s) : Bernstein.Window (chance s w):=by
  have hp:=Rat.natCast_pos.mpr p
  constructor
  · rw [chance,Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (C4.rat_inv_nonneg_of_pos hp)
  · exact (C4.rat_div_le_one_iff hp).mpr (Rat.natCast_le_natCast.mpr h)
theorem normalized {s w : Nat} (p : 0 < s) (h : w ≤ s) (n : Nat) (f : Nat→ Rat) :
    VisitsQ (s-w) w n f=(s : Rat)^n * Bernstein.bin (chance s w) f n:=by
  have prob : chance s w * (s : Rat)=(w : Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p))
  induction n generalizing f with
  | zero=>rw [VisitsQ,Rat.pow_zero,Bernstein.bin,Rat.one_mul]
  | succ n ih =>
    rw [VisitsQ,ih,ih,Rat.pow_succ,Bernstein.bin,Bernstein.mix,cast_diff h]
    change ((s : Rat) - (w : Rat)) * ((s : Rat)^n * Bernstein.bin (chance s w) f n) +
      (w : Rat) * ((s : Rat)^n * Bernstein.bin (chance s w) (Bernstein.shift f) n)=_
    grind
theorem bin_eq {s w : Nat} (p : 0 < s) (h : w ≤ s) (n : Nat) (f : Nat→ Rat) :
    average s w n f=Bernstein.bin (chance s w) f n:=by
  have hp:=C4.rat_pow_pos (Rat.natCast_pos.mpr p) n
  rw [average,normalized p h,Rat.div_def,Rat.mul_comm ((s : Rat)^n),Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hp),Rat.mul_one]
def ratio:=chance B1.Y1 B1.Y2
def inflation : Rat:=((B1.Y1 : Rat) / (B1.Y2 : Rat))^46
theorem numeric :
  0 < B1.Y2∧B1.Y2 ≤ B1.Y1∧Bernstein.Window ratio∧0 < inflation ∧
  inflation * ratio^46=1∧inflation * (586/1000) ≤ 112/100:=by
 unfold Bernstein.Window ratio
 decide +kernel
theorem link (g : Owner) : chance B1.Y2 g.slot * ratio=chance B1.Y1 g.slot:=by
 cases g <;> decide +kernel
theorem fits2 (g : Owner) : g.slot ≤ B1.Y2:=by cases g <;> decide +kernel
theorem growth (g : Owner) : Bernstein.Growth 46 (localMean g) :=
 Deletion.growth (canonical g)
def credit (g : Owner) (q : Nat):=Bernstein.saving ratio 46 (localMean g) q
theorem credit_nn (g : Owner) : NonnegQ (credit g) :=
 Bernstein.saving_nonneg numeric.2.2.1 (direct_nonneg (canonical g)) 46
theorem weighted (g : Owner) :
  ratio^46 * average B1.Y2 g.slot B1.N (localMean g) +
   average B1.Y2 g.slot B1.N (credit g) ≤ average B1.Y1 g.slot B1.N (localMean g):=by
 have a:=Bernstein.with_saving (window numeric.1 (fits2 g)) numeric.2.2.1
  (direct_nonneg (canonical g)) (growth g) B1.N
 rw [link] at a
 rw [bin_eq numeric.1 (fits2 g),bin_eq numeric.1 (fits2 g),bin_eq y1_pos (slot_small g)]
 exact a
def cost : Cost:=fun s g ↦ factor g * average s g.slot B1.N (localMean g)
def first : Rat:=full (cost B1.Y1)
def second : Rat:=full (cost B1.Y2)
def discount : Row:=fun g ↦ factor g * average B1.Y2 g.slot B1.N (credit g)
def saved:=full discount
theorem discounted : ratio^46 * second + saved ≤ first:=by
 rw [second,saved,first,SharedRows.Variable.full_scale,← full_add]
 apply full_mono
 intro g
 have a:=Rat.mul_le_mul_of_nonneg_left (weighted g) (factor_nn g)
 simp only [cost,discount]
 apply Rat.le_trans _ a
 grind
theorem saved_nonneg : 0 ≤ saved:=by
 have h : full (fun _ ↦ 0) ≤ full discount:=by
  apply full_mono
  intro g
  exact Rat.mul_nonneg (factor_nn g) (average_nn numeric.1 _ (credit_nn g))
 simpa only [saved,full,bill,Rat.mul_zero,Rat.add_zero] using h
theorem transport_price {u : Rat} (h : first ≤ u) :
    second + inflation * saved ≤ inflation * u:=by
  have b:=Rat.mul_le_mul_of_nonneg_left (Rat.le_trans discounted h) (Rat.le_of_lt numeric.2.2.2.1)
  rwa [Rat.mul_add,← Rat.mul_assoc,numeric.2.2.2.2.1,Rat.one_mul] at b
theorem below_sum {x y : Rat} (h : 0 ≤ y) : x ≤ x+y:=by grind
theorem weak_price {u : Rat} (h : first ≤ u) : second ≤ inflation * u:=by
  have a:=transport_price h
  have b:=Rat.mul_nonneg (Rat.le_of_lt numeric.2.2.2.1) saved_nonneg
  exact Rat.le_trans (below_sum b) a
def Direct (y : Nat) (u : Rat) : Prop :=
 0 ≤ u ∧ ∀ (t : Target) (E : List Position),E.Nodup→ y ≤ retained E→
  sumFinQ E.length (fun i ↦ a150Weight E[i] *
   (MultiExpQ (slotW E) B1.N (fun c ↦ direct (law frozenBooks t E[i]) (c i)) /
    (retained E : Rat) ^ B1.N)) ≤ u
theorem input_eq (t : Target) (E : List Position) (lo : B1.Y2 ≤ retained E) :
  sumFinQ E.length (fun i ↦ a150Weight E[i] *
   (MultiExpQ (slotW E) B1.N (fun c ↦ direct (law frozenBooks t E[i]) (c i)) /
    (retained E : Rat) ^ B1.N))=charge cost E:=by
 have pos:=Nat.lt_of_lt_of_le numeric.1 lo
 apply sumFinQ_congr
 intro i
 rw [cost,factor_eq,average,transport E[i] t,
  visitsQ_div_eq_sumRange_binomPMF _ _ _ pos
   (Nat.le_trans (fits2 (stratum E[i])) lo),multiExpQ_single_div_eq_binomPMF E pos]
 rfl
theorem bill_nonneg {s : Nat} (p : 0 < s) (a b c : Nat) : 0 ≤ bill (cost s) a b c:=by
  have nn (g : Owner) : 0 ≤ cost s g :=
    Rat.mul_nonneg (factor_nn g) (average_nn p _ (direct_nonneg (canonical g)))
  have row (m : Nat) (g : Owner):=Rat.mul_nonneg
    (show (0 : Rat) ≤ m from Rat.natCast_nonneg) (nn g)
  have h:=rat_add_le_add (rat_add_le_add (row a .u16) (row b .u32)) (row c .u64)
  simpa only [bill,Rat.zero_add] using h
theorem direct_full {y : Nat} (floor : B1.Y2 ≤ y) {u : Rat} (h : full (cost y) ≤ u) :
    Direct y u:=by
  have p:=Nat.lt_of_lt_of_le numeric.1 floor
  refine ⟨Rat.le_trans (bill_nonneg p _ _ _) h,?_⟩
  intro t E nd lo
  have low:=Nat.le_trans floor lo
  rw [input_eq t E low]
  have miss:=charge_add_missing cost E nd
  have pos:=bill_nonneg (Nat.lt_of_lt_of_le numeric.1 low)
    (missing E .u16) (missing E .u32) (missing E .u64)
  have a : charge cost E ≤ full (cost (retained E)):=by
    rw [← miss]
    exact below_sum pos
  apply Rat.le_trans a
  apply Rat.le_trans _ h
  apply full_mono
  intro g
  exact Rat.mul_le_mul_of_nonneg_left (average_le p (Nat.le_trans (fits2 g) floor) lo B1.N
    (direct_rising (canonical g))) (factor_nn g)
theorem pair {u v : Rat} (a : first ≤ u) (b : second ≤ v) :
    Direct B1.Y1 u∧Direct B1.Y2 v :=
  ⟨direct_full numeric.2.1 a,direct_full (Nat.le_refl _) b⟩
theorem split_total (w f b : Nat→ Rat) (n : Nat) :
  total (fun q ↦ w q * f q) n =
   total (fun q ↦ w q * b q) n + total (fun q ↦ w q * (f q - b q)) n:=by
 induction n with
 | zero=>rw [total,total,total,Rat.zero_add]
 | succ n ih=>rw [total,total,total,ih]; grind
theorem cap_total (g : Owner) :
   total (fun q ↦ mass B1.Y1 g q * directCapMean 28 (canonical g) q) (B1.N+1) =
     row (mass B1.Y1 g) (localMean g):=by
 let a:=canonical g
 rw [compress _ _ (by decide) (unit_mass g) (directCapMean_zero 28 a)
   (fun _ h ↦ directCapMean_plateau 28 a h)]
 unfold row a canonical localMean
 rw [cap_agrees (Nat.le_refl 28)]
 apply congrArg (· + _)
 unfold spanSum
 apply agree
 intro i hi
 dsimp only
 rw [cap_agrees (by omega : 1+i ≤ 28)]
 rfl
theorem row_split (g : Owner) :
  cost B1.Y1 g=exactMean B1.Y1 g + exactTail B1.Y1 g:=by
 have a:=reduction (n:=B1.N) (mass B1.Y1 g) (localMean g) (directCapMean 28 (canonical g))
  (by decide) (fun _ h ↦ cap_agrees h frozenBooks baseTarget (rep g))
  (fun _ h ↦ directCapMean_plateau 28 (canonical g) h)
 rw [cost,grid_eq _ (Nat.le_refl _),split_total _ _ (directCapMean 28 (canonical g)),
  cap_total,a,Rat.mul_add]
 rfl
theorem first_split :
  first=full (exactMean B1.Y1) + full (exactTail B1.Y1):=by
 rw [first,← full_add]
 exact congrArg full (funext row_split)
theorem pair_grid {u v : Rat} (h : Grid exactMean u) (t : Grid exactTail v) :
    first ≤ u + v:=by
  rw [first_split]
  exact rat_add_le_add h t
def base:=Frozen.capMean + Frozen.loss
theorem base_room : base < 586/1000∧inflation * base < 1119/1000:=by
 decide +kernel
theorem original (h : Grid exactMean Frozen.capMean) (t : Grid exactTail Frozen.loss) :
  Direct B1.Y1 base∧Direct B1.Y2 (1119/1000):=by
 have a : first ≤ base:=pair_grid h t
 exact pair a (Rat.le_trans (weak_price a) (Rat.le_of_lt base_room.2))
theorem relaxed (h : first ≤ 586/1000) :
  Direct B1.Y1 (586/1000)∧Direct B1.Y2 (112/100) :=
 pair h (Rat.le_trans (weak_price h) numeric.2.2.2.2.2)
open A156.G2.ClipBridge.Pop.SharedRows
open A156.G2.ClipBridge.Pop.SharedRows.Variable
def amount (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 d * meanTotal means + expense k d r
def Covers (u : Rat) (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 (amount k d r : Int) ≤ ((d : Rat) * u / ownerUnit).floor
def Joint (u : Rat) (limit : Owner→ Nat) :=
 Covers u (chosen limit) common (fee limit)
theorem mean_integer : full (exactMean B1.Y1) ≤ (meanTotal means : Rat) * ownerUnit:=by
 rw [means_eq,← Weights.mean_eq]
 exact full_mono (fun g ↦ mean_upper g _ (Weights.mean_rows g))
theorem tail_integer {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r) :
    (d : Rat) * full (exactTail B1.Y1) ≤ (expense k d r : Rat) * ownerUnit:=by
  rw [full_scale,expense,← census_eq]
  apply full_mono
  intro g
  obtain ⟨lo,hi,t⟩:=v.2 g
  rw [← weighted_eq]
  exact owed g lo hi t
theorem combined {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r) :
    (d : Rat) * first ≤ (amount k d r : Rat) * ownerUnit:=by
  rw [first_split,Rat.mul_add,amount,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc]
  exact rat_add_le_add (Rat.mul_le_mul_of_nonneg_left mean_integer Rat.natCast_nonneg)
    (tail_integer v)
theorem cover_iff (u : Rat) (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :
   Covers u k d r ↔ (amount k d r : Rat) * ownerUnit ≤ (d : Rat) * u:=by
 have hp : 0 < ownerUnit:=by decide +kernel
 rw [Covers,Rat.le_floor_iff,Rat.intCast_natCast]
 have e:=Rat.div_mul_cancel (a:=(d : Rat) * u) (Rat.ne_of_gt hp)
 constructor
 · intro h
   have v:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
   rwa [e] at v
 · intro h
   apply Rat.le_of_mul_le_mul_right _ hp
   rwa [e]
theorem pooled {u : Rat} {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r)
    (h : Covers u k d r) : first ≤ u :=
  Rat.le_of_mul_le_mul_left (Rat.le_trans (combined v) ((cover_iff _ _ _ _).mp h))
    (Rat.natCast_pos.mpr v.1)
theorem budget {u : Rat} {limit : Owner→ Nat} (h : Joint u limit) : first ≤ u :=
  pooled (chosen_valid limit) h
theorem fold_old {limit : Owner→ Nat} (m : meanTotal means ≤ meanAllowance)
    (t : Best limit) : Joint base limit:=by
  have a:=(Weights.mean_iff means).mpr m
  rw [Weights.mean_eq] at a
  have b:=(paid_iff _ _ _).mp t
  apply (cover_iff _ _ _ _).mpr
  rw [amount,Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc,base,Rat.mul_add]
  exact rat_add_le_add (Rat.mul_le_mul_of_nonneg_left a Rat.natCast_nonneg) b
namespace Raw
def Line (g : Owner) (k : Nat) (m : Nat→ Nat) :=
 ∀ q,1 ≤ q→ q ≤ k→ localMean g q ≤ value (m q)
def Rows (k : Owner→ Nat) (m : Table) := ∀ g,Line g (k g) (m g)
def units (g : Owner) (k d r : Nat) (m : Nat→ Nat) :=
 d * dot (coeff g) m 1 k + r * (coeff g k * m k)
def ledger (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) (m : Table) (g : Owner) :=
 units g (k g) d (r g) (m g)
def amount (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) (m : Table) :=
 census (Weights.weighted (ledger k d r m))
def Pays (u : Rat) (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) (m : Table) :=
 (amount k d r m : Int) ≤ ((d : Rat)*u / ownerUnit).floor
theorem start (g : Owner) (k : Nat) (big : k ≤ B1.N) :
   average B1.Y1 g.slot B1.N (localMean g) =
     spanSum (ShortTail.cost B1.Y1 g) 1 (k+1) + rest B1.Y1 g k:=by
 rw [grid_eq _ (Nat.le_refl _)]
 change total (ShortTail.cost B1.Y1 g) _=_
 have z : total (ShortTail.cost B1.Y1 g) 1=0:=by
   rw [total,total,ShortTail.cost,localMean,direct_zero,Rat.mul_zero,Rat.add_zero]
 rw [Candidate.Scheme.A156.ClipMass.split (show 1 ≤ B1.N+1 by decide),z,Rat.zero_add,
   span_add (show 1 ≤ k+1 by omega) (show k+1 ≤ B1.N+1 by omega)]
 rfl
theorem prefix_bound (g : Owner) {k : Nat} (hi : k ≤ 112) {m : Nat→ Nat} (h : Line g k m) :
    spanSum (ShortTail.cost B1.Y1 g) 1 (k+1) ≤ (dot (coeff g) m 1 k : Rat)*plainUnit:=by
  rw [← dot_eq]
  have eq : total (fun i ↦ value (coeff g (1+i)) * value (m (1+i))) k =
      spanSum (fun i ↦ rate g i * value (m i)) 1 (k+1):=by
    rw [spanSum,show k+1-1=k by omega]
    rfl
  rw [eq]
  apply span_le
  intro q lo top
  have v : 112 ≤ B1.N:=by decide
  exact product (mass_le g q (by omega)) (direct_nonneg (canonical g) q) (rate_nn g q)
    (h q lo (by omega))
theorem row_price (g : Owner) {k d r : Nat} (lo : 46 ≤ k) (hi : k ≤ 112)
    (v : Enough g k d r) {m : Nat→ Nat} (h : Line g k m) :
    (d : Rat)*cost B1.Y1 g ≤ factor g * ((units g k d r m : Rat)*plainUnit):=by
  have top : 112 ≤ B1.N:=by decide
  have a:=start g k (by omega)
  have b : ShortTail.cost B1.Y1 g k ≤ ((coeff g k * m k : Nat) : Rat)*plainUnit:=by
    rw [← mul_value]
    exact product (mass_le g k (by omega)) (direct_nonneg (canonical g) k) (rate_nn g k)
      (h k (by omega) (Nat.le_refl _))
  have c:=Rat.le_trans (remainder (Nat.le_refl _) g lo hi v)
    (Rat.mul_le_mul_of_nonneg_left b Rat.natCast_nonneg)
  rw [cost,a,← Rat.mul_assoc,Rat.mul_comm (d : Rat),Rat.mul_assoc,Rat.mul_add,units,
    Rat.natCast_add,Rat.natCast_mul d,Rat.natCast_mul r,Rat.add_mul,
    Rat.mul_assoc (d : Rat) _ plainUnit,Rat.mul_assoc (r : Rat) _ plainUnit]
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add (Rat.mul_le_mul_of_nonneg_left (prefix_bound g hi h) Rat.natCast_nonneg) c)
      (factor_nn g)
theorem paid_bound {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r) {m : Table}
    (h : Rows k m) : (d : Rat) * first ≤ (amount k d r m : Rat) * ownerUnit:=by
  rw [first,full_scale,amount,← census_eq]
  apply full_mono
  intro g
  obtain ⟨l,u,t⟩:=v.2 g
  rw [← weighted_eq]
  exact row_price g l u t (h g)
theorem source {u : Rat} {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r)
    {m : Table} (h : Rows k m) (p : Pays u k d r m) : first ≤ u:=by
  have hp : 0 < ownerUnit:=by decide +kernel
  rw [Pays,Rat.le_floor_iff,Rat.intCast_natCast] at p
  have a:=Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt hp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] at a
  exact Rat.le_of_mul_le_mul_left (Rat.le_trans (paid_bound v h) a) (Rat.natCast_pos.mpr v.1)
theorem ceiling (k : Owner→ Nat) : Rows k means:=by
 intro g q _ _
 rw [means_eq]
 exact (round_interval (direct_nonneg (canonical g) _)).1
theorem least_units (g : Owner) {k d r : Nat} (lo : 1 ≤ k) {m : Nat→ Nat} (h : Line g k m) :
    units g k d r (means g) ≤ units g k d r m:=by
  have a (q : Nat) (l : 1 ≤ q) (u : q ≤ k) : means g q ≤ m q:=by
    rw [means_eq]
    exact Least.least (h q l u)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Least.dot_mono _ _ _ 1 _
    (fun q l u ↦ a q l (by omega)))) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (a k lo (Nat.le_refl _))))
theorem optimum {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r) (u : Rat) :
    (∃ m,Rows k m∧Pays u k d r m) ↔ Pays u k d r means:=by
  refine ⟨?_,fun p ↦ ⟨means,ceiling k,p⟩⟩
  rintro ⟨m,h,p⟩
  have a : amount k d r means ≤ amount k d r m:=by
    apply Least.weight
    intro g
    have l:=(v.2 g).1
    exact least_units g (by omega) (h g)
  exact Int.le_trans (Int.ofNat_le.mpr a) p
theorem add_value (a b : Nat) : value (a+b)=value a + value b:=by
 unfold value
 rw [Rat.natCast_add,Rat.div_def,Rat.div_def,Rat.div_def,Rat.add_mul]
theorem combine_entry (g : Owner) {q : Nat} (l : 29 ≤ q) (u : q < 128) :
    means g q ≤ means g 28 + excesses g q:=by
  rw [means_eq,excesses_eq]
  apply Least.least
  rw [add_value]
  have h := rat_add_le_add (Weights.mean_rows g 28 (by decide) (Nat.le_refl 28))
    (excess_rows g q l u)
  have e (a b : Rat) : a + (b-a)=b:=by grind
  rwa [e] at h
def partialWeight (g : Owner) (q : Nat):=(sweep g 1 q).2
theorem next_weight (g : Owner) (q : Nat) :
  partialWeight g (q+1)=partialWeight g q + coeff g q:=by
 rw [partialWeight,sweep]
 rfl
theorem part_mono (g : Owner) {q t : Nat} (h : q ≤ t) :
    partialWeight g q ≤ partialWeight g t:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.add_succ,next_weight]
    exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem last_covers (g : Owner) {q : Nat} (hi : q ≤ 128) :
    partialWeight g q ≤ last g + partialWeight g 28:=by
  have h : partialWeight g q ≤ Beyond.scale + 2^21 :=
    Nat.le_trans (part_mono g hi) (Weights.budget g)
  have a : (2:Nat)^21 ≤ 2^76:=by decide +kernel
  change partialWeight g q ≤ Beyond.scale + 2^76 - partialWeight g 28 + partialWeight g 28
  omega
theorem split_charge (g : Owner) (n : Nat) (hi : 29+n ≤ 128) :
  dot (coeff g) (means g) 1 (28+n) + partialWeight g 28 * means g 28 ≤
   dot (coeff g) (means g) 1 27 + partialWeight g (29+n) * means g 28 +
    dot (coeff g) (excesses g) 29 n:=by
 induction n with
 | zero =>
  rw [Nat.add_zero,Nat.add_zero,next_weight g 28,Nat.add_mul]
  conv=>lhs; lhs; rw [dot]
  conv=>rhs; rhs; rw [dot]
  rw [show 1+27=28 by rfl]
  omega
 | succ n ih =>
  have a:=ih (by omega)
  have b:=Nat.mul_le_mul_left (coeff g (29+n))
   (combine_entry g (q:=29+n) (by omega) (by omega))
  rw [Nat.mul_add] at b
  rw [Nat.add_succ,dot,Nat.add_succ,next_weight g (29+n),Nat.add_mul,
   show 1+(28+n)=29+n by omega]
  conv=>rhs; rhs; rw [dot]
  omega
theorem no_excess (g : Owner) {k : Nat} (lo : 28 ≤ k) (hi : k < 128) :
    dot (coeff g) (means g) 1 k ≤
      prefixInt means g + dot (coeff g) (excesses g) 29 (k+1-29) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le lo
  have a:=split_charge g n (by omega)
  have b:=Nat.mul_le_mul_right (means g 28) (last_covers g (q:=29+n) (by omega))
  rw [Nat.add_mul] at b
  rw [prefixInt,show 28+n+1-29=n by omega]
  omega
theorem pooled_row (g : Owner) {k d r : Nat} (lo : 28 ≤ k) (hi : k < 128) :
    units g k d r (means g) ≤ d * prefixInt means g + Variable.charge g k d r:=by
  rw [units,Variable.charge,← Nat.add_assoc,← Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (no_excess g lo hi)) _
theorem linear (a b : Owner→ Nat) (d : Nat) :
  census (Weights.weighted (fun g ↦ d*a g + b g)) =
   d * census (Weights.weighted a) + census (Weights.weighted b):=by
 unfold census Weights.weighted
 simp only [Nat.mul_add]
 ac_rfl
theorem pooled_amount {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r) :
    amount k d r means ≤ LiftMean.amount k d r:=by
  rw [LiftMean.amount,meanTotal,expense,← linear]
  apply Least.weight
  intro g
  obtain ⟨l,u,_⟩:=v.2 g
  exact pooled_row g (by omega) (by omega)
theorem pooled_pays {u : Rat} {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r)
    (h : Covers u k d r) : Pays u k d r means :=
  Int.le_trans (Int.ofNat_le.mpr (pooled_amount v)) h
def Ready (u : Rat) (limit : Owner→ Nat) :=
 ∃ k r : Owner→ Nat,Variable.Valid k common r∧(∀ g,k g ≤ limit g) ∧
  Pays u k common r means
theorem from_joint {u : Rat} {limit : Owner→ Nat} (hl : ∀ g,46 ≤ limit g)
    (h : Joint u limit) : Ready u limit:=by
  refine ⟨chosen limit,fee limit,chosen_valid limit,?_,pooled_pays (chosen_valid limit) h⟩
  intro g
  have a:=hl g
  have b:=(choice g (min 112 (limit g) - 46)).2.1
  unfold chosen
  omega
theorem price {u : Rat} {limit : Owner→ Nat} (h : Ready u limit) : first ≤ u:=by
  obtain ⟨k,r,v,_,b⟩:=h
  exact source v (ceiling k) b
theorem next_pair {limit : Owner→ Nat} (h : Ready base limit) :
    Direct B1.Y1 base∧Direct B1.Y2 (1119/1000) :=
  pair (price h) (Rat.le_trans (weak_price (price h)) (Rat.le_of_lt base_room.2))
theorem relaxed_pair {limit : Owner→ Nat} (h : Ready (586/1000) limit) :
    Direct B1.Y1 (586/1000)∧Direct B1.Y2 (112/100) :=
  relaxed (price h)
theorem small {u : Rat} (h : Pays u at46 common from46 means) : Ready u at46 :=
  ⟨at46,from46,valid46,fun _ ↦ Nat.le_refl _,h⟩
def strictLimit : Nat :=
  ((common : Rat)*base / ownerUnit).floor.toNat
def looseLimit : Nat :=
  ((common : Rat)*(586/1000) / ownerUnit).floor.toNat
theorem limits :
  (strictLimit : Int)=((common : Rat)*base / ownerUnit).floor ∧
  (looseLimit : Int)=((common : Rat)*(586/1000) / ownerUnit).floor ∧
  strictLimit < looseLimit:=by
 decide +kernel
def Remaining (m : Table) := ∀ g q,2 ≤ q→ q ≤ 46→ localMean g q ≤ values m g q
def tally (m : Table):=amount at46 common from46 (First.supply First.raw m)
theorem fill {m : Table} (h : Remaining m) : Rows at46 (First.supply First.raw m):=by
  intro g q l r
  rw [First.supply]
  split
  · subst q
    rw [← First.mean]
    exact (round_interval (direct_nonneg (canonical g) _)).1
  · exact h g q (by omega) r
theorem more_room {m : Table} (h : Remaining m) (p : tally m ≤ looseLimit) :
    Direct B1.Y1 (586/1000)∧Direct B1.Y2 (112/100):=by
  apply relaxed_pair
  apply small
  have a : Pays (586/1000) at46 common from46 (First.supply First.raw m):=by
    rw [Pays,← limits.2.1]
    exact Int.ofNat_le.mpr p
  exact (optimum valid46 _).mp ⟨_,fill h,a⟩
theorem existing (m : meanTotal means ≤ meanAllowance) (h : Best at74) :
  Ready base at74 :=
 from_joint (fun _ ↦ by unfold at74; decide) (fold_old m h)
end Raw
end A156.G2.ClipBridge.Pop.LiftMean
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.LiftMean.Original
open A156.G2.Consumer A156.G2.Thinning A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
open A156.G2.ClipBridge.Pop.SharedRows A156.G2.ClipBridge.Pop.SharedRows.Variable
theorem fields (y : Nat) (u : Rat) :
  Direct y u ↔ DirectMeanBoundAtFullN frozenBooks y u :=
 ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.mu_nonneg,h.direct_le⟩⟩
end A156.G2.ClipBridge.Pop.LiftMean.Original
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.LiftMean
open A156.G2.Consumer A156.G2.Thinning A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
open A156.G2.ClipBridge.Pop.SharedRows A156.G2.ClipBridge.Pop.SharedRows.Variable
def Both :=
 DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss ∧
  Direct B1.Y1 base∧Direct B1.Y2 (1119/1000)
theorem with_means (limit : C4.Owner→ Nat) (lo : Low) (hi : Best limit) : Both:=by
 have fixed :=
   Candidate.Scheme.Evo.Racdf4bb4fb7a37f192c5bbee36c73018ea39b93b40305f66fc13a7143f14940a
 have a : First.Remaining localMean means:=by
   rw [means_eq]
   exact fun g q l h ↦ Weights.mean_rows g q (by omega) h
 have b : First.Remaining localPrice charges:=by
   rw [charges_eq]
   exact fun g q l h ↦ margin_rows g q (by omega) h
 have small := fixed.2 means charges a b (by rw [supplied_mean]; exact lo.1)
   (by rw [supplied_price]; exact lo.2)
 have all:=cert (chosen_valid limit) hi
 exact ⟨clip_from_grid ⟨small.1,small.2,all⟩,original small.1 all⟩
theorem by_older (lo : Low) (hi : Accepted early multiple∨Through64∨Through74) : Both :=
 ⟨full_counts lo hi,Raw.next_pair (Raw.existing lo.1 (best_of (accepts_old hi)))⟩
theorem downstream :
  (∀ limit : C4.Owner→ Nat,Low→ Best limit→ Both) ∧
  (Low→ (Accepted early multiple∨Through64∨Through74)→ Both) ∧
  (∀ m : Table,Raw.Remaining m→ Raw.tally m ≤ Raw.looseLimit→
   Direct B1.Y1 (586/1000)∧Direct B1.Y2 (112/100)) :=
 ⟨with_means,by_older,fun _ ↦ Raw.more_room⟩
end A156.G2.ClipBridge.Pop.LiftMean
end
end
section
noncomputable section
namespace A156.Deletion.Excess
open A156.C4 A156.Partition A156.Tail A156.G2.Lift
open scoped Classical
variable {c n : Nat}
def front (l : c ≤ n) (H : Tape n) : Tape c:=fun i ↦ H ⟨i.val,by omega⟩
theorem in_front (l : c ≤ n) (H : Tape n) : Included (front l H) H:=by
 intro i
 exact ⟨⟨i.val,by omega⟩,rfl⟩
theorem front_cons (l : c ≤ n) (x : Mark) (H : Tape n) :
  front (Nat.succ_le_succ l) (Fin.cases x H)=Fin.cases x (front l H):=by
 funext i
 cases i using Fin.cases with
 | zero=>rfl
 | succ i=>rfl
theorem front_run (a : Mean Mark) (l : c ≤ n) (f : Tape c→ Rat) :
  (a.iid n).run (fun H ↦ f (front l H))=(a.iid c).run f:=by
 induction c generalizing n with
 | zero =>
  have e (H : Tape n) : front l H=fun i ↦ Fin.elim0 i:=by
   funext i
   exact Fin.elim0 i
  simp only [e,Mean.const]
  rfl
 | succ c ih =>
  cases n with
  | zero=>omega
  | succ n =>
   have y : c ≤ n:=by omega
   change a.run (fun x ↦ (a.iid n).run (fun H ↦ f (front l (Fin.cases x H)))) =
    a.run (fun x ↦ (a.iid c).run (fun H ↦ f (Fin.cases x H)))
   apply a.cong
   intro x
   simp only [front_cons y]
   exact ih y (fun H ↦ f (Fin.cases x H))
def index (p : 46 ≤ n) (i : Fin 46) : Fin (n+1):=⟨i.val,by omega⟩
def short (l : c < 46) (p : 46 ≤ n) (H : Tape (n+1)) (t : Mark) (i : Fin 46) :=
 Direct (front (show c ≤ n by omega) (omitAt (index p i) H)) t
theorem inside (l : c < 46) (p : 46 ≤ n) (H : Tape (n+1)) (t : Mark) (i : Fin 46)
  (h : short l p H t i) : after H t (index p i) :=
 direct_included _ _ t (in_front (show c ≤ n by omega) _) h
theorem outside (l : c < 46) (p : 46 ≤ n) (H : Tape (n+1)) (t : Mark) (i : Fin 46)
  (h : short l p H t i) (j : Fin (n+1)) (hj : 46 ≤ j.val) : after H t j:=by
 unfold short at h
 apply direct_included _ _ t _ h
 intro x
 let k:=if x.val < i.val then x.val else x.val+1
 have small : k < 46:=by unfold k; split <;> omega
 refine ⟨⟨k,by omega⟩,?_⟩
 simp only [front,omitAt,index,if_pos (show k < j.val by omega)]
 rfl
theorem full_of_short (l : c < 46) (p : 46 ≤ n) (H : Tape (n+1)) (t : Mark) (i : Fin 46)
  (h : short l p H t i) : Direct H t:=by
 apply direct_included _ _ t _ (inside l p H t i h)
 intro x
 exact ⟨⟨if x.val < i.val then x.val else x.val+1,by split <;> omega⟩,rfl⟩
theorem count_split {d : Nat} (P : Fin d→ Prop) :
    ((List.finRange d).filter (fun i ↦ decide (¬P i))).length + count P=d:=by
  have e (xs : List (Fin d)) :
      (xs.filter (fun i ↦ decide (¬P i))).length +
        (xs.filter (fun i ↦ decide (P i))).length=xs.length:=by
    induction xs with
    | nil=>rfl
    | cons j xs ih =>
      by_cases b : P j <;> simp [b] at ih ⊢ <;> omega
  exact (e (List.finRange d)).trans List.length_finRange
theorem no_count {d : Nat} {P : Fin d→ Prop} (h : ¬∃ i,P i) : count P=0:=by
  have v (i : Fin d) : ¬P i:=fun e ↦ h ⟨i,e⟩
  simp [count,v]
theorem balance (l : c < 46) (p : 46 ≤ n) (H : Tape (n+1)) (t : Mark)
   (h : Direct H t) : n+1 + count (short l p H t) ≤ 46 + count (after H t):=by
 by_cases e : ∃ i,short l p H t i
 · obtain ⟨i,b⟩:=e
   let P:=short l p H t
   let bad:=(List.finRange 46).filter (fun k ↦ decide (¬P k))
   have a : n+1 ≤ (bad.map (index p)).length + count (after H t):=by
     apply count_lower
     intro j hj
     by_cases lt : j.val < 46
     · let k : Fin 46 := ⟨j.val,lt⟩
       have ok : P k:=by
         apply Classical.byContradiction
         intro no
         have mem : k ∈ bad:=List.mem_filter.mpr ⟨List.mem_finRange k,decide_eq_true no⟩
         exact hj (List.mem_map.mpr ⟨k,mem,rfl⟩)
       exact inside l p H t k ok
     exact outside l p H t i b j (by omega)
   rw [List.length_map] at a
   have u : bad.length + count (short l p H t)=46:=count_split P
   omega
 · rw [no_count e]
   exact many H t h
theorem at_tape (l : c < 46) (p : 46 ≤ n) (H : Tape (n+1)) (t : Mark) :
   (((n+1 : Nat) : Rat) - 46) * ind (Direct H t) +
     ratSum ((List.finRange 46).map fun i ↦ ind (short l p H t i)) ≤
     ratSum ((List.finRange (n+1)).map fun j ↦ ind (after H t j)):=by
 rw [sum_eq_count,sum_eq_count]
 by_cases h : Direct H t
 · have a:=Rat.natCast_le_natCast.mpr (balance l p H t h)
   rw [Rat.natCast_add,Rat.natCast_add 46,show ((46 : Nat) : Rat)=46 by rfl] at a
   rw [ind,if_pos h,Rat.mul_one]
   grind
 · have z : ¬ ∃ i,short l p H t i:=by
     rintro ⟨i,b⟩
     exact h (full_of_short l p H t i b)
   rw [no_count z,ind,if_neg h,Rat.mul_zero,Rat.zero_add]
   exact Rat.natCast_nonneg
def hit (a : Mean Mark) (q : Nat) (t : Mark) :=
 (a.iid q).prob (fun H ↦ Direct H t)
theorem at_target (a : Mean Mark) (l : c < 46) (p : 46 ≤ n) (t : Mark) :
  (((n+1 : Nat) : Rat) - 46) * hit a (n+1) t + 46 * hit a c t ≤
   ((n+1 : Nat) : Rat) * hit a n t:=by
 have v:=(a.iid (n+1)).mono (fun H ↦ at_tape l p H t)
 have one (j : Fin (n+1)) :
   (a.iid (n+1)).run (fun H ↦ ind (after H t j))=hit a n t :=
  omit_run a n j (fun H ↦ ind (Direct H t))
 have two (i : Fin 46) :
   (a.iid (n+1)).run (fun H ↦ ind (short l p H t i))=hit a c t:=by
  have w : c ≤ n:=by omega
  exact (omit_run a n (index p i) (fun H ↦ ind (Direct (front w H) t))).trans
   (front_run a w (fun H ↦ ind (Direct H t)))
 rw [Mean.add,Mean.scale,
  commute_sum (a.iid (n+1)) _ (fun H i ↦ ind (short l p H t i)),
  commute_sum (a.iid (n+1)) _ (fun H j ↦ ind (after H t j))] at v
 simp only [one,two,ratSum_map_const,List.length_finRange] at v
 exact v
theorem at_law (a : Mean Mark) (l : c < 46) (p : 46 ≤ n) :
  (((n+1 : Nat) : Rat) - 46) * direct a (n+1) + 46 * direct a c ≤
   ((n+1 : Nat) : Rat) * direct a n:=by
 have e:=a.mono (fun t ↦ at_target a l p t)
 rw [Mean.add,Mean.scale,Mean.scale,Mean.scale] at e
 exact e
def head (c : Nat) (a : Mean Mark) (q : Nat):=direct a (min c q)
def excess (c : Nat) (a : Mean Mark) (q : Nat):=direct a q - head c a q
theorem monotone (a : Mean Mark) {i j : Nat} (h : i ≤ j) :
    direct a i ≤ direct a j:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction n with
  | zero=>exact Rat.le_refl
  | succ n ih=>exact Rat.le_trans ih (direct_rising a _)
theorem nonneg (c : Nat) (a : Mean Mark) : Bernstein.Positive (excess c a):=by
 intro q
 have e:=monotone a (Nat.min_le_right c q)
 rw [excess,head]
 grind
theorem simple {x f g : Rat} (a : 0 ≤ x) (b : x ≤ 46) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (x-46)*f ≤ x*g:=by
  have h:=Rat.mul_le_mul_of_nonneg_right b hf
  have p:=Rat.mul_nonneg a hg
  grind
theorem subtract {x f g h : Rat} (a : (x-46)*g + 46*h ≤ x*f) :
    (x-46)*(g-h) ≤ x*(f-h):=by grind
theorem degree (l : c < 46) (a : Mean Mark) : Bernstein.Growth 46 (excess c a):=by
 intro q
 rw [show ((46 : Nat) : Rat)=46 by rfl]
 by_cases p : 46 ≤ q
 · have w : c ≤ q := by omega
   rw [excess,excess,head,head,Nat.min_eq_left w,Nat.min_eq_left (by omega : c ≤ q+1)]
   exact subtract (at_law a l p)
 have small:=Rat.natCast_le_natCast.mpr (show q+1 ≤ 46 by omega)
 exact simple Rat.natCast_nonneg small (nonneg c a _) (nonneg c a _)
theorem head_degree (c : Nat) (a : Mean Mark) : Bernstein.Growth c (head c a):=by
 intro q
 have x : (0 : Rat) ≤ (q+1 : Nat):=Rat.natCast_nonneg
 have y : (0 : Rat) ≤ c:=Rat.natCast_nonneg
 unfold head
 by_cases h : c ≤ q
 · rw [Nat.min_eq_left h,Nat.min_eq_left (by omega : c ≤ q+1)]
   have e:=Rat.mul_nonneg y (direct_nonneg a c)
   grind
 have b:=Rat.natCast_le_natCast.mpr (show q+1 ≤ c by omega)
 have z:=Rat.mul_le_mul_of_nonneg_right b (direct_nonneg a (min c (q+1)))
 have u:=Rat.mul_nonneg x (direct_nonneg a (min c q))
 grind
open A156.G2.Thinning A156.G2.Consumer A156.C4Gates
open A156.G2.ClipBridge A156.G2.ClipBridge.Pop A156.G2.ClipBridge.Pop.LiftMean
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipTail
theorem split_mean (g : Owner) (c q : Nat) :
   head c (canonical g) q=directCapMean c (canonical g) q:=by
 by_cases h : q ≤ c
 · rw [head,Nat.min_eq_right h]
   exact (cap_agrees h frozenBooks baseTarget (rep g)).symm
 have h' : c ≤ q := by omega
 rw [head,Nat.min_eq_left h',directCapMean_plateau c (canonical g) h']
 exact (cap_agrees (Nat.le_refl c) frozenBooks baseTarget (rep g)).symm
def cappedRow (g : Owner):=head 28 (canonical g)
def restRow (g : Owner):=excess 28 (canonical g)
theorem difference (g : Owner) (q : Nat) : restRow g q=excessAt g q:=by
 rw [restRow,excess,split_mean,excessAt]
def infl (d : Nat):=((B1.Y1 : Rat)/(B1.Y2 : Rat))^d
def billAt (s : Nat) (g : Owner) (f : Nat→ Rat) :=
 factor g * average s g.slot B1.N f
theorem separate (g : Owner) :
  cost B1.Y2 g=billAt B1.Y2 g (cappedRow g) + billAt B1.Y2 g (restRow g):=by
 let p:=chance B1.Y2 g.slot
 have e : (fun q ↦ (1 : Rat)*cappedRow g q + 1*restRow g q)=localMean g:=by
  funext q
  rw [cappedRow,restRow,excess,localMean]
  grind
 have eq:=Bernstein.affine p 1 1 (cappedRow g) (restRow g) B1.N
 rw [e,Rat.one_mul,Rat.one_mul] at eq
 rw [cost,billAt,billAt,bin_eq numeric.1 (fits2 g),bin_eq numeric.1 (fits2 g),
  bin_eq numeric.1 (fits2 g),← Rat.mul_add]
 exact congrArg _ eq
theorem cap_at_first (g : Owner) : billAt B1.Y1 g (cappedRow g)=exactMean B1.Y1 g:=by
 have a : cappedRow g=directCapMean 28 (canonical g):=funext (split_mean g 28)
 rw [billAt,a,grid_eq _ (Nat.le_refl _),cap_total,exactMean]
theorem tail_at_first (g : Owner) : billAt B1.Y1 g (restRow g)=exactTail B1.Y1 g:=by
 rw [billAt,grid_eq _ (Nat.le_refl _),exactTail]
 apply congrArg (factor g * ·)
 rw [funext (difference g)]
 exact reduction (n:=B1.N) (mass B1.Y1 g) (localMean g) (directCapMean 28 (canonical g))
   (by decide) (fun _ h ↦ cap_agrees h frozenBooks baseTarget (rep g))
   (fun _ h ↦ directCapMean_plateau 28 (canonical g) h)
theorem power_cancel (k : Nat) : 0 < infl k∧infl k * ratio^k=1:=by
 have a : 0 < (B1.Y1 : Rat)/(B1.Y2 : Rat):=by decide +kernel
 refine ⟨rat_pow_pos a k,?_⟩
 have b : ((B1.Y1 : Rat)/(B1.Y2 : Rat))*ratio=1:=by decide +kernel
 unfold infl
 induction k with
 | zero=>rw [Rat.pow_zero,Rat.pow_zero,Rat.one_mul]
 | succ k ih =>
  rw [Rat.pow_succ,Rat.pow_succ]
  have step (x y z w : Rat) : x*y*(z*w)=(x*z)*(y*w):=by grind
  rw [step,ih,b,Rat.one_mul]
theorem shift_bill (g : Owner) {f : Nat→ Rat} (nn : Bernstein.Positive f)
    {d : Nat} (h : Bernstein.Growth d f) :
    billAt B1.Y2 g f ≤ infl d * billAt B1.Y1 g f:=by
  have a:=Bernstein.transfer (window numeric.1 (fits2 g)) numeric.2.2.1 nn h B1.N
  rw [link] at a
  have b:=Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (power_cancel d).1)
  rw [← Rat.mul_assoc,(power_cancel d).2,Rat.one_mul] at b
  rw [billAt,billAt,bin_eq numeric.1 (fits2 g),bin_eq y1_pos (slot_small g),
    ← Rat.mul_assoc (infl d),Rat.mul_comm (infl d),Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left b (factor_nn g)
theorem paired (g : Owner) :
  cost B1.Y2 g ≤ infl 28 * exactMean B1.Y1 g + infl 46 * exactTail B1.Y1 g:=by
 rw [separate,← cap_at_first,← tail_at_first]
 exact rat_add_le_add (shift_bill g (fun _ ↦ direct_nonneg (canonical g) _)
  (head_degree 28 (canonical g))) (shift_bill g (nonneg 28 (canonical g))
  (degree (by decide) _))
theorem both_rows : second ≤ infl 28 * full (exactMean B1.Y1) +
  infl 46 * full (exactTail B1.Y1):=by
 rw [SharedRows.Variable.full_scale,SharedRows.Variable.full_scale,
  ← Weights.full_add]
 exact full_mono paired
theorem total_bound {a b : Rat} (m : Grid exactMean a) (t : Grid exactTail b) :
    second ≤ infl 28 * a + infl 46 * b :=
  Rat.le_trans both_rows (rat_add_le_add
    (Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt (power_cancel 28).1))
    (Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt (power_cancel 46).1)))
def ceiling : Rat:=869/1000
theorem precise : infl 28 * Frozen.capMean + infl 46 * Frozen.loss < ceiling ∧
  ceiling < 870/1000:=by decide +kernel
theorem result (m : Grid exactMean Frozen.capMean) (t : Grid exactTail Frozen.loss) :
  LiftMean.Direct B1.Y1 base∧LiftMean.Direct B1.Y2 ceiling :=
 pair (pair_grid m t) (Rat.le_trans (total_bound m t) (Rat.le_of_lt precise.1))
namespace Boundary
open A156.G2.ClipBridge.Pop.Weights
open A156.G2.ClipBridge.Pop.SharedRows
open A156.G2.ClipBridge.Pop.SharedRows.Variable
theorem adjacent (g : Owner) {q : Nat} (lo : 46 ≤ q) :
    (((q+1 : Nat) : Rat) - 46) * (localMean g (q+1)-localMean g 28) ≤
      ((q+1 : Nat) : Rat) * (localMean g q-localMean g 28):=by
  have h:=degree (by decide : 28 < 46) (canonical g) q
  rw [excess,excess,head,head,Nat.min_eq_left (by omega : 28 ≤ q+1),
    Nat.min_eq_left (by omega : 28 ≤ q)] at h
  exact h
def term (g : Owner):=ShortTail.diff B1.Y1 g
def more (g : Owner) (k : Nat):=spanSum (term g) (k+1) (B1.N+1)
theorem term_nn (g : Owner) {q : Nat} (lo : 46 ≤ q) : 0 ≤ term g q :=
  Rat.mul_nonneg (nn_mass g q) (Beyond.excess_nn g (by omega))
theorem step (g : Owner) {q : Nat} (lo : 46 ≤ q) (hi : q ≤ B1.N) :
    (denom g q : Rat)*term g (q+1) ≤ (numer g q : Rat)*term g q:=by
  have b:=pmf_balance B1.N g.slot B1.Y1 q y1_pos (slot_small g) hi
  rw [Rat.mul_assoc] at b
  have h:=adjacent g lo
  rw [← show ((46 : Nat) : Rat)=46 by rfl,← cast_diff (by omega : 46 ≤ q+1)] at h
  rw [denom,numer,Rat.natCast_mul,Rat.natCast_mul]
  exact Variable.link (nn_mass g (q+1)) Rat.natCast_nonneg h b
theorem geometric (g : Owner) {q : Nat} (lo : 112 ≤ q) (hi : q ≤ B1.N) :
    ((1 : Rat)+1)*term g (q+1) ≤ 1*term g q:=by
  have gap : (1+1)*B1.N*g.slot ≤ 1*(112+1-46)*(B1.Y1-g.slot):=by
    cases g <;> decide +kernel
  have hw : g.slot < B1.Y1:=by cases g <;> decide
  have ha : (0 : Rat) < ((q+1-46 : Nat) : Rat):=Rat.natCast_pos.mpr (by omega)
  have hc : (0 : Rat) < ((B1.Y1-g.slot : Nat) : Rat):=Rat.natCast_pos.mpr (by omega)
  have b:=pmf_balance B1.N g.slot B1.Y1 q y1_pos (slot_small g) hi
  rw [Rat.mul_assoc] at b
  have h:=adjacent g (by omega : 46 ≤ q)
  rw [← show ((46 : Nat) : Rat)=46 by rfl,← cast_diff (by omega : 46 ≤ q+1)] at h
  exact contract (nn_mass g q) (nn_mass g (q+1)) (Beyond.excess_nn g (by omega))
    Rat.natCast_nonneg ha hc h b (gap_rat lo (Nat.le_refl _) gap)
theorem terminal (g : Owner) : more g 112 ≤ term g 112:=by
 have top : 112 ≤ B1.N:=by decide
 let n:=B1.N+1-(112+1)
 have t : 112+n=B1.N:=by unfold n; omega
 have a:=ShortTail.running (term g) 1 112 n (fun q l u ↦ geometric g l (by omega))
 rw [Rat.one_mul,Rat.one_mul] at a
 exact Rat.le_trans (below_sum (term_nn g (by omega : 46 ≤ 112+n))) a
theorem collapse (g : Owner) {q n : Nat} (lo : 46 ≤ q) (last : q+n=112) :
    ((weight g q 1 n).2 : Rat) * more g q ≤
      ((weight g q 1 n).1 : Rat) * term g q:=by
  have top : 112 ≤ B1.N:=by decide
  induction n generalizing q with
  | zero =>
    have h : q=112:=by omega
    subst q
    change (1 : Rat)*more g 112 ≤ 1*term g 112
    rw [Rat.one_mul,Rat.one_mul]
    exact terminal g
  | succ n ih =>
    have rest:=ih (q:=q+1) (by omega) (by omega)
    have next:=step g lo (by omega)
    have eq : more g q=term g (q+1) + more g (q+1):=by
      unfold more
      rw [span_add (Nat.le_succ (q+1)) (by omega : q+1+1 ≤ B1.N+1),single]
    rw [weight,back_formula,eq]
    simp only [Rat.natCast_mul,Rat.natCast_add]
    exact prepend Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg next rest
theorem unpaid (g : Owner) {k d r : Nat} (lo : 46 ≤ k) (hi : k ≤ 112) (h : Enough g k d r) :
    (d : Rat)*more g k ≤ (r : Rat)*term g k:=by
  have w:=Rat.natCast_le_natCast.mpr (show d*(weight g k 1 (112-k)).1 ≤
      r*(weight g k 1 (112-k)).2 from h)
  rw [Rat.natCast_mul,Rat.natCast_mul] at w
  exact rescale (Rat.natCast_pos.mpr (weight_pos g 1 _ lo)) Rat.natCast_nonneg
    (term_nn g lo) (collapse g (n:=112-k) lo (by omega)) w
def line (g : Owner) (k d r : Nat) :=
 d * dot (coeff g) (excesses g) 29 (k+1-29) + r * (coeff g k * excesses g k)
def rows (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) (g : Owner) :=
 line g (k g) d (r g)
def totalInt (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 census (Weights.weighted (rows k d r))
def EnoughBudget (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :=
 (totalInt k d r : Int) ≤ ((d : Rat)*Frozen.loss / ownerUnit).floor
theorem boundary_term (g : Owner) {k : Nat} (lo : 46 ≤ k) (hi : k ≤ 112) :
    term g k ≤ ((coeff g k * excesses g k : Nat) : Rat)*plainUnit:=by
  have top : 112 ≤ B1.N:=by decide
  rw [← mul_value]
  apply product (mass_le g k (by omega)) (Beyond.excess_nn g (by omega)) (rate_nn g k)
  rw [excesses_eq]
  exact excess_rows g k (by omega) (by omega)
theorem line_bound (g : Owner) {k d r : Nat} (lo : 46 ≤ k) (hi : k ≤ 112)
    (h : Enough g k d r) :
    (d : Rat)*exactTail B1.Y1 g ≤ factor g * ((line g k d r : Rat) * plainUnit):=by
  have top : 112 ≤ B1.N:=by decide
  have p : ShortTail.explicitSum B1.Y1 g k ≤
      (dot (coeff g) (excesses g) 29 (k+1-29) : Rat)*plainUnit :=
    (dot_eq (coeff g) (excesses g) 29 (k+1-29)) ▸ higher g (by omega : k ≤ 127)
  have u:=Rat.le_trans (unpaid g lo hi h)
    (Rat.mul_le_mul_of_nonneg_left (boundary_term g lo hi) Rat.natCast_nonneg)
  change (d : Rat)*(factor g * spanSum (term g) 29 (B1.N+1)) ≤ _
  rw [span_add (by omega : 29 ≤ k+1) (by omega : k+1 ≤ B1.N+1),
    ← Rat.mul_assoc,Rat.mul_comm (d : Rat),Rat.mul_assoc,Rat.mul_add,line,Rat.natCast_add,
    Rat.natCast_mul d,Rat.natCast_mul r,Rat.add_mul,Rat.mul_assoc (d : Rat) _ plainUnit,
    Rat.mul_assoc (r : Rat) _ plainUnit]
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add (Rat.mul_le_mul_of_nonneg_left p Rat.natCast_nonneg) u) (factor_nn g)
theorem grid {k r : Owner→ Nat} {d : Nat} (v : Variable.Valid k d r)
    (h : EnoughBudget k d r) : Grid exactTail Frozen.loss:=by
  have hp : 0 < ownerUnit:=by decide +kernel
  rw [EnoughBudget,Rat.le_floor_iff,Rat.intCast_natCast] at h
  have a:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),totalInt,← census_eq] at a
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr v.1)
  rw [full_scale]
  apply Rat.le_trans _ a
  apply full_mono
  intro g
  obtain ⟨lo,hi,t⟩:=v.2 g
  rw [← weighted_eq]
  exact line_bound g lo hi t
theorem smaller (g : Owner) (k : Nat) : excesses g k ≤ means g k:=by
 rw [excesses_eq,means_eq]
 apply Least.least
 have base : 0 ≤ localMean g 28:=direct_nonneg (canonical g) _
 have v:=(round_interval (direct_nonneg (canonical g) k)).1
 apply Rat.le_trans _ v
 exact show localMean g k - localMean g 28 ≤ localMean g k by grind
theorem total_le (k : Owner→ Nat) (d : Nat) (r : Owner→ Nat) :
  totalInt k d r ≤ expense k d r:=by
 apply Least.weight
 intro g
 exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (smaller g (k g)))) _
theorem from_prior {k r : Owner→ Nat} {d : Nat} (h : Paid k d r) : EnoughBudget k d r :=
  Int.le_trans (Int.ofNat_le.mpr (total_le k d r)) h
def FitsRows (limit : Owner→ Nat) :=
 ∃ k r : Owner→ Nat,Variable.Valid k common r∧(∀ g,k g ≤ limit g) ∧
  EnoughBudget k common r
theorem previous {limit : Owner→ Nat} (l : ∀ g,46 ≤ limit g) (h : Best limit) :
    FitsRows limit:=by
  obtain ⟨k,r,v,b,w⟩:=(best_iff limit l).mp h
  exact ⟨k,r,v,b,from_prior w⟩
theorem just46 (h : EnoughBudget at46 common from46) : FitsRows at46 :=
 ⟨at46,from46,valid46,fun _ ↦ Nat.le_refl _,h⟩
theorem tail_grid {limit : Owner→ Nat} (h : FitsRows limit) :
    Grid exactTail Frozen.loss:=by
  obtain ⟨_,_,v,_,p⟩:=h
  exact grid v p
theorem two {limit : Owner→ Nat} (m : meanTotal means ≤ meanAllowance) (h : FitsRows limit) :
    LiftMean.Direct B1.Y1 base∧LiftMean.Direct B1.Y2 ceiling:=by
  rw [means_eq] at m
  exact result (mean_grid _ Weights.mean_rows m) (tail_grid h)
theorem full_clip {limit : Owner→ Nat} (l : Low) (h : FitsRows limit) :
    DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss ∧
      LiftMean.Direct B1.Y1 base∧LiftMean.Direct B1.Y2 ceiling :=
  ⟨clip_from_grid ⟨(low l).1,(low l).2,tail_grid h⟩,two l.1 h⟩
end Boundary
end A156.Deletion.Excess
end
end

