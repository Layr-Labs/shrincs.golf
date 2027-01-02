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
  0x0, 0x19fb3a10ae900, 0x757afa0a4ce83, 0xeea98afdb20b2,
  0x16b05661ce514e, 0x1d99cfc4b08059, 0x23161aad4f672b, 0x26f0485d745275,
  0x2a1e77ea601158, 0x2db911b722dc7d, 0x31986210696abd, 0x35a9cdfe5c3fad,
  0x3a5879df31d7bc, 0x3f4a676989b544, 0x4494fb4b4669cf, 0x4a936db1ed94a6,
  0x50e97789c94f4a, 0x57cc90a9655d34, 0x5f780c1356eebd, 0x679bd1d31410e0,
  0x708d75aa5767a5, 0x7a6440a04b3052, 0x84de938c07ca3a, 0x9077a354743ce8,
  0x9d1d2ed560b248, 0xaa9f335c9eef38, 0xb9a5c4b498c9af, 0xc9ed8924f38d19,
  0xdb5c78cd00ef30, 0xee124ba9512009, 0x102328f43723d56, 0x117e4c0387f88d2,
  0x12f545a92d94835, 0x148b0e0a88cdfbd, 0x1642dd85413ad59, 0x18202be7fa9ed97,
  0x1a26af11c1e1be9, 0x1c5a58fba3e2d2f, 0x1ebf55319aaf75a, 0x215a05c18a825e8,
  0x242effa8658034f, 0x274306c6ba670cb, 0x2a9b0966ef45ebd, 0x2e3c1b603681ffd,
  0x322b70e1eb4aef6, 0x366e58f3750c078, 0x3b0a37b519ba5b0, 0x4004806e47c59ac,
  0x4562af75dcd96f3, 0x4b2a4400c9a444d, 0x5160b9e32fb7e1a, 0x580b834fb895b4f,
  0x5f3002a06f5a1bb, 0x66d38433dc78639, 0x6efb386887b94f2, 0x77ac2dc05b35f68,
  0x80eb4b34ad3bfaa, 0x8abd4ac2f9a03ab, 0x9526b4398f8ff43, 0xa02bd84ab1cb9dc,
  0xabd0cbebde8ff11, 0xb81964062c43c0f, 0xc509317be215947, 0xd2a37d86b1a25e0,
  0xe0eb467139ee4b1]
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
  0x70ad6ae686cb8, 0xf610ff5e9b8fd2, 0x1ba889a3adcf429, 0x2470feea87985ab,
  0x29d255bb6905bef, 0x2d3629bf20d3b8a, 0x30a41d9e669ffec, 0x34acc5c247a2fd5,
  0x38e213166a23f9c, 0x3d33f14ccaa29f2, 0x425adbf5c31edb2, 0x47940ac8cc14e0c,
  0x4d35e46ab1281b7, 0x5399e6863462a08, 0x5a1584637268e79, 0x616be006df45adb,
  0x6958fc48f5d04da, 0x7164a2f1ac6237d, 0x798cc2f1c5d4fab, 0x81cf7ab462e76a7,
  0x8a2b19d597746fa, 0x929e23068053d45, 0x9b274e0d69d7893, 0xa3c589d04eb7290,
  0xac77fe58299a487, 0xb53e0ebc30c0bce, 0xbe175ae50b3c877, 0xc703c1195175b6c,
  0xd0035f462767079, 0xd91693f86723841, 0xe23dfefc97d57ce, 0xeb7a819dc3dfd10,
  0xf4cd3e7d1cd486d, 0xfe3798fe33b170d, 0x107bb344556cf239, 0x11159f1c75e0fc06,
  0x11b15ef6bcb57280, 0x124f18543a49a03f, 0x12eef42d8ca695ab, 0x13911ec1ac75f228,
  0x1435c75ef28b1eb5, 0x14dd2026c5dc5f9b, 0x15875dcc6e3d174e, 0x1634b74f924330c1,
  0x16e565b2ee90cf67, 0x1799a3afda59bc20, 0x1851ad673087a5c5, 0x190dc010367b84ea,
  0x19ce19a6193abe79, 0x1a92f8949803a7da, 0x1b5c9b646ff7cacd, 0x1c2b406817ec40ed,
  0x1cff256955ab2a98, 0x1dd887582f2d7192, 0x1eb7a1fbb2b9675d, 0x1f9cafa5088795a2,
  0x2087e8e537b7a85e, 0x21798445ff1e0e52, 0x2271b60618e7e164, 0x2370afd9365b9e9a,
  0x2476a0abf7357dc9, 0x2583b46c165ea9a3, 0x269813d4fc1d8e3d, 0x27b3e440dc6ed700,
  0x28d7477e7f0c08b6]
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
  0x96444b4dabe0ca9, 0xb81a37e14d45806, 0xc7bde8988c15719, 0xd745db123ffd6cb,
  0xe6b10c6f9863819, 0xf8fa6b485c52ad6, 0x10c5a164109fcff7, 0x11f96d116f46a618,
  0x132af6aabb4d2796, 0x145a2d40d44e8a84, 0x158701e653f4bbd3, 0x16b167939af912c7,
  0x17d953107f14ab76, 0x18febae3f50b1249, 0x1a219749df2f4b19, 0x1b41e22ef4d64e21,
  0x1c5f9732859a56d5, 0x1d7ab3adae873e86, 0x1e9336bf70cb0338, 0x1fa9215cfa325f7b,
  0x20bc766557e6553d, 0x21cd3ab7bb7ea90d, 0x22db754b7136fa66, 0x23e72f48a35d5756,
  0x24f074210a3ce360, 0x25f751a7b014864e, 0x26fbd826fd4ebfe8, 0x27fe1a74516259b4,
  0x28fe2e007fbf440b, 0x29fc2ae49d357c30, 0x2af82beaa0b127fb, 0x2bf24e91715abd01,
  0x2ceab30c1398b4cb, 0x2de17c3bbda02eda, 0x2ed6cfa4b2ca98f0, 0x2fcad55dda70a243,
  0x30bdb7fb1b4f1f6e, 0x31afa4729740f8ed, 0x32a0c9fcf4378f16, 0x339159f0eeb39fa5,
  0x3481879a7f81724b, 0x3571880dea1bb29c, 0x366191f712d96f0b, 0x3751dd6583f53d15,
  0x3842a3958e9bd705, 0x39341eb6f99b31f4, 0x3a2689b1b217c463, 0x3b1a1fe8f3f77a17,
  0x3c0f1cfd5f96056b, 0x3d05bc8e70f3eee4, 0x3dfe39fbca08fcd4, 0x3ef8d026be53c307,
  0x3ff5b934894bb984, 0x40f52e519420f6ef, 0x41f7677629538982, 0x42fc9b2cee422ca8,
  0x4404fe5b73f917f1, 0x4510c40d296099ea, 0x46201d40f1891a0a, 0x473338b9994e1b2b,
  0x484a42d15ff92747, 0x49656550bf0378eb, 0x4a84c74895a31c0d, 0x4ba88cefd5859188,
  0x4cd0d784c7045495]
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
  0x2281ce16c8319950, 0x242d7ab899ca4254, 0x25d2560290bde95a, 0x27707ab7475cb2d8,
  0x290803d8b2e929c0, 0x2a990c97d6763b74, 0x2c23b045bfb5f508, 0x2da80a45b88a6486,
  0x2f26360100a68a2b, 0x309e4edc97db0030, 0x32107031b2018311, 0x337cb54964271893,
  0x34e3395c00735f1d, 0x364417947237ead7, 0x379f6b17c2c21a17, 0x38f54f10c5da3678,
  0x3a45debfc513b56b, 0x3b91358ddd1ccf0e, 0x3cd76f23a14fadc6, 0x3e18a78280935f86,
  0x3f54fb2053628154, 0x408c87046d858a72, 0x41bf68e586707c90, 0x42edbf47c8d07a46,
  0x4417a99a5c235ad7, 0x453d4853c197f6fc, 0x465ebd0c6750c2b0, 0x477c2a96e1d21fe1,
  0x4895b5154a4e2ddb, 0x49ab820b510c97ee, 0x4abdb86ca4d4e865, 0x4bcc80a76288ae3c,
  0x4cd804aa52916ced, 0x4de06fe6cc0be7c0, 0x4ee5ef4e275bdf3c, 0x4fe8b14abacb4348,
  0x50e8e5b46bcd8601, 0x51e6bdc0ee468147, 0x52e26befd8aab818, 0x53dc23f2bfdd2b9c,
  0x54d41a9198470e98, 0x55ca858ba2c0de5d, 0x56bf9b7533834495, 0x57b39392a77f0d44,
  0x58a6a5b0e139ddd7, 0x599909fba9b0c7e7, 0x5a8af8d253dd310f, 0x5b7caa9b02615437,
  0x5c6e5794eeaf3ce6, 0x5d6037aa0fc83fde, 0x5e5282407c951c16, 0x5f456e0be2e9ec14,
  0x603930df68a69d15, 0x612dff8048260f02, 0x62240d79746be6b4, 0x631b8cf08c5323a5,
  0x6414ae7c5e7c36f8, 0x650fa0fd39f5e7e6, 0x660c917741ac987c, 0x670baaeef2a1db1d,
  0x680d164806db97b4, 0x6910fa26d8ed8d96, 0x6a177ad466079230, 0x6b20ba25069ac3ca,
  0x6c2cd761effac651]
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
  0x0, 0xcfd9d0857480, 0x27c33c22d90d4, 0x474ffaf62a6c3,
  0x65f1328cdd49c, 0x805ec397d3cfd, 0x95020a454a499, 0xa36603e0a63b7,
  0xb13012600218c, 0xc01e2bb33cdc5, 0xcfb69d3e51762, 0xe1ae02a787d10,
  0xf4590c7508107, 0x108e0e2f7775a6, 0x11f58776198fdf, 0x136b126a5244cf,
  0x151a521ac61b06, 0x16dbecabfce71e, 0x18c780bef3d1eb, 0x1ae3eaf231a1cb,
  0x1d16599c9f7e50, 0x1f9cbb313d5b08, 0x2240d512cceab4, 0x2524a7f181d6bb,
  0x28503d93385d69, 0x2b9e3e290321b1, 0x2f0edc0aefd9e2, 0x32a251b3ef9b9b,
  0x3658e356abf626, 0x3a32e08752546c, 0x3e30a5f8d8f344, 0x42529f4c11cd06,
  0x469948eeb64b2d, 0x4b053208726349, 0x4f96fe73d6f717, 0x544f68c101cc1b,
  0x592f443fb5162f, 0x5e377f0e89390f, 0x6369242cd8de54, 0x68c55d8d018fc9,
  0x6e4d7624917587, 0x7402dbf7fd6317, 0x79e7221f80c389, 0x7ffc02c2d2ed1f,
  0x864361096aaab4, 0x8cbf4afd1914d8, 0x9371fb5cd7dfeb, 0x9a5ddb5dbcc8d3,
  0xa18584581b82af, 0xa8ebc15ef9319a, 0xb09390c00fd7c1, 0xb880256abce342,
  0xc0b4e83c540820, 0xc93579306e8744, 0xd205b073eebacd, 0xdb299f59900450,
  0xe4a5912efbd900, 0xee7e0bf17d73c0, 0xf8b7d0e18e81cf, 0x10357dcf497c373,
  0x10e63692460f128, 0x119dfea9bcb1c4d, 0x125d312c0901886, 0x13242cf19e023c6,
  0x13f354913d4e3ff]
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
  0x70ad6ae686cb8, 0x7dd9a25b778d00, 0xd22fcdc6395f01, 0x1092645fa400dee,
  0x12851a46cdb46e7, 0x13ecff3af857898, 0x1596cdb10f89055, 0x1750c3990723d48,
  0x191556164ea9e24, 0x1b3387d18fda19d, 0x1d5a38879bc4f71, 0x1fa215733262aef,
  0x22458f73c3e7859, 0x24f3b6f612e2680, 0x27e456ff4510565, 0x2b2dd7b0c94e94a,
  0x2e84c3e3971d07f, 0x31e8ac6f01020c6, 0x35592518b07d44a, 0x38d5c48ab1313c7,
  0x3c5e244b0e9f3d3, 0x3ff1e0b50d1a288, 0x439098f402d2e1b, 0x4739eeffd22314f,
  0x4aed879b02907be, 0x4eab0a52727732f, 0x5272217e97e7383, 0x56427a46440fbe7,
  0x5a1bc4a2d998f5b, 0x5dfdb365e38f0ab, 0x61e7fc3ff802e00, 0x65da57c8cf48b7d,
  0x69d4818876c3ecb, 0x6dd6380184795b2, 0x71df3cbc2f2fdcf, 0x75ef54522db62bf,
  0x7a06467b3ef6149, 0x7e23de1a3bcc0b6, 0x8247e94a9325844, 0x8672396e10ad22b,
  0x8aa2a33ace46f6c, 0x8ed8fec930cd539, 0x931527a1d0dd0c4, 0x9756fccb310a9ef,
  0x9b9e60d7238d932, 0x9feb39efc248942, 0xa43d71e3dd10195, 0xa894f632c32b523,
  0xacf1b8174e401eb, 0xb153ac921627d8d, 0xb5bacc72b68c5cc, 0xba271460109ffbd,
  0xbe9884df74c4de6, 0xc30f225aa185ee7, 0xc78af52486da054, 0xcc0c097cbe4728e,
  0xd0926f91aa1cbf6, 0xd51e3b812f9e783, 0xd9af8558019c1db, 0xde46690f7292971,
  0xe2e30689c70e3f2, 0xe785818d029ca82, 0xec2e01bc2b2a658, 0xf0dcb28f002f140,
  0xf591c348248553d]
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
  0x96444b4dabe0ca9, 0xa03fda9f2a778d5, 0xaa34c1d4ca23b69, 0xb422c0839f5589e,
  0xbe09993fc1dc40b, 0xc7e9118345f9ace, 0xd1c0f195f1364cc, 0xdb910475a5bab17,
  0xe55917bf8735471, 0xef18fb99e292add, 0xf8d0829ee65252f, 0x1027f81c83c490d6,
  0x10c25d05b97698b4, 0x115c347d848e19e3, 0x11f57c3e5efb1990, 0x128e32244550071d,
  0x1326542bc85f81c1, 0x13bde07133a09222, 0x1454d52fc922eb3e, 0x14eb30c113b45600,
  0x1580f19c4fad3a11, 0x16161655eaad67d3, 0x16aa9d9f1a64d5ea, 0x173e86458a56c4fb,
  0x17d1cf3320596291, 0x1864776dd76925fb, 0x18f67e17b03e3ac4, 0x1987e26eb6ebbf8f,
  0x1a18a3cd1cacbbb2, 0x1aa8c1a964e1ad79, 0x1b383b96a423a18e, 0x1bc71144d036fdf5,
  0x1c5542811f90a060, 0x1ce2cf36770ba51d, 0x1d6fb76de45d1cd6, 0x1dfbfb4f23c51750,
  0x1e879b212f71a451, 0x1f12974ad700a8cc, 0x1f9cf0535d88871c, 0x2026a6e31c8d7b56,
  0x20afbbc42a4a0bb0, 0x21382fe301b3e110, 0x21c0044f2aab9bcd, 0x22473a3be0cd9a6a,
  0x22cdd300b7630038, 0x2353d01a38fd6d75, 0x23d9332a81549e56, 0x245dfdf9d00b5fb6,
  0x24e232771310cd34, 0x2565d2b86763746d, 0x25e8e0fb8f0d9b9d, 0x266b5fa65b446186,
  0x26ed514709a693a0, 0x276eb89493abcb49, 0x27ef986eef68815d, 0x286ff3df40e0315b,
  0x28efce17fb333c1c, 0x296f2a74f10ae210, 0x29ee0c7b53ba4b41, 0x2a6c77d9a0a0101d,
  0x2aea70677c67f9d8, 0x2b67fa257be0a80b, 0x2be5193cda2c5f1b, 0x2c61d1ff1c276759,
  0x2cde28e5a0f10769]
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
  0x2281ce16c8319950, 0x2357a467b0fdedd2, 0x242bc662a32101d5, 0x24fe375ff1e4d9e7,
  0x25cefabbe642a0fe, 0x269e13d63c799859, 0x276b8611a6cdca62, 0x283754d35544235e,
  0x29018382829a0f38, 0x29ca15880705a0d1, 0x2a910e4df1842330, 0x2b56713f28a2f7f2,
  0x2c1a41c713c4ab94, 0x2cdc83514decbb84, 0x2d9d39496319f0e8, 0x2e5c671a992b709a,
  0x2f1a102fc5397d9e, 0x2fd637f32e31f988, 0x3090e1ce7d6b4e78, 0x314a112abdbfd599,
  0x3201c97069a10770, 0x32b80e07886db85e, 0x336ce257db321b12, 0x342049c918d3e506,
  0x34d247c339894df6, 0x3582dfaed157312e, 0x363214f57931b8b4, 0x36dfeb02463bfd7d,
  0x378c65424e862adb, 0x383787253a8f25d1, 0x38e1541de2b69c87, 0x3989cfa2f7b6cd6d,
  0x3a30fd2fb52a555a, 0x3ad6e0449d11eb5c, 0x3b7b7c683b401ce2, 0x3c1ed527ef85d268,
  0x3cc0ee18bd7194dc, 0x3d61cad8206d219f, 0x3e016f0ce300bebc, 0x3e9fde67f801d741,
  0x3f3d1ca554729317, 0x3fd92d8cc8da3ea4, 0x407414f2d8e24c8a, 0x410dd6b990096470,
  0x41a676d152452b98, 0x423df939a7741bc1, 0x42d46202008ab0a5, 0x4369b54a75725232,
  0x43fdf7447a9c87c3, 0x44912c338d5a0f0c, 0x4523586dd61347e0, 0x45b4805cbf8de65c,
  0x4644a87d827ae9e0, 0x46d3d561a497543c, 0x47620baf6ab9ef57, 0x47ef50223d387e88,
  0x487ba78afe1eec5c, 0x490716d050c346f3, 0x4991a2eed251979c, 0x4a1b50f942fac259,
  0x4aa426189f818d7b, 0x4b2c278c2af0a801, 0x4bb35aa96853ef8b, 0x4c39c4dc045e46b1,
  0x4cbf6ba5aef3f638]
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
  0x0, 0x67ece842ba40, 0xf230dd8d92cf, 0x17f5ea4c81c41,
  0x1fd6f73e9ab31, 0x2635d2ef6c5be, 0x2adfa521a75ca, 0x2e7c511837bd3,
  0x323fcb0104a5d, 0x36991eb7e9755, 0x3b1da07bcd1eb, 0x40108ae159f1c,
  0x458115ec2974a, 0x4b279004a4a72, 0x51a5560fb79e1, 0x587321c0ed620,
  0x5fd458de6429e, 0x6803114f7eed2, 0x7085b9144d075, 0x7a388abd87cd1,
  0x8474ce221987f, 0x8f85cd6b8687a, 0x9bd0e35d67677, 0xa89e91b47169e,
  0xb5ef334396076, 0xc3c31f2cd970a, 0xd21aa91f900b3, 0xe0f6219ae42eb,
  0xf055d634de0a5, 0x1003a11e623dae, 0x110a31d5aa49e0, 0x121913f475b4ed,
  0x13304bcc55471e, 0x144fdd9b21b53f, 0x1577cd915afeb0, 0x16a81fd8e21c17,
  0x17e0d89c0e7c74, 0x1921fc0d20852b, 0x1a6b8e6e1200a3, 0x1bbd9418c51e8a,
  0x1d1811879260a2, 0x1e7b0b5e35881d, 0x1fe68673195165, 0x215a87d9018773,
  0x22d714e912b4b1, 0x245c334d3675a7, 0x25e9e90adb31fb, 0x27803c8e0dc235,
  0x291f34b4eb4d00, 0x2ac6d8db696c96, 0x2c7730e77275b3, 0x2e3045555383da,
  0x2ff21f4479bbf0, 0x31bcc8847c057a, 0x33904ba26e4cc7, 0x356cb3f67b3484,
  0x37520db1c0f41c, 0x394065ec6df999, 0x3b37cab419c186, 0x3d384b1a5635ae,
  0x3f41f74375c47d, 0x4154e075824602, 0x4371192760a986, 0x4596b5101d4ecc,
  0x47c5c9365cd8dc]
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
  0x70ad6ae686cb8, 0x41bdf3d9e58b96, 0x680375749babc9, 0x7edabd3b9b5042,
  0x8a5ac121668813, 0x95fe2d821ac964, 0xa1c476aece757f, 0xae05199641aade,
  0xbc8d2923410da9, 0xcb40da343e5cab, 0xdadf5bb4f58226, 0xed042805994229,
  0xff5f8f259ac971, 0x11346f147905778, 0x129ee563f12d4fc, 0x140da11e44b928b,
  0x158091617b57af7, 0x16f7a581f52984d, 0x1872cd09d1371ac, 0x19f1f7b857a264f,
  0x1b75158167c9e40, 0x1cfc168cea9217b, 0x1e86eb3649096fa, 0x2015840be799844,
  0x21a7d1cea5f6aec, 0x233dc57163fd1da, 0x24d750188ba83ac, 0x26746319a04eb7a,
  0x2814effad34ad79, 0x29b8e8729e33aa4, 0x2b603e6762c8d5b, 0x2d0ae3ef10af5ea,
  0x2eb8cb4ed11a90a, 0x3069e6fab878c53, 0x321e29957e38570, 0x33d585f03ab58f9,
  0x358fef0a2b5eda4, 0x374d58107d19007, 0x390db45e1ce9ac9, 0x3ad0f77b8eeaf21,
  0x3c97151ecb871e2, 0x3e60012b22f8aad, 0x402bafb12706cb7, 0x41fa14ee9af3bc5,
  0x43cb254e698ec37, 0x459ed568a158a67, 0x47751a0276a64a8, 0x494de80e4baa391,
  0x4b2934abbe4ae2f, 0x4d06f527bba8b8d, 0x4ee71efc993483d, 0x50c9a7d23333ddb,
  0x52ae857e108f387, 0x5495ae038bc2935, 0x567f179400c7c8e, 0x586ab88effcf4d7,
  0x5a588782849a413, 0x5c487b2b3246e3b, 0x5e3a8a74935ec0e, 0x602eac795df4593,
  0x6224d883bb9c902, 0x641d060d950ed43, 0x66172cc0e135bb4, 0x68134477f778b32,
  0x6a11453de5066be]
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
  0x96444b4dabe0ca9, 0x9b4212f66b2c2bf, 0xa03e309832bce6f, 0xa5389c25a521040,
  0xaa314dc1551c7af, 0xaf283dbcfd71d01, 0xb41d6498bb99b2e, 0xb910bb024d5f28a,
  0xbe0239d4515e0e1, 0xc2f1da158a68fd7, 0xc7df94f825e1f60, 0xcccb63d9051694f,
  0xd1b5403f09b5536, 0xd69d23da6575213, 0xdb830883ed0be6c, 0xe066e83c6e9309c,
  0xe548bd2c0b7b088, 0xea2881a19630af5, 0xef063011f3975ce, 0xf3e1c317807c462,
  0xf8bb35717b26be3, 0xfd92820371293ab, 0x10267a3d4b196286, 0x1073a960fc3bab43,
  0x10c0b5401e28074d, 0x110d9d91a7c956a7, 0x115a620eab9781e3, 0x11a7027250383cc6,
  0x11f37e79c97167cb, 0x123fd5e4516e8be3, 0x128c0873225ac714, 0x12d815e970505a3f,
  0x1323fe0c639ee0a2, 0x136fc0a3136910d4, 0x13bb5d76809abd8f, 0x1406d4519137a26c,
  0x145225010c035e39, 0x149d4f539482d21d, 0x14e85319a756f21e, 0x1533302596f0e94a,
  0x157de64b889f4a04, 0x15c8756171f3d953, 0x1612dd3f16815b9c, 0x165d1dbe05f0a106,
  0x16a736b99a6be8de, 0x16f1280ef75f8d20, 0x173af19d088ec273, 0x17849344817b14e1,
  0x17ce0ce7dd1d2712, 0x18175e6b5ded1874, 0x186087b50e38d69f, 0x18a988acc0c67fcc,
  0x18f2613c11c0dec9, 0x193b114e67ebed38, 0x198398d0f61f2e7c, 0x19cbf7b2bd039ce7,
  0x1a142de48d12cb77, 0x1a5c3b5908d4c895, 0x1aa42004a75a39f3, 0x1aebdbddb6f016ef,
  0x1b336edc600a5589, 0x1b7ad8faa862ce3e, 0x1bc21a3476498cc4, 0x1c0932879423b6cc,
  0x1c5021f3b41626af]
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
  0x2281ce16c8319950, 0x22ecb93f3c97c391, 0x2357375233539db3, 0x23c148bab6ce6846,
  0x242aede410cc5643, 0x24942739c6594488, 0x24fcf52793ca1064, 0x2565581968d23872,
  0x25cd507b64addb8b, 0x2634deb9d260853e, 0x269c034125098705, 0x2702be7df44ee239,
  0x276910dcf8e00120, 0x27cefacb0911ae6f, 0x28347cb51594e2d7, 0x28999708264a2014,
  0x28fe4a31573329b4, 0x2962969dd584fd6a, 0x29c67cbadcdbf839, 0x2a29fcf5b4941b65,
  0x2a8d17bbad4764aa, 0x2aefcd7a1e7428b1, 0x2b521e9e644d5660, 0x2bb40b95ddb67ced,
  0x2c1594cdea6d5ecd, 0x2c76bab3e962c86a, 0x2cd77db537444be3, 0x2d37de3f2d386ab0,
  0x2d97dcbf1fce9beb, 0x2df779a25e2481b7, 0x2e56b5563141829b, 0x2eb59047dba9dcd3,
  0x2f140ae4992a2961, 0x2f7225999edc2413, 0x2fcfe0d41b656c0c, 0x302d3d013770ce99,
  0x308a3a8e16628be7, 0x30e6d9e7d747e2f5, 0x31431b7b96020fe3, 0x319effb66cacc5c2,
  0x31fa870575400b52, 0x3255b1d5cb6d40d2, 0x32b080948eb6f450, 0x330af3aee4c309bd,
  0x33650b91fbe69cae, 0x33bec8ab0deae306, 0x34182b67630a3a1d, 0x3471343455246b05,
  0x34c9e37f532916c5, 0x352239b5e4b72086, 0x357a3745adefd1f0, 0x35d1dc9c737c5d3b,
  0x36292a281ec448ef, 0x36802056c2533b02, 0x36d6bf969e6c83a5, 0x372d085625cab429,
  0x3782fb0402897b7a, 0x37d8980f1b37f027, 0x382ddfe698115f5d, 0x3882d2f9e85aa930,
  0x38d771b8c7e22464, 0x392bbc93449ff737, 0x397fb3f9c474c6ea, 0x39d3585d0b04957e,
  0x3a26aa2e3fab9ba9]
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
  0x578a21a031d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def looseLimit : Nat :=
  0x57b07073d520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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

