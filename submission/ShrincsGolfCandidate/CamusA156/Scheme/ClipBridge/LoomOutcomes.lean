-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.IntervalBrush
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.LiftMean
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200
section
section
namespace A156.G2.ClipBridge.Pop.Loom
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Brush
open A156.Three (fin_flat flat_iid fin_exchange iid_exchange flat_reindex)
variable {q : Nat}
structure Line (q : Nat) where
 roles : Fin q→ Role
 negative : Nat
 side : Nat
namespace Line
def valid (x : Line q) (last : Bool) :=
 Stencil.restrained last (records q x.roles) x.negative x.side
def sizes (x : Line q):=Stencil.widths (records q x.roles)
def plus (x : Line q) (last : Bool):=Stencil.signsA last x.sizes x.negative
def minus (x : Line q):=Stencil.signsB x.negative
def price (x : Line q) (last : Bool) :=
 Stencil.fee x.side (Stencil.offer last x.sizes x.negative)
def ordinaryTest (x : Line q):=event ordinary false x.roles (x.plus false) x.minus
def terminalTest (x : Line q):=event terminal true x.roles (x.plus true) x.minus
theorem ordinary_bound (x : Line q) (h : x.valid false) :
  ((uniform 52 (by decide)).iid (q+1)).prob x.ordinaryTest ≤ x.price false:=by
 rw [ordinaryTest,one]
 exact Stencil.result _ false _ _ _ h
theorem terminal_bound (x : Line q) (h : x.valid true) :
  ((uniform 78 (by decide)).iid (q+1)).prob x.terminalTest ≤ x.price true:=by
 rw [terminalTest,one]
 exact Stencil.result _ true _ _ _ h
theorem price_nn (x : Line q) (last : Bool) : 0 ≤ x.price last :=
 Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr
  (Rat.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos 64)))))
end Line
end
end A156.G2.ClipBridge.Pop.Loom
end
section
namespace A156.G2.ClipBridge.Pop.Loom
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Brush
open A156.Three (fin_flat flat_iid fin_exchange iid_exchange flat_reindex)
variable {q : Nat}
structure Schedule (q : Nat) where
 triples : Fin 12→ Line q
 bottom : Line q
def scheduleOK (s : Schedule q) :=
 (∀ j,(s.triples j).valid false)∧s.bottom.valid true
def requires (s : Schedule q) (w : Fin (q+1)→ Hue) :=
 (∀ j,(s.triples j).ordinaryTest (normal w j))∧s.bottom.terminalTest (finalPart w)
def totalPrice (s : Schedule q) :=
 product 12 (fun j=>(s.triples j).price false) * s.bottom.price true
theorem result :
  ∀ (q : Nat) (s : Schedule q),scheduleOK s→
   (law.iid (q+1)).prob (requires s) ≤ totalPrice s :=
 fun q s h=>by
  unfold requires
  rw [separate (fun j=>(s.triples j).ordinaryTest) s.bottom.terminalTest,
   totalPrice]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
   (product_le _ _ _ (fun _=>Mean.nonneg _ _)
    (fun j=>Line.ordinary_bound (s.triples j) (h.1 j))) (Mean.nonneg _ _))
   (Rat.mul_le_mul_of_nonneg_left (Line.terminal_bound s.bottom h.2)
    (product_nonneg _ _ fun _=>Line.price_nn _ _))
end
end A156.G2.ClipBridge.Pop.Loom
end
section
namespace A156.G2.ClipBridge.Pop.Loom
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Brush
open A156.Three (fin_flat flat_iid fin_exchange iid_exchange flat_reindex)
open A156.Partition A156.Sampling
variable {p : Position} {q : Nat}
def readOrd (j : Fin 12) (t : Mark) (d : Digit) :=
 if d.val < 3 then t.rank (3*j.val+d.val) else 0
theorem readOrd_eq (j : Fin 12) (u : Path p) (w : Ink) :
   readOrd j (write p u w) =
     Brush.ordinary (Sampling.digit (by decide : 0 < 52) w.2.1 j):=by
 funext d
 by_cases h : d.val < 3
 · rw [readOrd,if_pos h,Brush.ordinary,dif_pos h]
   exact Three.actual_triple (pinned C4Gates.frozenBooks) (atPos p (u.1,u.2,w)) j ⟨d.val,h⟩
 · rw [readOrd,if_neg h,Brush.ordinary,dif_neg h]
theorem readEnd_eq (u : Path p) (w : Ink) :
  Three.readLast (write p u w)=terminal w.2.2 :=
 (Three.actual_last (pinned C4Gates.frozenBooks) (atPos p (u.1,u.2,w))).trans (by
  change Tail.readWord w.2.2=terminal w.2.2
  funext d
  rw [terminal,C4Gates.frozenBooks,Frozen.terminalBook,Antichain.agrees]
  exact (Antichain.terminal_at w.2.2 d).symm)
def lineMatches (l : Line q) (last : Bool) (read : Mark→ Brush.Word) (H : Tape q) (t : Mark) :=
 checks last l.roles (l.plus last) l.minus (read t) (fun j=>read (H j))
def matchesAll (s : Schedule q) (H : Tape q) (t : Mark) :=
 (∀ j,lineMatches (s.triples j) false (readOrd j) H t) ∧
  lineMatches s.bottom true Three.readLast H t
theorem agree (s : Schedule q) (a : Path p) (H : Fin q→ Path p) (w : Fin (q+1)→ Ink) :
  matchesAll s (fun j=>write p (H j) (w j.succ)) (write p a (w 0)) ↔
   requires s (fun i=>(w i).2):=by
 simp only [matchesAll,lineMatches,readOrd_eq,readEnd_eq,requires,Line.ordinaryTest,
  Line.terminalTest,event,normal,unpack,finalPart]
end
end A156.G2.ClipBridge.Pop.Loom
end
section
namespace A156.G2.ClipBridge.Pop.Loom
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Brush
open A156.Three (fin_flat flat_iid fin_exchange iid_exchange flat_reindex)
open A156.Partition A156.Sampling
variable {p : Position} {q : Nat}
theorem ignores_root (F : (Fin q→ Hue)→ Prop) :
  (paints.iid q).prob (fun w=>F (fun i=>(w i).2)) =
   (law.iid q).prob F:=by
 let r:=uniform 9306 (by decide)
 have h : Switch law:=Switch.joint (flip_uniform _) (flip_uniform _)
 rw [Mean.prob,show paints=mix r law Prod.mk from rfl,batch r law h Prod.mk]
 exact (r.iid q).const ((law.iid q).prob F)
theorem physical :
  ∀ (p : Position) (q : Nat) (a : Path p) (H : Fin q→ Path p) (s : Schedule q),
   scheduleOK s→ (paints.iid (q+1)).prob (fun w =>
    matchesAll s (fun j=>write p (H j) (w j.succ)) (write p a (w 0))) ≤
    totalPrice s :=
 fun p q a H s h=>by
  simp only [agree]
  rw [ignores_root (requires s)]
  exact result _ s h
end
end A156.G2.ClipBridge.Pop.Loom
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat}
def tally : (q : Nat)→ (Fin q→ Prop)→ Nat
 | 0,_=>0
 | q+1,f=>(if f 0 then 1 else 0) + tally q (fun i=>f i.succ)
theorem congr_tally {f g : Fin q→ Prop} (h : ∀ i,f i ↔ g i) :
    tally q f=tally q g :=
  congrArg (tally q) (funext fun i=>propext (h i))
theorem empty_count (q : Nat) : tally q (fun _=>False)=0:=by
 induction q with
 | zero=>rfl
 | succ q ih=>simp [tally,ih]
theorem sole (x : Fin q) : tally q (fun i=>x=i)=1:=by
 induction q with
 | zero=>exact Fin.elim0 x
 | succ q ih =>
  cases x using Fin.cases with
  | zero =>
   have e (i : Fin q) : (0 : Fin (q+1)) ≠ i.succ :=
    fun h=>Nat.succ_ne_zero i.val (congrArg Fin.val h.symm)
   simp [tally,e,empty_count]
  | succ x =>
   have e : x.succ ≠ 0:=fun h=>Nat.succ_ne_zero x.val (congrArg Fin.val h)
   simp [tally,ih,e]
theorem count_role (u : Fin q→ Role) (r : Role) :
  records q u r=tally q (fun i=>r=u i):=by
 induction q with
 | zero=>rfl
 | succ q ih =>
  rw [records,bump,tally,ih]
  split <;> omega
theorem absent (u : Fin q→ Role) (r : Role) (h : ∀ i,r ≠ u i) :
  records q u r=0:=by
 rw [count_role]
 exact (congr_tally (g:=fun _=>False) fun i=>iff_false_intro (h i)).trans (empty_count q)
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat}
def on (r : Role) (d : Fin 3) :=
 match r with
 | .active m=>m.val.testBit d.val
 | .side _=>false
def columnCounts (u : Fin q→ Role) : Stencil.Counts :=
 ⟨tally q (fun i=>on (u i) 0),tally q (fun i=>on (u i) 1),
  tally q (fun i=>on (u i) 2)⟩
def addBit (w : Stencil.Counts) (r : Role) : Stencil.Counts :=
 ⟨(if on r 0 then 1 else 0)+w.a,(if on r 1 then 1 else 0)+w.b,
  (if on r 2 then 1 else 0)+w.c⟩
theorem bump_bit (w : Brush.Profile) (r : Role) :
  Stencil.widths (bump w r)=addBit (Stencil.widths w) r:=by
 cases r with
 | side i=>simp [Stencil.widths,Stencil.active,bump,addBit,on]
 | active i =>
  have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
   simp (config:={ decide:=true }) [Stencil.widths,Stencil.active,bump,addBit] <;>
   omega
theorem widths_eq (u : Fin q→ Role) :
  Stencil.widths (records q u)=columnCounts u:=by
 induction q with
 | zero=>rfl
 | succ q ih =>
  rw [records,bump_bit,ih]
  simp only [addBit,columnCounts,tally]
  congr 3 <;> apply Subsingleton.elim
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat}
structure Row (q : Nat) where
 group : Fin q→ Prop
 loss : Bool
 helper : Option (Fin q)
def size (x : Row q):=tally q x.group
def valid (x : Row q) :=
 size x ≤ 3∧(x.loss→ size x ≠ 0)∧(x.helper.isSome→ x.loss)
def nested (x y : Row q) :=
 size y=0 ∨ ∀ i,x.group i→ y.group i
abbrev Block (q : Nat):=Fin 3→ Row q
structure Fits (last : Bool) (v : Block q) : Prop where
 ok : ∀ j,valid (v j)
 next : nested (v 0) (v 1)∧nested (v 1) (v 2)
 distinct : ∀ i j k,(v j).helper=some i→ (v k).helper=some i→ j=k
 separate : ∀ i j k,(v j).helper=some i→ ¬(v k).group i
 privatePos : last→ (v 2).loss=false
def bits (a b c : Bool) : Nat:=a.toNat + 2*b.toNat + 4*c.toNat
theorem fits_eight : ∀ a b c,bits a b c < 8:=by decide +kernel
def flags (f : Fin 3→ Bool) : Fin 8 :=
 ⟨bits (f 0) (f 1) (f 2),fits_eight _ _ _⟩
theorem flags_bit (f : Fin 3→ Bool) (j : Fin 3) :
  (flags f).val.testBit j.val=f j:=by
 have h : j=0∨j=1∨j=2:=by omega
 rcases h with rfl|rfl|rfl <;>
  simp only [flags] <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
def signs (v : Block q):=(flags fun j=>(v j).loss).val
def sides (v : Block q):=(flags fun j=>(v j).helper.isSome).val
def shapeOf (v : Block q) : Stencil.Counts:=⟨size (v 0),size (v 1),size (v 2)⟩
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {last : Bool} {v : Block q}
def assign (v : Block q) (i : Fin q) : Role :=
 if h : ∃ j,(v j).helper=some i then .side h.choose
 else .active (flags fun j=>decide ((v j).group i))
def line (v : Block q) : Line q:=⟨assign v,signs v,sides v⟩
theorem assignment (h : Fits last v) (i : Fin q) (j : Fin 3) :
  on (assign v i) j ↔ (v j).group i:=by
 unfold assign
 split
 next g =>
  have a:=h.separate i g.choose j g.choose_spec
  simp [on,a]
 next g=>simp [on,flags_bit]
theorem supplier (h : Fits last v) (i : Fin q) (j : Fin 3) :
  Role.side j=assign v i ↔ (v j).helper=some i:=by
 unfold assign
 split
 next g =>
  rw [Role.side.injEq]
  exact ⟨fun k=>k.symm ▸ g.choose_spec,fun k=>h.distinct i j _ k g.choose_spec⟩
 next g =>
  have x : (v j).helper ≠ some i:=fun e=>g ⟨j,e⟩
  simp [x]
theorem sizes (h : Fits last v) : (line v).sizes=shapeOf v:=by
 rw [Line.sizes,widths_eq]
 have a (j : Fin 3) : tally q (fun i=>on (assign v i) j)=size (v j) :=
  congr_tally fun i=>assignment h i j
 simp only [line,columnCounts,a,shapeOf]
theorem side_count (h : Fits last v) :
  Stencil.extra (records q (assign v)) (sides v):=by
 intro j
 rw [count_role,sides,flags_bit,
  congr_tally (fun i=>supplier h i j)]
 cases (v j).helper with
 | none =>
  simp only [reduceCtorEq,empty_count]
  rfl
 | some x =>
  simp only [Option.some.injEq,sole]
  rfl
end
end A156.G2.ClipBridge.Pop.RollCalls
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {last : Bool} {v : Block q}
theorem impossible (h : Fits last v) (j k : Fin 3)
  (g : ∀ i,(v j).group i→ (v k).group i) (m : Fin 8)
  (a : on (.active m) j) (b : on (.active m) k=false) :
  Stencil.active (records q (assign v)) m=0:=by
 apply absent
 intro i e
 have p:=(assignment h i j).mp (e ▸ a)
 have u:=(assignment h i k).mpr (g i p)
 rw [← e,b] at u
 contradiction
theorem ordered (h : Fits last v) : Stencil.ordered (records q (assign v)):=by
 have e : Stencil.widths (records q (assign v))=shapeOf v:=sizes h
 rw [Stencil.ordered,e]
 constructor
 · rcases h.next.1 with a|a
   · exact .inl a
   · exact .inr ⟨impossible h 0 1 a 1 rfl rfl,impossible h 0 1 a 5 rfl rfl⟩
 · rcases h.next.2 with a|a
   · exact .inl a
   · exact .inr ⟨impossible h 1 2 a 2 rfl rfl,impossible h 1 2 a 3 rfl rfl⟩
def present (v : Block q) (j : Fin 3):=decide (size (v j) ≠ 0)
def negatives (v : Block q) (j : Fin 3):=(v j).loss
def helpers (v : Block q) (j : Fin 3):=(v j).helper.isSome
theorem used (h : Fits last v) (j : Fin 3) :
  (helpers v j→ negatives v j)∧(negatives v j→ present v j) :=
 ⟨(h.ok j).2.2,fun k=>decide_eq_true ((h.ok j).2.1 k)⟩
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat}
def whole (last a b c : Bool) :=
 bits a b c + (if last && c then 8 else 0)
def extend (last : Bool) (f : Fin 3→ Bool) (d : Digit) :=
 if h : d.val < 3 then f ⟨d.val,h⟩ else last && f 2
theorem from_flags (last : Bool) (f : Fin 3→ Bool) (d : Digit) :
   (whole last (f 0) (f 1) (f 2)).testBit d.val=extend last f d:=by
 have h:=(by decide : ∀ i : Fin 4,i=0∨i=1∨i=2∨i=3) d
 rcases h with rfl|rfl|rfl|rfl
 · change _=f 0
   cases last <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
 · change _=f 1
   cases last <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
 · change _=f 2
   cases last <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
 · change _=(last && f 2)
   cases last <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl
theorem mask_eq (last : Bool) (v : Block q) :
  Stencil.mask (shapeOf v) last =
   whole last (present v 0) (present v 1) (present v 2):=by
 by_cases a : size (v 0)=0 <;>
  by_cases b : size (v 1)=0 <;> by_cases c : size (v 2)=0 <;>
  cases last <;> simp [Stencil.mask,shapeOf,present,a,b,c] <;> rfl
theorem plain (a b c : Bool) : bits a b c=whole false a b c:=by
 cases a <;> cases b <;> cases c <;> rfl
theorem flags_all (f : Fin 3→ Bool) (d : Digit) :
  (flags f).val.testBit d.val=extend false f d:=by
 simp only [flags,plain,from_flags]
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {last : Bool} {v : Block q}
theorem subset : ∀ (l a b c x y z : Bool),(a→ x)→ (b→ y)→ (c→ z)→
  bits a b c &&& whole l x y z=bits a b c:=by decide +kernel
theorem inside (h : Fits last v) :
  signs v &&& Stencil.mask (shapeOf v) last=signs v:=by
 rw [mask_eq]
 exact subset last _ _ _ _ _ _ (used h 0).2 (used h 1).2 (used h 2).2
theorem within (h : Fits last v) :
  sides v &&& signs v=sides v:=by
 have e:=subset false _ _ _ _ _ _ (used h 0).1 (used h 1).1 (used h 2).1
 rw [← plain] at e
 exact e
theorem strict (h : Fits last v) : signs v < (if last then 4 else 8):=by
 by_cases b : last
 · rw [if_pos b]
   simp only [signs,flags,h.privatePos b]
   exact (by decide : ∀ a c,bits a c false < 4) _ _
 · rw [if_neg b]
   exact (flags _).isLt
theorem valid_line (h : Fits last v) : (line v).valid last:=by
 have e : Stencil.widths (records q (assign v))=shapeOf v:=sizes h
 change Stencil.restrained last (records q (assign v)) (signs v) (sides v)
 rw [Stencil.restrained,e]
 exact ⟨ordered h,side_count h,(h.ok 0).1,(h.ok 1).1,(h.ok 2).1,
  strict h,inside h,within h⟩
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {last : Bool} {v : Block q}
def index (d : Digit) : Fin 3:=if h : d.val < 3 then ⟨d.val,h⟩ else 2
def usable (last : Bool) (d : Digit):=d.val < 3∨last=true
theorem ext_bit (last : Bool) (f : Fin 3→ Bool) (d : Digit) :
  extend last f d ↔ usable last d∧f (index d):=by
 by_cases h : d.val < 3 <;> simp [extend,index,usable,h]
theorem as_active (r : Role) (d : Digit) (last : Bool) :
  Brush.covers last r d ↔ extend last (on r) d:=by
 cases r with
 | side i=>simp [Brush.covers,ext_bit,on]
 | active m =>
  have k : ∀ (b : Bool) (w : Fin 8) (j : Fin 4),
    (footprint b w).testBit j.val=extend b (on (.active w)) j:=by decide +kernel
  rw [Brush.covers,k]
theorem mapped (h : Fits last v) (d : Digit) (i : Fin q) :
  Brush.covers last (assign v i) d ↔ usable last d∧(v (index d)).group i:=by
 rw [as_active,ext_bit,assignment h]
theorem enabled (last : Bool) (v : Block q) (d : Digit) :
  (Stencil.mask (shapeOf v) last).testBit d.val ↔
   usable last d∧size (v (index d)) ≠ 0:=by
 rw [mask_eq,from_flags,ext_bit,present,decide_eq_true_eq]
theorem negative (h : Fits last v) (d : Digit) :
   (signs v).testBit d.val ↔ usable last d∧(v (index d)).loss:=by
 rw [signs,flags_all,ext_bit]
 by_cases k : d.val < 3
 · simp [usable,k]
 · by_cases b : last
   · simp [usable,index,k,h.privatePos b]
   · simp [usable,k,b]
end
end A156.G2.ClipBridge.Pop.RollCalls
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {last : Bool} {v : Block q}
theorem chosen (d : Digit) (n : Nat) :
  d ∈ Stencil.choose n ↔ n.testBit d.val:=by
 simp [Stencil.choose,slots]
theorem exclusive (a b : Bool) : (a ^^ b)=true ↔
  (a=true ∧ ¬b=true)∨(¬a=true∧b=true):=by
 cases a <;> cases b <;> decide
theorem positive (h : Fits last v) (d : Digit) :
  d ∈ (line v).plus last ↔
   usable last d∧size (v (index d)) ≠ 0 ∧ ¬(v (index d)).loss:=by
 rw [Line.plus,sizes h,Stencil.signsA,chosen,Nat.testBit_xor,exclusive]
 change (_ ∧ ¬(signs v).testBit d.val)∨(_∧(signs v).testBit d.val) ↔ _
 rw [enabled,negative h]
 have z:=(h.ok (index d)).2.1
 grind
theorem missed (h : Fits last v) (d : Digit) :
  d ∈ (line v).minus ↔ usable last d∧(v (index d)).loss:=by
 rw [Line.minus,Stencil.signsB,chosen]
 exact negative h d
def success (r : Row q) (t : Nat) (f : Fin q→ Nat) :=
 ∃ i,r.group i∧t ≤ f i
def obeys (r : Row q) (t : Nat) (f : Fin q→ Nat) :=
 (∀ i,r.helper=some i→ t ≤ f i) ∧
  (size r ≠ 0→ (success r t f ↔ ¬r.loss))
theorem occurs (h : Fits last v) (d : Digit) (x : Brush.Word) (H : Fin q→ Brush.Word) :
  hit last (line v).roles x H d ↔
   usable last d∧success (v (index d)) (x d) (fun i=>H i d):=by
 simp only [hit,line,mapped h,success]
 grind
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {last : Bool} {v : Block q}
theorem accept (h : Fits last v) (x : Brush.Word) (H : Fin q→ Brush.Word)
   (a : ∀ d,usable last d→ obeys (v (index d)) (x d) (fun i=>H i d)) :
   checks last (line v).roles ((line v).plus last) (line v).minus x H:=by
 refine ⟨?_,?_,?_⟩
 · intro i
   change additional (assign v i) x (H i)
   cases e : assign v i with
   | active _=>trivial
   | side j =>
     have b : index j.castSucc=j:=by simp [index,j.isLt]
     have p:=(a j.castSucc (.inl j.isLt)).1 i
     rw [b] at p
     exact p ((supplier h _ _).mp e.symm)
 · intro d k
   obtain ⟨z,u,b⟩:=(positive h d).mp k
   exact (occurs h d x H).mpr ⟨z,((a d z).2 u).mpr b⟩
 · intro d k t
   obtain ⟨z,b⟩:=(missed h d).mp k
   have e:=(h.ok (index d)).2.1 b
   exact ((a d z).2 e).mp ((occurs h d x H).mp t).2 b
def rowPrice (last : Bool) (v : Block q) :=
 Stencil.fee (sides v) (Stencil.offer last (shapeOf v) (signs v))
theorem price_eq (h : Fits last v) : (line v).price last=rowPrice last v:=by
 rw [Line.price,sizes h]
 rfl
end
end A156.G2.ClipBridge.Pop.RollCalls
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat}
abbrev Series (q : Nat):=Nat→ Row q
structure Admissible (r : Series q) : Prop where
 ok : ∀ k,k ≤ 38→ valid (r k)
 next : ∀ k,k < 38→ nested (r k) (r (k+1))
 distinct : ∀ i j k,j ≤ 38→ k ≤ 38→ k ≤ j+2→ j ≤ k+2→
  (r j).helper=some i→ (r k).helper=some i→ j=k
 separate : ∀ i j k,j ≤ 38→ k ≤ 38→ k ≤ j+2→ j ≤ k+2→
  (r j).helper=some i→ ¬(r k).group i
 endPos : (r 38).loss=false
def triple (r : Series q) (k : Nat) : Block q:=fun j=>r (k+j.val)
def schedule (r : Series q) : Schedule q :=
 ⟨fun j=>line (triple r (3*j.val)),line (triple r 36)⟩
def total (r : Series q) :=
 Excursion.product 12 (fun j=>rowPrice false (triple r (3*j.val))) *
  rowPrice true (triple r 36)
variable {r : Series q}
theorem triple_ok (h : Admissible r) (k : Nat) (last : Bool) (g : k ≤ 36)
   (e : last→ k=36) : Fits last (triple r k):=by
 refine ⟨fun j=>h.ok (k+j.val) (by omega),⟨?_,?_⟩,?_,?_,?_⟩
 · exact h.next k (by omega)
 · exact h.next (k+1) (by omega)
 · intro i j m a b
   have y := h.distinct i (k+j.val) (k+m.val) (by omega) (by omega)
     (by omega) (by omega) a b
   exact Fin.ext (Nat.add_left_cancel y)
 · intro i j m a
   exact h.separate i (k+j.val) (k+m.val) (by omega) (by omega)
     (by omega) (by omega) a
 · intro l
   rw [e l]
   exact h.endPos
theorem initial (h : Admissible r) (j : Fin 12) : Fits false (triple r (3*j.val)) :=
 triple_ok h _ _ (by omega) (by simp)
theorem last_ok (h : Admissible r) : Fits true (triple r 36) :=
 triple_ok h _ _ (by decide) (fun _=>rfl)
theorem schedule_ok (h : Admissible r) : scheduleOK (schedule r) :=
 ⟨fun j=>valid_line (initial h j),valid_line (last_ok h)⟩
theorem total_eq (h : Admissible r) : totalPrice (schedule r)=total r:=by
 simp only [totalPrice,schedule,price_eq (initial h _),price_eq (last_ok h),total]
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
variable {q : Nat} {r : Series q} {t : Mark} {H : Tape q}
def observed (r : Series q) (H : Tape q) (t : Mark) :=
 (∀ k,k < 38→ obeys (r k) (t.rank k) (fun i=>(H i).rank k)) ∧
 ∀ k,obeys (r 38) (t.bottom k) (fun i=>(H i).bottom k)
theorem earlier (a : Admissible r) (h : observed r H t) (j : Fin 12) :
  lineMatches ((schedule r).triples j) false (readOrd j) H t:=by
 apply accept (initial a j)
 intro d l
 have u : d.val < 3:=l.resolve_right (by decide)
 have y:=h.1 (3*j.val + d.val) (by omega)
 simp only [triple,index,dif_pos u,readOrd,if_pos u]
 exact y
theorem terminal_pair (a : Admissible r) (h : observed r H t) :
   lineMatches (schedule r).bottom true Three.readLast H t:=by
 apply accept (last_ok a)
 intro d _
 have u:=(by decide : ∀ i : Fin 4,i=0∨i=1∨i=2∨i=3) d
 rcases u with rfl|rfl|rfl|rfl
 · exact h.1 36 (by decide)
 · exact h.1 37 (by decide)
 · exact h.2 0
 · exact h.2 1
theorem converted (a : Admissible r) (h : observed r H t) :
  matchesAll (schedule r) H t:=⟨earlier a h,terminal_pair a h⟩
end
end A156.G2.ClipBridge.Pop.RollCalls
end
section
namespace A156.G2.ClipBridge.Pop.RollCalls
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
open A156.G2.ClipBridge.Pop.Loom
open A156.Partition
open A156.Sampling A156.G2.ClipBridge.Pop.Excursion
theorem dominated {A : Type} (m : Mean A) {P Q : A→ Prop}
    (h : ∀ a,P a→ Q a) : m.prob P ≤ m.prob Q:=by
  apply m.mono
  intro a
  by_cases r : P a
  · simp [ind,r,h a r]
  · simp only [ind,if_neg r]
    split <;> decide
theorem result :
  ∀ (p : Position) (q : Nat) (a : Path p) (H : Fin q→ Path p) (r : Series q),
   Admissible r→ (paints.iid (q+1)).prob (fun w =>
    observed r (fun j=>write p (H j) (w j.succ)) (write p a (w 0))) ≤ total r :=
 fun p q a H r h=>by
  rw [← total_eq h]
  exact Rat.le_trans (dominated _ fun _ b=>converted h b)
   (Loom.physical p q a H _ (schedule_ok h))
end
end A156.G2.ClipBridge.Pop.RollCalls
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {H : Tape q} {t : Mark} {i : Nat}
abbrev Group (q : Nat):=Fin q→ Prop
def count (x : Group q):=RollCalls.tally q x
def vacant : Group q:=fun _=>False
def together (H : Tape q) (t : Mark) (i : Nat) : Group q :=
 fun j=>(H j).site i=t.site i
def departure (x y : Group q) := ∃ j,x j ∧ ¬y j
theorem vacant_zero : count (vacant : Group q)=0:=empty_count q
theorem positive (x : Group q) : count x ≠ 0 ↔ ∃ i,x i:=by
 unfold count
 induction q with
 | zero =>
  exact ⟨fun e=>False.elim (e rfl),fun ⟨i,_⟩=>Fin.elim0 i⟩
 | succ n ih =>
  rw [RollCalls.tally,Fin.exists_fin_succ,← ih (fun i=>x i.succ)]
  by_cases p : x 0 <;> simp [p]
theorem depart_iff :
   departure (together H t i) (together H t (i+1)) ↔ leave H t i:=by
 constructor
 · rintro ⟨j,a,b⟩
   exact ⟨j,a,fun h=>b ((match_site _ _ _).mpr (.inl ⟨a,h⟩))⟩
 · rintro ⟨j,a,b⟩
   refine ⟨j,a,fun e => ?_⟩
   rcases (match_site _ _ _).mp e with p|p
   · exact b p.2
   · exact (incoming_ne t i).1 (p.1.symm.trans a)
theorem joins (j : Fin q) (a : ¬together H t i j) (b : together H t (i+1) j) :
  (H j).site i=incoming t i∧(H j).path i ≠ t.path i :=
 ((match_site _ _ _).mp b).resolve_left (fun e=>a e.1)
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat}
inductive Key (q : Nat)
 | pass
 | internal
 | external (j : Fin q) (sameBit : Bool)
 deriving DecidableEq
def enabled (x y : Group q) : Key q→ Prop
 | .pass=>departure x y∨3 < count x
 | .internal => ¬departure x y∧count x ≠ 0∧count x ≤ 3
 | .external j _ => ¬departure x y∧count x ≤ 3 ∧ ¬x j ∧ ¬y j
def blank : RollCalls.Row q:=⟨vacant,false,none⟩
def internal (x : Group q) : RollCalls.Row q:=⟨x,false,none⟩
def external (x : Group q) (j : Fin q) (sameBit : Bool) : RollCalls.Row q :=
 if count x=0 then blank else ⟨x,true,if sameBit then none else some j⟩
def row (x : Group q) : Key q→ RollCalls.Row q
 | .pass=>blank
 | .internal=>internal x
 | .external j b=>external x j b
def bottom (x : Group q):=if count x ≤ 3 then internal x else blank
theorem zero : RollCalls.size (blank : RollCalls.Row q)=0:=vacant_zero
theorem width (x : Group q) : RollCalls.size (internal x)=count x:=rfl
theorem blank_ok : RollCalls.valid (blank : RollCalls.Row q):=by
 simp [RollCalls.valid,blank,RollCalls.size,
  show RollCalls.tally q (vacant : Group q)=0 from vacant_zero]
theorem internal_ok {x : Group q} (h : count x ≤ 3) : RollCalls.valid (internal x) :=
  ⟨h,by simp [internal],by simp [internal]⟩
theorem valid_row {x y : Group q} {k : Key q} (h : enabled x y k) : RollCalls.valid (row x k):=by
  cases k with
  | pass=>exact blank_ok
  | internal=>exact internal_ok h.2.2
  | external j b =>
    rw [row,external]
    split
    · exact blank_ok
    next e=>exact ⟨h.2.1,fun _=>e,fun _=>rfl⟩
theorem bottom_ok (x : Group q) : RollCalls.valid (bottom x):=by
 rw [bottom]
 split
 next h=>exact internal_ok h
 next=>exact blank_ok
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {H : Tape q} {t : Mark} {i : Nat}
def source (H : Tape q) (t : Mark) (i : Nat) : Key q→ Prop
 | .external j b=>(H j).site i=Excursion.supplier t i ∧
   b=decide ((H j).path i=t.path i)
 | _=>True
def reads (H : Tape q) (t : Mark) (i : Nat) (r : RollCalls.Row q) :=
 obeys r (t.rank i) (fun j=>(H j).rank i)
structure Decision (H : Tape q) (t : Mark) (i : Nat) (k : Key q) : Prop where
 permitted : enabled (together H t i) (together H t (i+1)) k
 seen : source H t i k
 correct : reads H t i (row (together H t i) k)
theorem blank_reads : reads H t i blank:=by
 unfold reads obeys
 rw [zero]
 simp [blank]
theorem passed (h : leave H t i∨3 < count (together H t i)) :
  Decision H t i .pass:=by
 rw [← depart_iff] at h
 exact ⟨h,trivial,blank_reads⟩
theorem won (h : ¬leave H t i) (s : count (together H t i) ≤ 3) (k : wins H t i) :
   Decision H t i .internal:=by
 obtain ⟨j,e,d⟩:=k
 refine ⟨⟨fun l=>h (depart_iff.mp l),
   (positive _).mpr ⟨j,e⟩,s⟩,trivial,?_,?_⟩
 · simp [row,internal]
 · exact fun _=>⟨by simp [row,internal],fun _=>⟨j,e,d⟩⟩
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {H : Tape q} {t : Mark} {i : Nat}
theorem provided (h : ¬leave H t i) (s : count (together H t i) ≤ 3)
   (k : ¬wins H t i) {j : Fin q} (a : outside (H j) t i) :
   Decision H t i (.external j (decide ((H j).path i=t.path i))):=by
 obtain ⟨p,e⟩:=not_here a
 refine ⟨⟨fun l=>h (depart_iff.mp l),s,p,e⟩,⟨a.1,rfl⟩,?_⟩
 rw [row,external]
 split
 · exact blank_reads
 · refine ⟨?_,fun _ => ⟨fun y => False.elim (k y),by simp⟩⟩
   intro m g
   by_cases u : (H j).path i=t.path i
   · simp [u] at g
   · simp [u] at g
     subst m
     exact a.2.resolve_left u
theorem decision (h : RingD H t i) : ∃ k,Decision H t i k:=by
 by_cases s : count (together H t i) ≤ 3
 · rcases ring.mp h with a|⟨a,k⟩|⟨a,k,j,b⟩
   · exact ⟨_,passed (.inl a)⟩
   · exact ⟨_,won a s k⟩
   · exact ⟨_,provided a s k b⟩
 · exact ⟨_,passed (.inr (Nat.lt_of_not_ge s))⟩
theorem private_read (h : Private H t) (k : Fin 2) :
   obeys (bottom (together H t 38)) (t.bottom k) (fun j=>(H j).bottom k):=by
 rw [bottom]
 split
 · exact ⟨by simp [internal],fun _=>⟨by simp [internal],fun _=>h k⟩⟩
 · rw [obeys,zero]
   simp [blank]
end
end A156.G2.ClipBridge.Pop.Outcomes
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {H : Tape q} {t : Mark}
structure Trace (q : Nat) where
 active : Nat→ Group q
 keys : Nat→ Key q
def rows (m : Trace q) : Series q :=
 fun i=>if i < 38 then row (m.active i) (m.keys i) else bottom (m.active i)
def Allowed (m : Trace q) :=
 (∀ i,i < 38→ enabled (m.active i) (m.active (i+1)) (m.keys i))∧count (m.active 38) ≠ 0
structure ComesFrom (m : Trace q) (H : Tape q) (t : Mark) : Prop where
 current : ∀ i,i ≤ 38→ m.active i=together H t i
 side : ∀ i,i < 38→ source H t i (m.keys i)
def Compatible (m : Trace q) (H : Tape q) (t : Mark) :=
 Allowed m∧ComesFrom m H t∧observed (rows m) H t
theorem full_trace (h : Direct H t) : ∃ m,Compatible m H t:=by
 have aux (i : Nat) : ∃ k,i < 38→ Decision H t i k:=by
   by_cases v : i < 38
   · obtain ⟨k,a⟩:=decision (h.2.2 i v)
     exact ⟨k,fun _=>a⟩
   · exact ⟨.pass,fun w=>(v w).elim⟩
 let m : Trace q:=⟨together H t,fun i=>(aux i).choose⟩
 have correct (i : Nat) (v : i < 38) : Decision H t i (m.keys i):=(aux i).choose_spec v
 obtain ⟨j,e,_⟩:=h.1 0
 refine ⟨m,⟨fun i v=>(correct i v).permitted,(positive _).mpr ⟨j,e⟩⟩,
   ⟨fun _ _=>rfl,fun i v=>(correct i v).seen⟩,?_,?_⟩
 · intro i v
   rw [rows,if_pos v]
   exact (correct i v).correct
 · exact private_read h.1
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {x y : Group q} {j : Fin q} {m : Trace q}
  {i : Nat} {k : Key q}
theorem included (p : (row x k).group j) : x j:=by
 cases k with
 | pass=>exact False.elim p
 | internal=>exact p
 | external =>
   rw [row,external] at p
   split at p
   · exact False.elim p
   · exact p
theorem retained (h : enabled x y k) (p : (row x k).group j) : y j:=by
 have e : ¬departure x y:=by
  cases k with
  | pass=>exact False.elim p
  | internal=>exact h.1
  | external=>exact h.1
 exact Classical.byContradiction fun b=>e ⟨j,included p,b⟩
theorem end_included (p : (bottom x).group j) : x j:=by
 rw [bottom] at p
 split at p
 · exact p
 · exact False.elim p
theorem full (u : RollCalls.size (rows m i) ≠ 0) : (rows m i).group=m.active i:=by
 have n (x : Group q) (k : Key q) (a : RollCalls.size (row x k) ≠ 0) :
     (row x k).group=x:=by
   cases k with
   | pass=>exact (a zero).elim
   | internal=>rfl
   | external =>
     rw [row,external] at a ⊢
     split at a <;> rename_i w
     · exact (a zero).elim
     · rw [if_neg w]
 rw [rows] at u ⊢
 split
 next g=>exact n _ _ (by rwa [if_pos g] at u)
 next g =>
   rw [if_neg g,bottom] at u
   rw [bottom]
   split
   · rfl
   next a=>rw [if_neg a] at u; exact (u zero).elim
theorem adjacent (h : Allowed m) (a : i < 38) :
   nested (rows m i) (rows m (i+1)):=by
 by_cases e : RollCalls.size (rows m (i+1))=0
 · exact .inl e
 · right
   rw [full e,rows,if_pos a]
   exact fun _ p=>retained (h.1 i a) p
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {m : Trace q} {H : Tape q} {t : Mark} {i : Nat} {j : Fin q}
theorem in_group (c : ComesFrom m H t) (v : i ≤ 38)
   (p : (rows m i).group j) : (H j).site i=t.site i:=by
 have g : m.active i j:=by
   rw [rows] at p
   split at p
   · exact included p
   · exact end_included p
 rw [c.current i v] at g
 exact g
theorem from_external (s : (rows m i).helper=some j) :
   i < 38∧m.keys i = .external j false:=by
 rw [rows] at s
 split at s
 next e =>
   refine ⟨e,?_⟩
   cases h : m.keys i with
   | pass=>simp [h,row,blank] at s
   | internal=>simp [h,row,internal] at s
   | external a b =>
     rw [h,row,external] at s
     split at s
     · simp [blank] at s
     · cases b <;> simp at s
       subst a
       rfl
 next =>
   rw [bottom] at s
   split at s <;> simp [internal,blank] at s
theorem place (h : Allowed m) (c : ComesFrom m H t)
  (p : (rows m i).helper=some j) :
  (H j).site i=Excursion.supplier t i∧(H j).site (i+1) ≠ t.site (i+1):=by
 obtain ⟨g,b⟩:=from_external p
 have e:=c.side i g
 have w:=h.1 i g
 rw [b] at e w
 rw [c.current (i+1) g] at w
 exact ⟨e.1,w.2.2.2⟩
end
end A156.G2.ClipBridge.Pop.Outcomes
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {m : Trace q} {H : Tape q} {h t : Mark} {i k : Nat} {j : Fin q}
theorem no_return (a : h.site i=t.site i) (v : i ≤ k) (b : k ≤ i + 10) :
  ¬Opposite (h.site k) (t.site k):=by
 have p:=delay a (show k-i ≤ 10 by omega)
 rwa [show i+(k-i)=k by omega] at p
theorem no_repeat (a : Opposite (h.site i) (t.site i)) (v : i < k) (b : k ≤ i + 9) :
  ¬Opposite (h.site k) (t.site k):=by
 have p:=pause a (show 0 < k-i by omega) (show k-i ≤ 9 by omega)
 rwa [show i+(k-i)=k by omega] at p
theorem cannot_join (a : Opposite (h.site i) (t.site i))
   (w : h.site (i+1) ≠ t.site (i+1)) (v : i < k) (b : k ≤ i+10) :
   h.site k ≠ t.site k:=by
 induction k with
 | zero=>omega
 | succ k ih =>
   by_cases u : k=i
   · subst k
     exact w
   intro e
   rcases (match_site _ _ _).mp e with p|p
   · exact ih (by omega) (by omega) p.1
   · exact no_repeat a (by omega : i < k) (by omega)
       ((Excursion.sides h t k).mpr (.inl p.1))
theorem far (a : Allowed m) (c : ComesFrom m H t) (p : (rows m i).helper=some j) :
  Opposite ((H j).site i) (t.site i) :=
 (Excursion.sides _ _ _).mpr (.inr (place a c p).1)
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
variable {q : Nat} {m : Trace q} {H : Tape q} {t : Mark}
theorem legal_series (a : Allowed m) (c : ComesFrom m H t) :
   Admissible (rows m):=by
 refine ⟨?_,fun _ l=>adjacent a l,?_,?_,?_⟩
 · intro i _
   rw [rows]
   split
   next l=>exact valid_row (a.1 i l)
   next=>exact bottom_ok _
 · intro j i k _ _ b d u v
   have f:=far a c u
   have g:=far a c v
   have r : ¬i < k:=fun s=>no_repeat f s (by omega) g
   have z : ¬k < i:=fun s=>no_repeat g s (by omega) f
   omega
 · intro j i k _ y b d u v
   have f:=far a c u
   have g:=in_group c y v
   by_cases s : k ≤ i
   · exact no_return g s (by omega) f
   · exact cannot_join f (place a c u).2 (by omega) (by omega) g
 · rw [rows,if_neg (by decide : ¬(38 < 38)),bottom]
   split <;> rfl
end
end A156.G2.ClipBridge.Pop.Outcomes
end
section
namespace A156.G2.ClipBridge.Pop.Outcomes
noncomputable section
open scoped Classical
open A156.Partition
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.RollCalls
open A156.Tail A156.Sampling
theorem result :
  (∀ (q : Nat) (H : Tape q) (t : Mark),Direct H t→
   RootOK H t ∧ ∃ m : Trace q,Allowed m∧ComesFrom m H t ∧
    Admissible (rows m)∧observed (rows m) H t) ∧
  (∀ (p : Position) (q : Nat) (a : Path p) (H : Fin q→ Path p) (m : Trace q),
   Allowed m→ ComesFrom m (fun i=>cursor (H i)) (cursor a)→
   (paints.iid (q+1)).prob (fun w=>observed (rows m)
    (fun j=>write p (H j) (w j.succ)) (write p a (w 0))) ≤
    RollCalls.total (rows m)) :=
 ⟨fun _ _ _ h=>by
  obtain ⟨m,a,c,u⟩:=full_trace h
  exact ⟨h.2.1,m,a,c,legal_series a c,u⟩,
  fun _ _ _ _ _ a c=>RollCalls.result _ _ _ _ _ (legal_series a c)⟩
end
end A156.G2.ClipBridge.Pop.Outcomes
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat}
inductive Action
 | quiet
 | active (stays : Bool)
 | arrival
 | side (matching : Bool)
 deriving DecidableEq
def transition (x y : Group q) (k : Key q) (j : Fin q) : Action :=
 if x j then .active (decide (y j))
 else if y j then .arrival
 else match k with
   | .external r b=>if j=r then .side b else .quiet
   | _ => .quiet
def action (m : Trace q) (i : Nat) (j : Fin q) :=
 transition (m.active i) (m.active (i+1)) (m.keys i) j
def reverseBit (x : Fin 2) : Fin 2:=⟨1-x.val,by omega⟩
def output (t : Mark) (i : Nat) (b : Bool) :=
 if b then t.path i else reverseBit (t.path i)
theorem bit_eq (h t : Mark) (i : Nat) :
   h.path i=output t i (decide (h.path i=t.path i)):=by
 by_cases a : h.path i=t.path i
 · simp [output,a]
 · simp only [output,decide_eq_false a,Bool.false_eq_true,if_false,reverseBit]
   apply Fin.ext
   simp only
   omega
def record (t : Mark) (i : Nat) : Action→ Option Step
 | .quiet=>none
 | .active b=>some ⟨i,none,output t i b⟩
 | .arrival=>some (contact i (incoming t i) (output t i false))
 | .side b=>some (contact i (supplier t i) (output t i b))
def fitsAction (h t : Mark) (i : Nat) (a : Action) :=
 ∀ s,record t i a=some s→ s.satisfied h
end
end A156.G2.ClipBridge.Pop.Journal
end
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat} {t : Mark} {H : Tape q} {i : Nat} {j : Fin q} {m : Trace q}
theorem stays (a : together H t i j) :
   together H t (i+1) j ↔ (H j).path i=t.path i:=by
 constructor
 · intro p
   rcases (match_site _ _ _).mp p with z|z
   · exact z.2
   · exact ((incoming_ne t i).1 (z.1.symm.trans a)).elim
 · exact fun b=>(match_site _ _ _).mpr (.inl ⟨a,b⟩)
theorem realized (c : ComesFrom m H t) (g : i < 38) (j : Fin q) :
   fitsAction (H j) t i (action m i j):=by
 unfold action transition
 rw [c.current i (by omega),c.current (i+1) g]
 by_cases a : together H t i j
 · rw [if_pos a,propext (stays a)]
   simp only [fitsAction,record,Option.some.injEq,forall_eq',Step.satisfied]
   refine ⟨by simp,?_⟩
   refine (bit_eq (H j) t i).trans ?_
   congr 2 <;> apply Subsingleton.elim
 rw [if_neg a]
 by_cases l : together H t (i+1) j
 · rw [if_pos l]
   obtain ⟨u,b⟩:=joins j a l
   have f:=bit_eq (H j) t i
   rw [decide_eq_false b] at f
   simp [fitsAction,record,Excursion.contact,Step.satisfied,u,f]
 rw [if_neg l]
 have r:=c.side i g
 cases w : m.keys i with
 | pass | internal=>simp [fitsAction,record]
 | external k b =>
   rw [w,Outcomes.source] at r
   by_cases v : j=k
   · subst k
     simp only [if_true,r.2,fitsAction,record,Excursion.contact,Option.some.injEq,
       forall_eq',Step.satisfied]
     exact ⟨by simp [r.1],bit_eq _ _ _⟩
   · simp [v,fitsAction,record]
end
end A156.G2.ClipBridge.Pop.Journal
end
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat} {t : Mark} {H : Tape q} {m : Trace q} {i n : Nat} {s : Step}
def entries (t : Mark) (m : Trace q) (j : Fin q) : Nat→ Nat→ List Step
 | 0,_=>[]
 | n+1,i =>
  let tail:=entries t m j n (i+1)
  match record t i (action m i j) with
  | none=>tail
  | some s=>s::tail
theorem at_time {a : Action} (h : record t i a=some s) : s.time=i:=by
  cases a <;> simp only [record,Option.some.injEq,reduceCtorEq] at h <;>
    first | contradiction | (subst s; rfl)
theorem ordered (t : Mark) (m : Trace q) (j : Fin q) (v : i+n ≤ 38)
  (k : Nat) (u : k ≤ i) : legal k (entries t m j n i):=by
 induction n generalizing i k with
 | zero=>trivial
 | succ n ih =>
  rw [entries]
  cases e : record t i (action m i j) with
  | none=>exact ih (i:=i+1) (by omega) k (by omega)
  | some a =>
   have w:=at_time e
   exact ⟨by omega,by omega,ih (i:=i+1) (by omega) _ (by omega)⟩
theorem accurate (c : ComesFrom m H t) (j : Fin q) (v : i+n ≤ 38) :
  holds (entries t m j n i) (H j):=by
 induction n generalizing i with
 | zero=>simp [entries,holds]
 | succ n ih =>
  have z:=ih (i:=i+1) (by omega)
  rw [entries]
  cases e : record t i (action m i j) with
  | none=>exact z
  | some s=>exact (holds_cons _ _ _).mpr ⟨realized c (by omega : i < 38) j s e,z⟩
end
end A156.G2.ClipBridge.Pop.Journal
end
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat} {t : Mark} {m : Trace q} {i n : Nat} {j : Fin q}
theorem sites (t : Mark) (i : Nat) :
   Opposite (incoming t i) (t.site i)∧Opposite (supplier t i) (t.site i):=by
 have a : (t.path i).val=0∨(t.path i).val=1:=by omega
 unfold incoming supplier parent
 rcases a with e|e
 · rw [e]
   exact ⟨.inl rfl,.inr rfl⟩
 · rw [e]
   exact ⟨.inr rfl,.inl rfl⟩
def external (t : Mark) (s : Step) :=
 ∃ y,s.site=some y∧Opposite y (t.site s.time)
theorem form (h : ¬m.active i j) (t : Mark) :
   (record t i (action m i j)=none ∧ ¬m.active (i+1) j) ∨
   ∃ s,record t i (action m i j)=some s∧external t s:=by
 unfold action transition
 rw [if_neg h]
 split
 · exact .inr ⟨_,rfl,_,rfl,(sites t i).1⟩
 next b =>
   cases m.keys i with
   | pass | internal=>exact .inl ⟨rfl,b⟩
   | external k f =>
     by_cases d : j=k
     · subst k
       right
       simp only [if_true]
       exact ⟨_,rfl,_,rfl,(sites t i).2⟩
     · left
       simp [d,record,b]
theorem first {s : Step} {l : List Step} (h : ¬m.active i j)
    (a : entries t m j n i=s::l) : external t s:=by
  induction n generalizing i with
  | zero=>simp [entries] at a
  | succ n ih =>
    rw [entries] at a
    rcases form h t with ⟨e,w⟩|⟨d,e,w⟩
    · rw [e] at a
      exact ih w a
    · rw [e] at a
      exact (List.cons.inj a).1 ▸ w
end
end A156.G2.ClipBridge.Pop.Journal
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat}
abbrev Stamp:=Option Nat
def siteRate (i : Nat) : Stamp→ Rat
 | none=>unit 2048 * unit 2
 | some a=>hitFee (i-a) * unit 2
def rate (i : Nat) (k : Stamp) : Action→ Rat
 | .quiet=>1
 | .active _=>unit 2
 | _=>siteRate i k
def next (i : Nat) (k : Stamp) : Action→ Stamp
 | .quiet=>k
 | _=>some (i+1)
def origin (x : Group q) (j : Fin q) : Stamp :=
 if x j then some 0 else none
def price (m : Trace q) (j : Fin q) : Nat→ Nat→ Stamp→ Rat
 | 0,_,_=>1
 | n+1,i,k=>rate i k (action m i j) * price m j n (i+1) (next i k (action m i j))
def entryFee : Stamp→ List Step→ Rat
 | some k,l=>fee k l
 | none,[]=>1
 | none,s::l=>(if s.site.isSome then unit 2048 * unit 2 else unit 2) * fee (s.time+1) l
theorem exact_fee (m : Trace q) (t : Mark) (j : Fin q) (n i : Nat) (k : Stamp) :
  price m j n i k=entryFee k (entries t m j n i):=by
 induction n generalizing i k with
 | zero=>cases k <;> rfl
 | succ n ih =>
  rw [price,ih,entries]
  cases action m i j <;> cases k <;> first | rfl | simp [rate,Rat.one_mul,record,next]
theorem rate_pos (i : Nat) (k : Stamp) (a : Action) : 0 < rate i k a:=by
 cases a <;> cases k <;> simp only [rate,siteRate] <;> first
  | exact Rat.mul_pos (hitFee_pos _) (unit_pos (by decide))
  | exact Rat.mul_pos (unit_pos (by decide)) (unit_pos (by decide))
  | exact unit_pos (by decide)
  | decide
end
end A156.G2.ClipBridge.Pop.Journal
end
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat}
def window (i : Nat):=decide (5 ≤ i∧i ≤ 10)
def tag (i : Nat) (k : Stamp) (a : Action) :=
 (k.isNone && window i && decide (a ≠ .quiet)).toNat
def tags (m : Trace q) (j : Fin q) : Nat→ Nat→ Stamp→ Nat
 | 0,_,_=>0
 | n+1,i,k=>tag i k (action m i j) + tags m j n (i+1) (next i k (action m i j))
def firstTag : Stamp→ List Step→ Nat
 | none,s::_=>(window s.time).toNat
 | _,_=>0
theorem exact_tag (m : Trace q) (t : Mark) (j : Fin q) (n i : Nat) (k : Stamp) :
  tags m j n i k=firstTag k (entries t m j n i):=by
 induction n generalizing i k with
 | zero=>cases k <;> rfl
 | succ n ih =>
  rw [tags,ih,entries]
  cases action m i j <;> cases k <;>
   simp [record,tag,next,Excursion.contact,firstTag]
theorem price_pos (m : Trace q) (j : Fin q) (n i : Nat) (k : Stamp) :
  0 < price m j n i k:=by
 induction n generalizing i k with
 | zero=>rw [price]; decide
 | succ n ih =>
  rw [price]
  exact Rat.mul_pos (rate_pos _ _ _) (ih _ _)
end
end A156.G2.ClipBridge.Pop.Journal
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat}
def sum : (n : Nat)→ (Fin n→ Nat)→ Nat
 | 0,_=>0
 | n+1,f=>f 0 + sum n (fun j=>f j.succ)
theorem arrange (a b c d : Rat) : (a*b)*(c*d)=(a*c)*(b*d):=by
 rw [Rat.mul_assoc,← Rat.mul_assoc b,Rat.mul_comm b c,Rat.mul_assoc,
  Rat.mul_assoc]
theorem power (r : Rat) (a b : Nat) : r^(a+b)=r^a*r^b:=by
 induction b with
 | zero=>rw [Rat.pow_zero,Rat.mul_one,Nat.add_zero]
 | succ b ih=>rw [← Nat.add_assoc,Rat.pow_succ,ih,Rat.pow_succ r b,Rat.mul_assoc]
theorem combine (a b : Fin q→ Rat) :
  product q (fun i=>a i * b i)=product q a * product q b:=by
 induction q with
 | zero=>rw [product,product,product,Rat.one_mul]
 | succ q ih =>
  simp only [product]
  rw [ih (fun i=>a i.succ) (fun i=>b i.succ)]
  exact arrange _ _ _ _
theorem combine_power (r : Rat) (a : Fin q→ Nat) :
  product q (fun i=>r^(a i))=r^(sum q a):=by
 induction q with
 | zero=>exact (Rat.pow_zero r).symm
 | succ q ih =>
  rw [product,ih (fun i=>a i.succ),sum,power]
theorem constants (r : Rat) (x : Group q) :
  product q (fun i=>if x i then r else 1)=r^(Outcomes.count x):=by
 induction q with
 | zero=>exact (Rat.pow_zero r).symm
 | succ q ih =>
  rw [product,ih (fun i=>x i.succ)]
  unfold Outcomes.count
  rw [RollCalls.tally,power]
  by_cases h : x 0 <;> simp [h,Rat.pow_zero,Rat.pow_succ,Rat.one_mul]
end
end A156.G2.ClipBridge.Pop.Journal
end
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat}
abbrev History (q : Nat):=Fin q→ Stamp
def singleCost (i : Nat) (k : Stamp) (a : Action) :=
 rate i k a * (5/4 : Rat)^(tag i k a)
def after (i : Nat) (w : History q) (a : Fin q→ Action) : History q :=
 fun j=>next i (w j) (a j)
def daily (i : Nat) (w : History q) (a : Fin q→ Action) :=
 product q (fun j=>singleCost i (w j) (a j))
def accounts (m : Trace q) (n i : Nat) (w : History q) :=
 product q (fun j=>price m j n i (w j)) *
  (5/4 : Rat)^sum q (fun j=>tags m j n i (w j))
def allIn (m : Trace q) (j : Fin q) (n i : Nat) (k : Stamp) :=
 price m j n i k * (5/4 : Rat)^(tags m j n i k)
theorem spread (m : Trace q) (n i : Nat) (w : History q) :
  accounts m n i w=product q (fun j=>allIn m j n i (w j)):=by
 unfold accounts allIn
 rw [← combine_power,combine (fun j=>price m j n i (w j))
  (fun j=>(5/4 : Rat)^(tags m j n i (w j)))]
theorem single_step (m : Trace q) (j : Fin q) (n i : Nat) (k : Stamp) :
  allIn m j (n+1) i k =
   singleCost i k (action m i j) * allIn m j n (i+1) (next i k (action m i j)):=by
 rw [allIn,price,tags,power,arrange]
 rfl
theorem first_day (m : Trace q) (n i : Nat) (w : History q) :
  accounts m (n+1) i w =
   daily i w (action m i) * accounts m n (i+1) (after i w (action m i)):=by
 rw [spread,spread]
 simp only [single_step,after,daily]
 exact combine (fun j=>singleCost i (w j) (action m i j))
  (fun j=>allIn m j n (i+1) (next i (w j) (action m i j)))
end
end A156.G2.ClipBridge.Pop.Journal
end
section
namespace A156.G2.ClipBridge.Pop.Journal
noncomputable section
open scoped Classical
open A156.Partition A156.Sampling A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
variable {q : Nat}
theorem single_nn (i : Nat) (k : Stamp) (a : Action) : 0 ≤ singleCost i k a :=
 Rat.mul_nonneg (Rat.le_of_lt (rate_pos _ _ _)) (Rat.pow_nonneg (by decide +kernel))
theorem daily_nn (i : Nat) (w : History q) (a : Fin q→ Action) : 0 ≤ daily i w a :=
 product_nonneg _ _ fun _=>single_nn _ _ _
theorem accounts_nn (m : Trace q) (n i : Nat) (w : History q) :
  0 ≤ accounts m n i w :=
 Rat.mul_nonneg (product_nonneg _ _ fun _=>Rat.le_of_lt (price_pos _ _ _ _ _))
  (Rat.pow_nonneg (by decide +kernel))
theorem finished (m : Trace q) (i : Nat) (w : History q) :
  accounts m 0 i w=1:=by
 rw [spread]
 have z (n : Nat) : product n (fun _=>1)=1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [product,ih,Rat.one_mul]
 simp only [allIn,price,tags,Rat.pow_zero,Rat.one_mul,z]
theorem result :
   (∀ (q : Nat) (m : Trace q) (H : Tape q) (t : Mark),ComesFrom m H t→
     ∀ j,holds (entries t m j 38 0) (H j)∧legal 0 (entries t m j 38 0) ∧
       price m j 38 0 (origin (m.active 0) j) =
         entryFee (origin (m.active 0) j) (entries t m j 38 0)) ∧
   (∀ (q : Nat) (m : Trace q) (n i : Nat) (w : History q),
     accounts m (n+1) i w =
       daily i w (action m i) * accounts m n (i+1) (after i w (action m i))) :=
 ⟨fun _ _ _ _ h j => ⟨accurate h j (by decide),ordered _ _ _ (by decide) 0 (by decide),
     exact_fee _ _ _ _ _ _⟩,fun _=>first_day⟩
end
end A156.G2.ClipBridge.Pop.Journal
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat}
def other (a : Nat):=if a < 2053 then a + 2053 else a - 2053
def rawFor (t : Mark) (b : Bool):=if b then other (start t) else start t
theorem residue (t : Mark) (b : Bool) : rawFor t b % 2053=start t % 2053:=by
 cases b
 · rfl
 · change other _ % 2053=_
   unfold other
   split <;> omega
theorem raw_eq (t : Mark) (b : Bool) : rawFor t b=start t ↔ b=false:=by
 cases b
 · simp [rawFor]
 · simp only [rawFor,if_true,Bool.true_eq_false,iff_false,other]
   split <;> omega
theorem owner (x : Path p) : (cursor x).owner < owners p:=x.1.isLt
theorem address (x : Path p) : start (cursor x) < Uptake.divisor p:=by
 have a:=owner x
 unfold start Uptake.divisor
 omega
theorem same_start (x : Mark) : x.site 0=start x % 2053:=x.start
theorem two (a x : Path p) (v : (cursor x).site 0=(cursor a).site 0)
  (h : start (cursor x) ≠ start (cursor a)) :
  Uptake.divisor p=4096∧start (cursor x)=other (start (cursor a)):=by
 rw [same_start,same_start] at v
 have b:=address a
 have c:=address x
 have k:=Uptake.cases_d p
 unfold other
 split <;> omega
end
end A156.G2.ClipBridge.Pop.Landing
end
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}
def off (p : Position) (t : Mark) : List Step→ Ticket p
 | []=>idleSlot p t
 | s::l=>sideSlot p t s.time (s.site.getD 0) s.bit l
theorem off_valid (w : t.owner < owners p) (h : ¬m.active 0 j) :
  Sound t (off p t (entries t m j 38 0)):=by
 have a:=Journal.ordered t m j (n:=38) (i:=0) (by decide) 0 (by decide)
 cases e : entries t m j 38 0 with
 | nil=>exact idle_valid _ _
 | cons s l =>
  rw [e] at a
  obtain ⟨y,f,g⟩:=Journal.first h e
  rw [off,f]
  exact side_valid p w a.2.1 g _ a.2.2
theorem off_test (x : Path p) (h : ¬m.active 0 j) (a : start (cursor x) ≠ start t)
  (u : holds (entries t m j 38 0) (cursor x)) :
  (off p t (entries t m j 38 0)).test x:=by
 cases e : entries t m j 38 0 with
 | nil =>
  rw [e] at u
  exact ⟨a,u⟩
 | cons s l =>
  obtain ⟨y,f,_⟩:=Journal.first h e
  rw [e] at u
  have z : Excursion.contact s.time (s.site.getD 0) s.bit=s:=by
   cases s
   simp only at f
   simp [f,Excursion.contact]
  exact ⟨a,by rw [z]; exact u⟩
theorem off_bill (p : Position) (h : ¬m.active 0 j) (t : Mark) :
  (off p t (entries t m j 38 0)).bill=entryFee none (entries t m j 38 0):=by
 cases e : entries t m j 38 0 with
 | nil=>rfl
 | cons s l =>
  obtain ⟨_,f,_⟩:=Journal.first h e
  rw [entryFee,f]
  rfl
end
end A156.G2.ClipBridge.Pop.Landing
end
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat} {t : Mark} {m : Trace q} {j : Fin q}
abbrev Choice (q : Nat):=Fin q→ Bool
def allowed (p : Position) (x : Group q) (b : Choice q) :=
 ∀ j,b j→ x j∧Uptake.divisor p=4096
def tickets (p : Position) (t : Mark) (m : Trace q) (b : Choice q) (j : Fin q) :=
 if m.active 0 j then startSlot p t (rawFor t (b j)) (entries t m j 38 0)
 else off p t (entries t m j 38 0)
theorem sound (w : t.owner < owners p) (m : Trace q) (b : Choice q) (j : Fin q) :
   Sound t (tickets p t m b j):=by
 rw [tickets]
 split
 · exact start_valid p _ (Journal.ordered t m j (by decide) 0 (by decide)) (residue t _)
 next h=>exact off_valid w h
theorem bill (p : Position) (t : Mark) (m : Trace q) (b : Choice q) (j : Fin q) :
   (tickets p t m b j).bill =
     (if m.active 0 j then LeafPair.base p else 1) *
       Journal.price m j 38 0 (origin (m.active 0) j):=by
 rw [tickets,origin,exact_fee _ t]
 split
 · rfl
 next h=>rw [Rat.one_mul,off_bill p h]
theorem amount_eq (p : Position) (t : Mark) (m : Trace q) (b : Choice q) :
  amount (tickets p t m b) =
   LeafPair.base p ^ Outcomes.count (m.active 0) *
    product q (fun j=>Journal.price m j 38 0 (origin (m.active 0) j)):=by
 simp only [amount,bill]
 rw [Journal.combine (fun i=>if m.active 0 i then LeafPair.base p else 1)
  (fun i=>Journal.price m i 38 0 (origin (m.active 0) i)),Journal.constants]
end
end A156.G2.ClipBridge.Pop.Landing
end
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat} {m : Trace q}
def routes (H : Fin q→ Path p) : Tape q:=fun i=>cursor (H i)
def same_site (a : Path p) (H : Fin q→ Path p) (m : Trace q) :=
 ComesFrom m (routes H) (cursor a)
theorem assignments {a : Path p} {H : Fin q→ Path p} (c : same_site a H m) :
    ∃ b : Choice q,allowed p (m.active 0) b∧tests (tickets p (cursor a) m b) H:=by
  let b : Choice q := fun i => decide (m.active 0 i ∧
    start (cursor (H i)) ≠ start (cursor a))
  have same (i : Fin q) :
      m.active 0 i ↔ (cursor (H i)).site 0=(cursor a).site 0:=by
    rw [c.current 0 (by decide)]
    rfl
  refine ⟨b,?_,?_⟩
  · intro j h
    obtain ⟨s,g⟩:=of_decide_eq_true h
    exact ⟨s,(two a _ ((same j).mp s) g).1⟩
  · intro j
    have r:=accurate c j (i:=0) (n:=38) (by decide)
    rw [tickets]
    split
    next h =>
      refine ⟨?_,r⟩
      by_cases k : start (cursor (H j))=start (cursor a)
      · simp [Excursion.raw,b,k,rawFor]
      · have d : b j=true:=decide_eq_true ⟨h,k⟩
        rw [d]
        exact (two a _ ((same j).mp h) k).2
    next h =>
      apply off_test _ h _ r
      intro g
      exact h ((same j).mpr (by rw [same_start,same_start,g]))
end
end A156.G2.ClipBridge.Pop.Landing
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {q : Nat}
def exactN : Band→ Nat
 | .exactLeaf=>1
 | _=>0
def otherN : Band→ Nat
 | .relative _=>1
 | _=>0
def earlyN : Band→ Nat
 | .relative b=>b.toNat
 | _=>0
theorem tally (a : Fin q→ Band) :
  (Uptake.numbers q a).exacts=Journal.sum q (fun i=>exactN (a i)) ∧
  (Uptake.numbers q a).others=Journal.sum q (fun i=>otherN (a i)) ∧
  (Uptake.numbers q a).earlier=Journal.sum q (fun i=>earlyN (a i)):=by
 induction q with
 | zero=>exact ⟨rfl,rfl,rfl⟩
 | succ q ih =>
  obtain ⟨x,y,z⟩:=ih (Parcel.rest a)
  rw [Uptake.numbers]
  unfold Uptake.Totals.others at *
  simp only [Journal.sum]
  unfold Parcel.rest at *
  cases a 0 with
  | relative b =>
   cases b <;>
    simp only [Uptake.plusOne,exactN,otherN,earlyN,Bool.toNat_true,Bool.toNat_false] at * <;>
    omega
  | _ =>
   simp only [Uptake.plusOne,exactN,otherN,earlyN] at * <;> omega
theorem groups (x : Group q) :
  Journal.sum q (fun i=>if x i then 1 else 0)=Outcomes.count x:=by
 induction q with
 | zero=>rfl
 | succ q ih =>
  rw [Journal.sum,ih (fun i=>x i.succ)]
  unfold Outcomes.count
  rw [RollCalls.tally]
theorem opposite (x : Group q) : Outcomes.count (fun i => ¬x i)=q - Outcomes.count x:=by
 have z (n : Nat) (v : Group n) :
   Outcomes.count (fun i => ¬v i) + Outcomes.count v=n:=by
  unfold Outcomes.count
  induction n with
  | zero=>rfl
  | succ n ih =>
   have y:=ih (fun i=>v i.succ)
   simp only [RollCalls.tally]
   by_cases g : v 0 <;> simp [g] <;> omega
 have h:=z q x
 omega
end
end A156.G2.ClipBridge.Pop.Landing
end
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {q : Nat}
def actual (x : Group q) (b : Choice q) : Group q:=fun j=>x j∧b j=false
theorem one (p : Position) (t : Mark) (m : Trace q) (b : Choice q) (j : Fin q) :
   let s:=schedule (tickets p t m b) j
   exactN s=(if actual (m.active 0) b j then 1 else 0) ∧
   otherN s=(if ¬m.active 0 j then 1 else 0) ∧
   earlyN s=tags m j 38 0 (origin (m.active 0) j):=by
 dsimp only [schedule]
 rw [tickets,origin,exact_tag _ t]
 by_cases h : m.active 0 j
 · cases y : b j <;>
     simp [startSlot,h,raw_eq,exactN,actual,y,otherN,earlyN,firstTag]
 · rw [if_neg h,if_neg h]
   cases e : entries t m j 38 0 with
   | nil =>
     simp [off,idleSlot,exactN,actual,h,otherN,earlyN,firstTag]
   | cons s l =>
     simp [off,sideSlot,exactN,actual,h,otherN,earlyN,firstTag,hot,Journal.window]
theorem classified (p : Position) (t : Mark) (m : Trace q) (b : Choice q) :
  let v:=Uptake.numbers q (schedule (tickets p t m b))
  v.exacts=Outcomes.count (actual (m.active 0) b) ∧
  v.others=q - Outcomes.count (m.active 0) ∧
  v.earlier=Journal.sum q (fun j=>tags m j 38 0 (origin (m.active 0) j)):=by
 dsimp only
 obtain ⟨a,d,e⟩:=tally (schedule (tickets p t m b))
 rw [a,d,e,← opposite]
 simp only [(one p t m b _).1,(one p t m b _).2.1,(one p t m b _).2.2,groups,true_and,and_true]
 rw [← groups]
 congr 2
 funext i
 congr 1 <;> apply Subsingleton.elim
end
end A156.G2.ClipBridge.Pop.Landing
end
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {q : Nat}
def entryPrice (p : Position) (x : Group q) (b : Choice q) :=
 LeafPair.base p ^ Outcomes.count x *
  Uptake.rate (Uptake.divisor p) (Outcomes.count (actual x b)) (q-Outcomes.count x)
def totalPath (m : Trace q):=accounts m 38 0 (origin (m.active 0))
theorem premium (n : Nat) : Uptake.premium n=(5/4 : Rat)^n:=by
 induction n with
 | zero=>decide +kernel
 | succ n ih=>rw [Uptake.premium_succ,ih,Rat.pow_succ,Rat.mul_comm]
theorem rate_nn (d m n : Nat) : 0 ≤ Uptake.rate d m n :=
 Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (unit_pos (Nat.two_pow_pos 64)))
theorem entry_nn (p : Position) (x : Group q) (b : Choice q) : 0 ≤ entryPrice p x b :=
 Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt (base_pos p))) (rate_nn _ _ _)
theorem path_nn (m : Trace q) : 0 ≤ totalPath m:=accounts_nn _ _ _ _
theorem pricing (p : Position) (t : Mark) (m : Trace q) (b : Choice q) :
  let C:=tickets p t m b
  amount C * Uptake.charge p (Uptake.numbers q (schedule C)) =
   entryPrice p (m.active 0) b * totalPath m:=by
 dsimp only
 obtain ⟨a,c,d⟩:=classified p t m b
 rw [amount_eq,Uptake.charge,a,c,d,premium,arrange]
 rfl
end
end A156.G2.ClipBridge.Pop.Landing
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat} {a : Path p} {H : Fin q→ Path p} {m : Trace q}
def drawn (H : Fin q→ Path p) (w : Fin (q+1)→ Ink) : Tape q :=
 fun j=>write p (H j) (w j.succ)
def meets (a : Path p) (H : Fin q→ Path p) (w : Fin (q+1)→ Ink) :=
 Direct (drawn H w) (write p a (w 0))
theorem untouched {w : Fin (q+1)→ Ink}
    (c : ComesFrom m (drawn H w) (write p a (w 0))) : same_site a H m:=by
  constructor
  · intro i v
    rw [c.current i v]
    funext j
    simp only [Outcomes.together,drawn,routes,(same_route _ _).2.2.1]
  · intro i v
    have h:=c.side i v
    cases e : m.keys i with
    | pass | internal=>trivial
    | external j b =>
      rw [e] at h
      simp only [Outcomes.source,supplier,drawn,routes,(same_route _ _).2.2.1,
        (same_route _ _).2.2.2] at h ⊢
      exact h
def rankTest (m : Trace q):=Loom.requires (RollCalls.schedule (rows m))
def captured (a : Path p) (m : Trace q) (b : Choice q)
  (H : Fin q→ Path p) (w : Fin (q+1)→ Ink) :=
 tests (tickets p (cursor a) m b) H∧rootOK a H w∧rankTest m (Parcel.residues w)
theorem covered {w : Fin (q+1)→ Ink} (h : meets a H w) :
    ∃ m : Trace q,Allowed m∧same_site a H m∧RollCalls.Admissible (rows m) ∧
      ∃ b : Choice q,allowed p (m.active 0) b∧captured a m b H w:=by
  obtain ⟨m,v,c,d⟩:=full_trace h
  have e:=untouched c
  have u:=legal_series v c
  obtain ⟨b,l,s⟩:=assignments e
  refine ⟨m,v,e,u,b,l,s,h.2.1,?_⟩
  exact (Loom.agree _ _ _ w).mp (RollCalls.converted u d)
end
end A156.G2.ClipBridge.Pop.Landing
end
section
namespace A156.G2.ClipBridge.Pop.Landing
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Journal
open A156.G2.ClipBridge.Pop.Parcel
open A156.G2.ClipBridge.Pop.LeafPair
variable {p : Position} {q : Nat}
def walk (m : Trace q):=totalPath m * RollCalls.total (rows m)
def specific (a : Path p) (m : Trace q) (b : Choice q) :=
 ((traces p).iid q).run fun H=>(paints.iid (q+1)).prob (captured a m b H)
theorem bound (a : Path p) (m : Trace q) (b : Choice q) (v : q ≤ 64)
  (h : RollCalls.Admissible (rows m)) :
  specific a m b ≤ entryPrice p (m.active 0) b * walk m:=by
 have z:=Uptake.result p q a (tickets p (cursor a) m b) (rankTest m) v
  (sound (owner a) m b)
 have e:=pricing p (cursor a) m b
 dsimp only at e
 rw [e] at z
 rw [walk,← Rat.mul_assoc,← RollCalls.total_eq h]
 exact Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left
  (Loom.result q _ (RollCalls.schedule_ok h))
  (Rat.mul_nonneg (entry_nn _ _ _) (path_nn _)))
theorem result :
  (∀ (p : Position) (q : Nat) (a : Path p) (H : Fin q→ Path p) (w : Fin (q+1)→ Ink),
   meets a H w→ ∃ m : Trace q,Allowed m∧same_site a H m ∧
    RollCalls.Admissible (rows m) ∧
    ∃ b : Choice q,allowed p (m.active 0) b∧captured a m b H w) ∧
  (∀ (p : Position) (q : Nat) (a : Path p) (m : Trace q) (b : Choice q),
   q ≤ 64→ RollCalls.Admissible (rows m)→
    specific a m b ≤ entryPrice p (m.active 0) b * walk m) :=
 ⟨fun _ _ _ _ _=>covered,fun _ _=>bound⟩
end
end A156.G2.ClipBridge.Pop.Landing
end
end
section
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
variable {A B C : Type} {μ : Mean A} {P Q R : A→ Prop} {x y : Rat}
theorem plus (h : ∀ a,P a→ Q a∨R a)
  (u : μ.prob Q ≤ x) (v : μ.prob R ≤ y) : μ.prob P ≤ x + y:=by
 refine Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.mpr u) (Rat.add_le_add_left.mpr v))
 rw [Mean.prob,Mean.prob,Mean.prob,← Mean.add]
 apply μ.mono
 intro a
 have g:=h a
 by_cases b : P a <;> by_cases c : Q a <;> by_cases d : R a <;>
  simp [ind,b,c,d] at g ⊢ <;> decide +kernel
theorem via (h : ∀ a,P a→ Q a) (u : μ.prob Q ≤ x) : μ.prob P ≤ x :=
 Rat.le_trans (RollCalls.dominated μ h) u
def covers (admitIndex : B→ Prop) (f : B→ Rat) (amount : Rat) :=
 ∀ (A : Type) (μ : Mean A) (P : B→ A→ Prop),
  (∀ b,admitIndex b→ μ.prob (P b) ≤ f b)→
  μ.prob (fun a => ∃ b,admitIndex b∧P b a) ≤ amount
theorem apply_cover {I : B→ Prop} {f : B→ Rat} {c : Rat} (w : covers I f c)
    (F : B→ A→ Prop) (h : ∀ a,P a→ ∃ b,I b∧F b a)
    (u : ∀ b,I b→ μ.prob (F b) ≤ f b) : μ.prob P ≤ c :=
  via h (w A μ F u)
end
end A156.G2.ClipBridge.Pop.TraceSum
end
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
variable {q : Nat}
def tail {A : Type} (x : Fin (q+1)→ A):=fun i : Fin q=>x i.succ
def push {A : Type} (b : A) (s : Fin q→ A) : Fin (q+1)→ A:=Fin.cases b s
theorem rebuilt {A : Type} (b : Fin (q+1)→ A) : push (b 0) (tail b)=b:=by
  funext i
  cases i using Fin.cases <;> rfl
theorem join (p : Position) (x : Group (q+1)) (b : Bool) (v : Choice q) :
  allowed p x (push b v) ↔
   (b→ x 0∧Uptake.divisor p=4096)∧allowed p (tail x) v:=by
 rw [allowed,Fin.forall_fin_succ]
 rfl
theorem counted (x : Group (q+1)) :
  Outcomes.count x=(if x 0 then 1 else 0) + Outcomes.count (tail x):=by
 rw [Outcomes.count,RollCalls.tally]
 rfl
theorem total_cons (x : Group (q+1)) (b : Bool) (v : Choice q) :
  Outcomes.count (actual x (push b v)) =
   (if x 0∧b=false then 1 else 0) + Outcomes.count (actual (tail x) v):=by
 rw [counted]
 simp only [push,actual,Fin.cases_zero]
 congr 2 <;> apply Subsingleton.elim
def fold (both : Prop) (f : Nat→ Rat) : Nat→ Nat→ Rat
 | 0,k=>f k
 | m+1,k=>if both then fold both f m (k+1) + fold both f m k
  else fold both f m (k+1)
end
end A156.G2.ClipBridge.Pop.TraceSum
end
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
variable {q : Nat}
theorem alias_bound (p : Position) (x : Group q) (f : Nat→ Rat) (k : Nat) :
   covers (allowed p x) (fun b=>f (k + Outcomes.count (actual x b)))
     (fold (Uptake.divisor p=4096) f (Outcomes.count x) k):=by
 induction q generalizing k with
 | zero =>
   intro A μ P h
   let b : Choice 0:=fun i=>Fin.elim0 i
   have ok : allowed p x b:=fun i=>Fin.elim0 i
   apply via _ (h b ok)
   rintro a ⟨v,_,z⟩
   have u : v=b:=by funext i; exact Fin.elim0 i
   exact u ▸ z
 | succ q ih =>
   intro A μ P h
   let F (b : Bool) (a : A) := ∃ v,allowed p (tail x) v∧P (push b v) a
   let G:=fold (Uptake.divisor p=4096) f (Outcomes.count (tail x))
   have part (b : Bool) (l : b→ x 0∧Uptake.divisor p=4096) :
       μ.prob (F b) ≤ G (k + (if x 0∧b=false then 1 else 0)):=by
     apply ih (tail x) _ A μ (fun v=>P (push b v))
     intro v a
     dsimp only
     rw [Nat.add_assoc,← total_cons]
     exact h _ ((join p x b v).mpr ⟨l,a⟩)
   have z:=part false (by simp)
   have split0 (a : A) (w : ∃ v,allowed p x v∧P v a) :
       F false a∨(x 0∧Uptake.divisor p=4096)∧F true a:=by
     obtain ⟨v,d,u⟩:=w
     have e:=(join p x (v 0) (tail v)).mp (by rwa [rebuilt])
     have r : F (v 0) a:=⟨tail v,e.2,by rwa [rebuilt]⟩
     cases g : v 0
     · exact .inl (g ▸ r)
     · exact .inr ⟨e.1 g,g ▸ r⟩
   rw [counted]
   by_cases e : x 0
   · rw [if_pos e,Nat.add_comm 1,fold]
     simp only [e,and_self,if_true] at z
     split
     next u =>
       have y:=part true (fun _=>⟨e,u⟩)
       simp only [Bool.true_eq_false,and_false,if_false,Nat.add_zero] at y
       exact plus (fun a w=>(split0 a w).imp_right And.right) z y
     next u=>exact via (fun a w=>(split0 a w).resolve_right (fun g=>u g.1.2)) z
   · rw [if_neg e,Nat.zero_add]
     simp only [e,false_and,if_false,Nat.add_zero] at z
     exact via (fun a w=>(split0 a w).resolve_right (fun g=>e g.1.1)) z
end
end A156.G2.ClipBridge.Pop.TraceSum
end
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
variable {q : Nat}
theorem fold_mul (v : Prop) (f : Nat→ Rat) (a b : Rat) (d k : Nat) :
   fold v (fun m=>a * f m * b) d k=a * fold v f d k * b:=by
 induction d generalizing k with
 | zero=>rfl
 | succ n ih =>
   simp only [fold]
   split
   · rw [ih,ih,Rat.mul_add,Rat.add_mul]
   · exact ih _
theorem fold_nn (v : Prop) (f : Nat→ Rat) (h : ∀ i,0 ≤ f i) (d k : Nat) :
   0 ≤ fold v f d k:=by
 induction d generalizing k with
 | zero=>exact h _
 | succ n ih =>
   rw [fold]
   split
   · exact Rat.add_nonneg (ih _) (ih _)
   · exact ih _
def basePrice (p : Position) (q d : Nat) :=
 LeafPair.base p ^ d *
  fold (Uptake.divisor p=4096)
   (fun k=>Uptake.rate (Uptake.divisor p) k (q-d)) d 0
theorem base_nn (p : Position) (q d : Nat) : 0 ≤ basePrice p q d :=
 Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt (LeafPair.base_pos p)))
  (fold_nn _ _ (fun _=>rate_nn _ _ _) _ _)
theorem combine (p : Position) (x : Group q) (u : Rat) :
  covers (allowed p x) (fun b=>entryPrice p x b * u)
   (basePrice p q (Outcomes.count x) * u):=by
 let f:=fun k=>Uptake.rate (Uptake.divisor p) k (q-Outcomes.count x)
 have a:=alias_bound p x (fun k=>LeafPair.base p ^ Outcomes.count x * f k * u) 0
 rw [fold_mul] at a
 simp only [Nat.zero_add] at a
 exact a
end
end A156.G2.ClipBridge.Pop.TraceSum
end
end
section
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
variable {q : Nat} {H : Tape q} {t : Mark} {m : Trace q}
def trim (m : Trace q) : Trace q :=
 ⟨fun i=>if i ≤ 38 then m.active i else vacant,
  fun i=>if i < 38 then m.keys i else .pass⟩
def short (m : Trace q) :=
 (∀ i,38 < i→ m.active i=vacant)∧(∀ i,38 ≤ i→ m.keys i = .pass)
def feasible (m : Trace q) :=
 short m∧Allowed m ∧ ∃ (H : Tape q) (t : Mark),ComesFrom m H t
theorem trimmed (m : Trace q) : short (trim m) :=
 ⟨fun i h=>if_neg (by omega : ¬i ≤ 38),fun i h=>if_neg (by omega : ¬i < 38)⟩
theorem trim_ok (h : Allowed m) : Allowed (trim m):=by
 constructor
 · intro i e
   simp only [trim,if_pos (Nat.le_of_lt e),if_pos e,
     if_pos (show i+1 ≤ 38 from e)]
   exact h.1 i e
 · simpa [trim] using h.2
theorem from_trim (h : ComesFrom m H t) : ComesFrom (trim m) H t:=by
 constructor
 · intro i e
   simp only [trim,if_pos e,h.current i e]
 · intro i e
   simp only [trim,if_pos e]
   exact h.side i e
theorem read_trim (h : RollCalls.observed (rows m) H t) :
   RollCalls.observed (rows (trim m)) H t:=by
 constructor
 · intro i e
   have k : rows (trim m) i=rows m i:=by
     simp only [rows,trim,if_pos e,if_pos (Nat.le_of_lt e)]
   rw [k]
   exact h.1 i e
 · simpa [rows,trim] using h.2
theorem admissible (h : feasible m) : RollCalls.Admissible (rows m):=by
 obtain ⟨_,g,H,t,u⟩:=h
 exact legal_series g u
end
end A156.G2.ClipBridge.Pop.TraceSum
end
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
variable {p : Position} {q : Nat}
abbrev Trial (p : Position) (q : Nat):=(Fin q→ Path p) × (Fin (q+1)→ Ink)
def trials (p : Position) (q : Nat) : Mean (Trial p q) :=
 joint ((traces p).iid q) (paints.iid (q+1))
def directAt (a : Path p) (z : Trial p q):=Landing.meets a z.1 z.2
def occurrence (a : Path p) (m : Trace q) (z : Trial p q) :=
 ∃ b,allowed p (m.active 0) b∧captured a m b z.1 z.2
def charge (p : Position) (m : Trace q) :=
 basePrice p q (Outcomes.count (m.active 0)) * Landing.walk m
theorem per_trace (a : Path p) (v : q ≤ 64) (m : Trace q) (h : feasible m) :
  (trials p q).prob (occurrence a m) ≤ charge p m :=
 combine p _ (Landing.walk m) _ (trials p q)
  (fun b z=>captured a m b z.1 z.2)
  (fun b _=>Landing.bound a m b v (admissible h))
theorem represents (a : Path p) (z : Trial p q) (h : directAt a z) :
  ∃ m : Trace q,feasible m∧occurrence a m z:=by
 obtain ⟨m,r,c,u⟩:=full_trace h
 have e : same_site a z.1 (trim m):=untouched (from_trim c)
 have f : feasible (trim m):=⟨trimmed _,trim_ok r,_,_,from_trim c⟩
 obtain ⟨b,l,s⟩:=assignments e
 refine ⟨trim m,f,b,l,s,h.2.1,?_⟩
 exact (Loom.agree _ _ _ z.2).mp (RollCalls.converted (admissible f) (read_trim u))
theorem fixed (a : Path p) (v : q ≤ 64) {r : Rat}
    (h : covers feasible (charge (q:=q) p) r) :
    (trials p q).prob (directAt a) ≤ r :=
  apply_cover h (occurrence a) (represents a) (per_trace a v)
end
end A156.G2.ClipBridge.Pop.TraceSum
end
section
namespace A156.G2.ClipBridge.Pop.TraceSum
noncomputable section
open scoped Classical
open A156.Tail A156.Partition A156.Sampling
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.Landing
open A156.C4 (Owner)
theorem average (g : Owner) (q : Nat) :
  localMean g q =
   (traces (rep g)).run fun a=>(trials (rep g) q).prob (directAt a):=by
 rw [all_marks]
 simp only [Mean.iid,Mean.bind,Mean.point,Mean.prob,trials,joint,directAt,
  Landing.meets,approves,applyAt,Fin.cases_zero,Fin.cases_succ]
 rfl
def sufficesAt (p : Position) (q : Nat) (r : Rat) :=
 covers feasible (charge (q:=q) p) r
theorem result :
  ∀ (g : Owner) (q : Nat) (r : Rat),q ≤ 64→
   sufficesAt (rep g) q r→ localMean g q ≤ r :=
 fun g q r v h=>by
  rw [average]
  rw [← (traces (rep g)).const r]
  exact (traces (rep g)).mono fun a=>fixed a v h
end
end A156.G2.ClipBridge.Pop.TraceSum
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RatioCost
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
variable {n d a b m k i j t r : Nat} {x y : Rat}
def base : Nat:=2^56
end
end A156.G2.ClipBridge.Pop.RatioCost
end
section
namespace A156.G2.ClipBridge.Pop.RatioCost
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
variable {n d a b m k i j t r : Nat} {x y : Rat}
end
end A156.G2.ClipBridge.Pop.RatioCost
end
section
namespace A156.G2.ClipBridge.Pop.RatioCost
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.Excursion (unit unit_pos)
end
end A156.G2.ClipBridge.Pop.RatioCost
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Ledger
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.RatioCost (base)
variable {i m l n j b a d t q r : Nat} {h : List Nat}
variable {x : Rat}
def scale : Nat:=32^7
end
end A156.G2.ClipBridge.Pop.Ledger
end
section
namespace A156.G2.ClipBridge.Pop.Ledger
noncomputable section
open scoped Classical
open A156.G2.ClipBridge.Pop.RatioCost (base)
variable {i m l n j b a d t q r : Nat} {h : List Nat}
variable {x : Rat}
def rank : Nat:=2^64
def whole : Nat:=base*(scale*rank)
end
end A156.G2.ClipBridge.Pop.Ledger
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
def width : Nat:=288
def radix : Nat:=2^width
def guardBit : Nat:=2^287
def ones (n : Nat) : Nat:=(1 <<< n) - 1
theorem mask (n : Nat) : ones n=2^n-1:=by
 rw [ones,Nat.shiftLeft_eq,Nat.one_mul]
theorem pos : 0 < radix:=by decide +kernel
theorem big : 1 < radix:=by decide +kernel
theorem double : radix=2*guardBit:=by decide +kernel
def digit (x k : Nat):=x / radix^k % radix
def low (x n : Nat):=x &&& ones (width*n)
def up (x n : Nat):=x <<< (width*n)
def down (x n : Nat):=x >>> (width*n)
theorem low_eq (x n : Nat) : low x n=x % radix^n:=by
 rw [low,mask,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul,radix]
theorem up_eq (x n : Nat) : up x n=x * radix^n:=by
 rw [up,Nat.shiftLeft_eq,Nat.pow_mul,radix]
theorem down_eq (x n : Nat) : down x n=x / radix^n:=by
 rw [down,Nat.shiftRight_eq_div_pow,Nat.pow_mul,radix]
theorem range (x k : Nat) : digit x k < radix:=Nat.mod_lt _ pos
theorem here (x : Nat) : digit x 0=x % radix:=by
 rw [digit,Nat.pow_zero,Nat.div_one]
theorem there (x k : Nat) : digit x (k+1)=digit (x/radix) k:=by
 rw [digit,digit,Nat.pow_succ',Nat.div_div_eq_div_mul]
theorem split_at (x : Nat) : x % radix + radix*(x/radix)=x :=
 Nat.mod_add_div x radix
theorem first (h : x < radix) (y : Nat) : digit (x+radix*y) 0=x:=by
 rw [here,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem more (h : x < radix) (y k : Nat) :
  digit (x+radix*y) (k+1)=digit y k:=by
 rw [there,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add]
theorem count (x k : Nat) : digit x k=x % radix^(k+1) / radix^k:=by
 rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
 rfl
theorem below (h : k < n) (x : Nat) : digit (low x n) k=digit x k:=by
 rw [low_eq,count,count x,Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow radix h)]
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
theorem heaps (x y : Nat) :
  x+y=(x%radix+y%radix) + radix*(x/radix+y/radix):=by
 rw [Nat.mul_add,Nat.add_add_add_comm,split_at,split_at]
theorem add (g : ∀ j,j ≤ k→ digit x j + digit y j < radix) :
  digit (x+y) k=digit x k + digit y k:=by
 induction k generalizing x y with
 | zero =>
  have z:=g 0 (Nat.le_refl _)
  rw [here,here] at z
  rw [heaps,first z,here,here]
 | succ k ih =>
  have z:=g 0 (Nat.zero_le _)
  rw [here,here] at z
  rw [heaps,more z,there,there]
  apply ih
  intro j b
  rw [← there,← there]
  exact g _ (by omega)
theorem pieces (a x : Nat) :
  a*x=a*(x%radix) + radix*(a*(x/radix)):=by
 rw [Nat.mul_left_comm radix a,← Nat.mul_add,split_at]
theorem mul (g : ∀ j,j ≤ k→ a*digit x j < radix) :
  digit (a*x) k=a*digit x k:=by
 induction k generalizing x with
 | zero =>
  have z:=g 0 (Nat.le_refl _)
  rw [here] at z
  rw [pieces,first z,here]
 | succ k ih =>
  have z:=g 0 (Nat.zero_le _)
  rw [here] at z
  rw [pieces,more z,there]
  apply ih
  intro j b
  rw [← there]
  exact g _ (by omega)
theorem right (g : ∀ j,j ≤ k→ digit x j*a < radix) :
  digit (x*a) k=digit x k*a:=by
 rw [Nat.mul_comm,Nat.mul_comm (digit x k)]
 apply mul
 intro j b
 rw [Nat.mul_comm]
 exact g j b
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
theorem parts (h : y ≤ x) (t : y%radix ≤ x%radix) :
  x-y=(x%radix-y%radix) + radix*(x/radix-y/radix):=by
 have g:=Nat.mul_le_mul_left radix (Nat.div_le_div_right (c:=radix) h)
 rw [Nat.mul_sub]
 have a:=split_at x
 have b:=split_at y
 omega
theorem sub (v : y ≤ x) (g : ∀ j,j ≤ k→ digit y j ≤ digit x j) :
  digit (x-y) k=digit x k - digit y k:=by
 have t : ∀ a b,a%radix-b%radix < radix:=fun a b =>
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ pos)
 induction k generalizing x y with
 | zero =>
  have z:=g 0 (Nat.le_refl _)
  rw [here,here] at z
  rw [parts v z,first (t x y),here,here]
 | succ k ih =>
  have z:=g 0 (Nat.zero_le _)
  rw [here,here] at z
  rw [parts v z,more (t x y),there,there]
  apply ih (Nat.div_le_div_right v)
  intro j b
  rw [← there,← there]
  exact g _ (by omega)
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
theorem down_at (x n k : Nat) : digit (down x n) k=digit x (n+k):=by
 rw [down_eq,digit,digit,Nat.div_div_eq_div_mul,Nat.pow_add]
theorem band (x y k : Nat) :
  digit (x &&& y) k=digit x k &&& digit y k:=by
 simp only [digit,radix,← Nat.pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
theorem bxor (x y k : Nat) :
  digit (x ^^^ y) k=digit x k ^^^ digit y k:=by
 simp only [digit,radix,← Nat.pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
theorem all_bits (h : x < radix) : x &&& (radix-1)=x:=by
 rw [radix,Nat.and_two_pow_sub_one_eq_mod]
 exact Nat.mod_eq_of_lt h
theorem take_bits (h : r ≤ width) (x k : Nat) :
  digit (x >>> r) k % 2^(width-r)=digit x k / 2^r:=by
 have a : 2^(width-r) ∣ radix:=Nat.pow_dvd_pow _ (by omega)
 rw [digit,digit,Nat.mod_mod_of_dvd _ a,Nat.shiftRight_eq_div_pow,
  Nat.div_div_eq_div_mul,Nat.mul_comm (2^r),← Nat.div_div_eq_div_mul,
  ← Nat.mod_mul_right_div_self,← Nat.pow_add,Nat.add_sub_of_le h]
 rfl
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
def period (p n : Nat):=ones (width*(p*n)) / ones (width*p)
def tile (p n x : Nat):=period p n * x
def poly (b : Nat) : Nat→ Nat
 | 0=>0
 | n+1=>1 + b * poly b n
theorem poly_mul (v : 1 < b) (n : Nat) :
  poly b n * (b-1)=b^n-1:=by
 induction n with
 | zero=>simp [poly]
 | succ n ih =>
  rw [poly,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih,Nat.mul_sub,Nat.mul_one,Nat.pow_succ']
  have e:=Nat.le_mul_of_pos_right b (Nat.pow_pos (by omega : 0 < b) (n:=n))
  omega
theorem period_eq (v : 0 < a) (n : Nat) : period a n=poly (radix^a) n:=by
 have g : 1 < radix^a:=by simpa using Nat.pow_lt_pow_right big v
 rw [period,mask,mask,Nat.pow_mul,Nat.pow_mul 2 width,Nat.pow_mul]
 exact Nat.div_eq_of_eq_mul_left (by omega : 0 < radix^a-1) (poly_mul g n).symm
theorem tile_more (v : 0 < a) (n x : Nat) :
  tile a (n+1) x=x + radix^a * tile a n x:=by
 rw [tile,tile,period_eq v,period_eq v,poly,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
theorem append (g : x < radix^a) (y : Nat) (h : k < a) :
  digit (x+radix^a*y) k=digit x k:=by
 rw [← below h,low_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g]
theorem carry (g : x < radix^a) (y k : Nat) :
  digit (x+radix^a*y) (a+k)=digit y k:=by
 rw [← down_at,down_eq,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
  Nat.div_eq_of_lt g,Nat.zero_add]
theorem at_tile (g : x < radix^a) (h : j < a) (c : k < n) :
  digit (tile a n x) (a*k+j)=digit x j:=by
 have v : 0 < a:=by omega
 induction k generalizing n with
 | zero =>
  cases n with
  | zero=>omega
  | succ n =>
   rw [Nat.mul_zero,Nat.zero_add,tile_more v]
   exact append g _ h
 | succ k ih =>
  cases n with
  | zero=>omega
  | succ n =>
   rw [Nat.mul_succ,Nat.add_comm (a*k),Nat.add_assoc,tile_more v,carry g]
   exact ih (by omega)
def fill (n x : Nat):=tile 1 n x
theorem read_fill (h : k < n) (g : x < radix) : digit (fill n x) k=x:=by
 have u : x < radix^1:=by simpa
 have r:=at_tile u (by decide : 0 < 1) h
 rwa [Nat.one_mul,Nat.add_zero,here,Nat.mod_eq_of_lt g] at r
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
def within (n b x : Nat) := ∀ k,k < n→ digit x k < b
def headroom (n x : Nat):=up 1 n + x
def diff (n x y : Nat):=headroom n (fill n guardBit + x) - low y n
theorem raised (h : k < n) (x : Nat) : digit (headroom n x) k=digit x k:=by
 rw [← below h,headroom,up_eq,Nat.mul_comm 1,low_eq,Nat.mul_add_mod,← low_eq,below h]
theorem guard_lt : guardBit < radix:=by decide +kernel
theorem diff_at (u : within n guardBit x) (v : within n guardBit y) (h : k < n) :
  digit (diff n x y) k=guardBit + digit x k - digit y k:=by
 have plus : ∀ i,i < n→
   digit (headroom n (fill n guardBit + x)) i=guardBit + digit x i:=by
  intro i z
  rw [raised z,add,read_fill z guard_lt]
  intro j a
  have g:=u j (by omega)
  rw [read_fill (show j < n by omega) guard_lt,double]
  omega
 have b : low y n ≤ headroom n (fill n guardBit + x):=by
  rw [low_eq,headroom,up_eq,Nat.one_mul]
  have t:=Nat.mod_lt y (Nat.pow_pos pos (n:=n))
  omega
 rw [diff,sub b,plus k h,below h]
 intro j z
 have e : j < n:=by omega
 rw [below e,plus j e]
 have f:=v j e
 omega
theorem compare (u : within n guardBit x) (v : within n guardBit y) (h : k < n) :
   digit (diff n x y) k / guardBit=if digit y k ≤ digit x k then 1 else 0:=by
 rw [diff_at u v h]
 have a:=u k h
 have b:=v k h
 split
 · exact Nat.div_eq_of_lt_le (by omega) (by omega)
 · exact Nat.div_eq_of_lt (by omega)
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
def shr (n r x : Nat):=(x >>> r) &&& fill n (ones (width-r))
theorem shr_at (u : r ≤ width) (h : k < n) (x : Nat) :
  digit (shr n r x) k=digit x k / 2^r:=by
 have g : ones (width-r) < radix:=by
  rw [mask]
  have a : 2^(width-r) ≤ radix:=Nat.pow_le_pow_right (by decide) (by omega)
  have z:=Nat.two_pow_pos (width-r)
  omega
 rw [shr,band,read_fill h g,mask,Nat.and_two_pow_sub_one_eq_mod,take_bits u]
def flags (n x y : Nat):=shr n 287 (diff n x y) * (radix-1)
def largest (n x y : Nat):=((x ^^^ y) &&& flags n x y) ^^^ y
theorem flags_at (u : within n guardBit x) (v : within n guardBit y) (h : k < n) :
   digit (flags n x y) k=if digit y k ≤ digit x k then radix-1 else 0:=by
 have w : ∀ j,j < n→ digit (shr n 287 (diff n x y)) j =
     if digit y j ≤ digit x j then 1 else 0 :=
   fun j e=>(shr_at (by decide : 287 ≤ width) e _).trans (compare u v e)
 rw [flags,right,w k h]
 · split <;> simp
 intro j e
 rw [w j (by omega)]
 split <;> decide +kernel
theorem max_at (u : within n guardBit x) (v : within n guardBit y) (h : k < n) :
   digit (largest n x y) k=max (digit x k) (digit y k):=by
 rw [largest,bxor,band,flags_at u v h]
 split
 · next g =>
   rw [all_bits (range _ _),bxor,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.max_eq_left g]
 · next g =>
   rw [Nat.and_zero,Nat.zero_xor,Nat.max_eq_right (by omega)]
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
section
namespace A156.G2.ClipBridge.Pop.RadixGrid
noncomputable section
open scoped Classical
variable {x y a b n k j r m v : Nat}
theorem unit_lt : Ledger.whole < guardBit:=by decide +kernel
def norm (n x : Nat):=shr n 155 (x + fill n (Ledger.whole-1))
theorem norm_at (g : within n guardBit x) (h : k < n) :
   digit (norm n x) k=Uptake.roundUp (digit x k) Ledger.whole:=by
 have t : Ledger.whole-1 < radix:=Nat.lt_of_le_of_lt (Nat.sub_le _ _)
   (Nat.lt_trans unit_lt guard_lt)
 rw [norm,shr_at (by decide : 155 ≤ width) h,add,read_fill h t,Uptake.roundUp,
   Nat.add_sub_assoc (by decide : 1 ≤ Ledger.whole)]
 · rfl
 intro j e
 have v:=g j (by omega)
 have a:=unit_lt
 rw [read_fill (show j < n by omega) t,double]
 omega
theorem result :
  ∀ (n x y k : Nat),within n guardBit x→ within n guardBit y→ k < n→
   digit (norm n (largest n x y)) k =
    Uptake.roundUp (max (digit x k) (digit y k)) Ledger.whole :=
 fun n x y k u v h=>by
  have a : within n guardBit (largest n x y):=by
   intro j e
   rw [max_at u v e]
   exact Nat.max_lt.mpr ⟨u j e,v j e⟩
  rw [norm_at a h,max_at u v h]
end
end A156.G2.ClipBridge.Pop.RadixGrid
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
structure Symbol where
 n : Nat
 miss : Bool
 deriving DecidableEq
def empty : Symbol:=⟨0,false⟩
def yes (m : Nat) : Symbol:=⟨m,false⟩
def no (m : Nat) : Symbol:=if m=0 then empty else ⟨m,true⟩
def ending (m : Nat) : Symbol:=if m ≤ 3 then yes m else empty
def read (r : RollCalls.Row q) : Symbol:=⟨RollCalls.size r,r.loss⟩
def writeKey (m : Nat) : Key q→ Symbol
 | .pass=>empty
 | .internal=>yes m
 | .external _ _=>no m
def reduceSide (r : RollCalls.Row q) : Rat:=if r.helper.isSome then unit 3 else 1
def factor (m : Nat) : Key q→ Rat
 | .external _ false=>if m=0 then 1 else unit 3
 | _=>1
theorem blank_read : read (blank : RollCalls.Row q)=empty:=by
 rw [read,Outcomes.zero]
 rfl
theorem read_key (x : Group q) (k : Key q) :
  read (Outcomes.row x k)=writeKey (Outcomes.count x) k ∧
  reduceSide (Outcomes.row x k)=factor (Outcomes.count x) k:=by
 cases k with
 | pass=>exact ⟨blank_read,rfl⟩
 | internal=>exact ⟨rfl,rfl⟩
 | external j b =>
  rw [Outcomes.row,Outcomes.external,writeKey,no]
  split
  next h =>
   rw [blank_read]
   cases b <;> simp [reduceSide,blank,factor,h]
  next h =>
   cases b <;> simp [read,RollCalls.size,Outcomes.count,reduceSide,factor] at h ⊢ <;>
    first | rfl | simp [h]
theorem read_end (x : Group q) :
   read (Outcomes.bottom x)=ending (Outcomes.count x) ∧
   reduceSide (Outcomes.bottom x)=1:=by
 rw [Outcomes.bottom,ending]
 split
 · exact ⟨rfl,rfl⟩
 · exact ⟨blank_read,rfl⟩
end
end A156.G2.ClipBridge.Pop.RankCycle
end
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
def cost (last : Bool) (a b c : Symbol) :=
 (Stencil.offer last ⟨a.n,b.n,c.n⟩ (RollCalls.bits a.miss b.miss c.miss) : Rat) *
  unit (2^64)
def rebate (u : Bool) : Rat:=if u then unit 3 else 1
theorem three (x : Rat) (a b c : Rat) :
  x*(a*(b*c))=a*(b*(c*x)):=by
 rw [Rat.mul_comm x,Rat.mul_assoc a,Rat.mul_assoc b]
theorem ratio : ∀ a b c : Bool,
  unit (3^Stencil.secondary (RollCalls.bits a b c) * 2^64) =
   unit (2^64) * (rebate a * (rebate b * rebate c)):=by decide +kernel
theorem split_rate (last : Bool) (v : Block q) :
  RollCalls.rowPrice last v =
   reduceSide (v 0) * (reduceSide (v 1) * (reduceSide (v 2) *
    cost last (read (v 0)) (read (v 1)) (read (v 2)))):=by
 unfold RollCalls.rowPrice Stencil.fee
 let a:=(v 0).helper.isSome
 let b:=(v 1).helper.isSome
 let c:=(v 2).helper.isSome
 change (Stencil.offer last _ _ : Rat) *
   unit (3^Stencil.secondary (RollCalls.bits a b c) * 2^64)=_
 rw [ratio,← Rat.mul_assoc,three]
 rfl
theorem cost_nn (last : Bool) (a b c : Symbol) : 0 ≤ cost last a b c :=
 Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (unit_pos (Nat.two_pow_pos 64)))
theorem factor_nn (m : Nat) (k : Key q) : 0 ≤ factor m k:=by
 cases k with
 | external j b =>
   cases b
   · rw [factor]
     split
     · decide
     · exact Rat.le_of_lt (unit_pos (by decide))
   · exact (by decide : (0 : Rat) ≤ 1)
 | _=>exact (by decide : (0 : Rat) ≤ 1)
end
end A156.G2.ClipBridge.Pop.RankCycle
end
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
structure Carry where
 a : Symbol
 b : Symbol
 deriving DecidableEq
def initial : Carry:=⟨empty,empty⟩
def output (i : Nat) (w : Carry) (s : Symbol) (n : Nat) :=
 if i=37 then cost true w.a s (ending n)
 else if i%3=2 then cost false w.a w.b s
 else 1
def advance (i : Nat) (w : Carry) (s : Symbol) : Carry :=
 if i%3=0 then ⟨s,empty⟩
 else if i%3=1 then ⟨w.a,s⟩
 else initial
def pay (i : Nat) (w : Carry) (m n : Nat) (k : Key q) :=
 factor m k * output i w (writeKey m k) n
theorem pay_nn (i : Nat) (w : Carry) (m n : Nat) (k : Key q) : 0 ≤ pay i w m n k:=by
 apply Rat.mul_nonneg (factor_nn _ _)
 rw [output]
 split
 · exact cost_nn _ _ _ _
 · split
   · exact cost_nn _ _ _ _
   · decide
def pop (m : Trace q) (i : Nat):=Outcomes.count (m.active i)
def symbol (m : Trace q) (i : Nat):=writeKey (pop m i) (m.keys i)
def future (m : Trace q) : Nat→ Nat→ Carry→ Rat
 | 0,_,_=>1
 | n+1,i,w=>pay i w (pop m i) (pop m (i+1)) (m.keys i) *
   future m n (i+1) (advance i w (symbol m i))
end
end A156.G2.ClipBridge.Pop.RankCycle
end
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
def reduction (m : Trace q) (i : Nat):=factor (pop m i) (m.keys i)
theorem actual_key (m : Trace q) (i : Nat) (v : i < 38) :
  read (rows m i)=symbol m i∧reduceSide (rows m i)=reduction m i:=by
 rw [rows,if_pos v]
 exact read_key _ _
theorem last_key (m : Trace q) :
  read (rows m 38)=ending (pop m 38)∧reduceSide (rows m 38)=1:=by
 rw [rows,if_neg (by decide : ¬38 < 38)]
 exact read_end _
def regular (m : Trace q) (k : Nat) :=
 RollCalls.rowPrice false (RollCalls.triple (rows m) k)
theorem triple (m : Trace q) (k : Nat) (v : k ≤ 33) :
  regular m k=reduction m k * (reduction m (k+1) *
   (reduction m (k+2) * cost false (symbol m k) (symbol m (k+1)) (symbol m (k+2)))):=by
 unfold regular
 rw [split_rate]
 have a:=actual_key m k (by omega)
 have b:=actual_key m (k+1) (by omega)
 have c:=actual_key m (k+2) (by omega)
 simp only [RollCalls.triple,show (0 : Fin 3).val=0 from rfl,
  show (1 : Fin 3).val=1 from rfl,show (2 : Fin 3).val=2 from rfl,
  Nat.add_zero,a.1,a.2,b.1,b.2,c.1,c.2]
theorem ending_pair (m : Trace q) :
  RollCalls.rowPrice true (RollCalls.triple (rows m) 36) =
  reduction m 36 * (reduction m 37 *
   cost true (symbol m 36) (symbol m 37) (ending (pop m 38))):=by
 rw [split_rate]
 change reduceSide (rows m 36) * (reduceSide (rows m 37) * (reduceSide (rows m 38) *
  cost true (read (rows m 36)) (read (rows m 37)) (read (rows m 38))))=_
 have a:=actual_key m 36 (by decide)
 have b:=actual_key m 37 (by decide)
 rw [a.1,a.2,b.1,b.2,(last_key m).1,(last_key m).2,Rat.one_mul]
end
end A156.G2.ClipBridge.Pop.RankCycle
end
end
section
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
theorem forward (m : Trace q) (i : Nat) (n : Nat) (v : i ≤ 33) (z : i%3=0) :
   future m (n+3) i initial=regular m i * future m n (i+3) initial:=by
 have u : i%3 ≠ 2:=by omega
 have a : (i+1)%3 ≠ 0:=by omega
 have b : (i+1)%3=1:=by omega
 have c : (i+1)%3 ≠ 2:=by omega
 have d : (i+2)%3 ≠ 0:=by omega
 have e : (i+2)%3 ≠ 1:=by omega
 have f : (i+2)%3=2:=by omega
 rw [future,future,future,triple _ _ v]
 simp only [pay,output,advance,if_neg (show i ≠ 37 by omega),
   if_neg (show i+1 ≠ 37 by omega),if_neg (show i+2 ≠ 37 by omega),
   if_neg u,if_pos z,if_neg a,if_pos b,if_neg c,if_neg d,if_neg e,if_pos f,
   Rat.mul_one,Rat.mul_assoc,reduction,symbol]
theorem finish (m : Trace q) :
  future m 2 36 initial=RollCalls.rowPrice true (RollCalls.triple (rows m) 36):=by
 rw [future,future,future,ending_pair]
 simp only [Rat.mul_one]
 change (reduction m 36 * 1) * _=_
 rw [Rat.mul_one]
 rfl
end
end A156.G2.ClipBridge.Pop.RankCycle
end
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
theorem through (m : Trace q) (n j : Nat) (h : j+n=12) :
   future m (3*n+2) (3*j) initial =
     product n (fun k=>regular m (3*(j+k.val))) *
       RollCalls.rowPrice true (RollCalls.triple (rows m) 36):=by
 induction n generalizing j with
 | zero =>
   rw [product,Rat.one_mul]
   have y : j=12:=by omega
   subst j
   exact finish m
 | succ n ih =>
   rw [show 3*(n+1)+2 = 3*n+2+3 by omega,forward _ _ _ (by omega) (by omega),
     show 3*j+3=3*(j+1) by omega,ih (j+1) (by omega),product,Rat.mul_assoc]
   have e (k : Fin n) : j+k.succ.val=j+1+k.val:=by
     change j+(k.val+1)=_
     omega
   simp only [e,show (0 : Fin (n+1)).val=0 from rfl,Nat.add_zero]
theorem agreed (m : Trace q) : future m 38 0 initial=RollCalls.total (rows m):=by
 have h:=through m 12 0 (by decide)
 simp only [Nat.zero_add] at h
 exact h
theorem charge (m : Trace q) :
  Landing.walk m=Journal.accounts m 38 0 (Journal.origin (m.active 0)) *
   future m 38 0 initial:=by
 rw [agreed]
 rfl
end
end A156.G2.ClipBridge.Pop.RankCycle
end
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
variable {q : Nat}
def nextCarry (i : Nat) (x : Group q) (k : Key q) (w : Carry) :=
 advance i w (writeKey (Outcomes.count x) k)
def pathStep (i : Nat) (x y : Group q) (k : Key q) (h : Journal.History q) :=
 Journal.after i h (Journal.transition x y k)
def payment (i : Nat) (x y : Group q) (k : Key q) (h : Journal.History q) (w : Carry) :=
 Journal.daily i h (Journal.transition x y k) *
  pay i w (Outcomes.count x) (Outcomes.count y) k
def balance (m : Trace q) (n i : Nat) (h : Journal.History q) (w : Carry) :=
 Journal.accounts m n i h * future m n i w
theorem payment_nn (i : Nat) (x y : Group q) (k : Key q) (h : Journal.History q) (w : Carry) :
  0 ≤ payment i x y k h w :=
 Rat.mul_nonneg (Journal.daily_nn _ _ _) (pay_nn _ _ _ _ _)
theorem paid (m : Trace q) (i : Nat) (h : Journal.History q) (w : Carry) :
  balance m 0 i h w=1:=by
 rw [balance,Journal.finished,future,Rat.one_mul]
theorem step (m : Trace q) (n i : Nat) (h : Journal.History q) (w : Carry) :
  balance m (n+1) i h w =
   payment i (m.active i) (m.active (i+1)) (m.keys i) h w *
    balance m n (i+1) (pathStep i (m.active i) (m.active (i+1)) (m.keys i) h)
     (nextCarry i (m.active i) (m.keys i) w):=by
 rw [balance,Journal.first_day,future,Journal.arrange]
 rfl
end
end A156.G2.ClipBridge.Pop.RankCycle
end
section
namespace A156.G2.ClipBridge.Pop.RankCycle
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Outcomes
open A156.G2.ClipBridge.Pop.RollCalls (Row Series Block)
open A156.Sampling
theorem result :
   (∀ (p : Position) (q : Nat) (m : Trace q),
     TraceSum.charge p m=TraceSum.basePrice p q (pop m 0) *
       balance m 38 0 (Journal.origin (m.active 0)) initial) ∧
   (∀ (q : Nat) (m : Trace q) (n i : Nat) (h : Journal.History q) (w : Carry),
     balance m (n+1) i h w =
       payment i (m.active i) (m.active (i+1)) (m.keys i) h w *
         balance m n (i+1) (pathStep i (m.active i) (m.active (i+1)) (m.keys i) h)
           (nextCarry i (m.active i) (m.keys i) w)) :=
 ⟨fun _ _ m=>congrArg (_ * ·) (charge m),fun _=>step⟩
end
end A156.G2.ClipBridge.Pop.RankCycle
end
end

