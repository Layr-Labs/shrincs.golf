-- SPDX-License-Identifier: Apache-2.0
import Std
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000
section
namespace A156.SheetReserve
def surcharge (q : Nat) : Rat:=if 8755824 ≤ q then 1 / 2^367 else 0
def available (q : Nat) : Rat:=if 8755824 ≤ q then (2^222 - 1) / 2^367 else 1 / 2^145
theorem split (q : Nat) :
  0 ≤ surcharge q∧0 ≤ available q∧surcharge q + available q=1 / 2^145:=by
 unfold surcharge available
 split <;> decide +kernel
theorem exact {V : Type} [Add V] (toValue : Rat→ V)
    (add : ∀ u v,0 ≤ u→ 0 ≤ v→ toValue (u+v)=toValue u + toValue v) (q : Nat) :
    toValue (surcharge q) + toValue (available q)=toValue (1 / 2^145):=by
  obtain ⟨a,b,c⟩:=split q
  rw [← add _ _ a b,c]
end A156.SheetReserve
end
section
namespace A156.CellWeights
open A156.SheetReserve
def answers : Nat:=2^256
def halfNum : Nat:=32 * 2^52 + 38
def halfDen : Nat:=38 * 2^180
def scale : Nat:=halfDen * answers
def billWeight : Nat:=38 * 2^356
def slack (q : Nat) : Nat :=
 if 8755824 ≤ q then 38 * (2^291 - 2^69) else 38 * 2^291
def reserveWeight (q : Nat) : Nat:=if 8755824 ≤ q then 38 * 2^69 else 0
def due (hits miss : Nat):=halfDen * (hits + answers * miss)
def paid (ordinary half : Nat):=halfNum * (2 * ordinary + half)
def deficit (hits miss ordinary half : Nat):=due hits miss - paid ordinary half
def surplus (hits miss ordinary half : Nat):=paid ordinary half - due hits miss
theorem positive : 0 < scale:=by decide +kernel
theorem fee :
  (halfDen : Rat) * ((128 / 152 + 1 / 2^52) / 2^127)=((2 * halfNum : Nat) : Rat):=by
 decide +kernel
theorem half_fee :
  (halfDen : Rat) * (((128 / 152 + 1 / 2^52) / 2^127) / 2)=(halfNum : Rat):=by
 decide +kernel
theorem bill : (scale : Rat) * (1 / 2^80)=(billWeight : Rat):=by decide +kernel
theorem available_units (q : Nat) : (scale : Rat) * available q=(slack q : Rat):=by
 unfold available slack
 split <;> decide +kernel
theorem total (q : Nat) :
  reserveWeight q + slack q=38 * 2^291 ∧
   (scale : Rat) * (1 / 2^145)=((reserveWeight q + slack q : Nat) : Rat):=by
 unfold reserveWeight slack
 split <;> decide +kernel
end A156.CellWeights
end
section
namespace Candidate.Scheme.A156.SheetSplit
open scoped Classical
structure Laws (V : Type) [Zero V] [Add V] [LE V] : Prop where
 refl (a : V) : a ≤ a
 trans {a b c : V} : a ≤ b→ b ≤ c→ a ≤ c
 lift {a b c d : V} : a ≤ b→ c ≤ d→ a+c ≤ b+d
 zeroL (a : V) : 0 + a=a
 zeroR (a : V) : a + 0=a
 assoc (a b c : V) : a+b+c=a+(b+c)
 swap (a b : V) : a+b=b+a
structure Pairing (B X V : Type) [Zero V] [Add V] [LE V] where
 laws : Laws V
 inner : B→ (X→ V)→ V
 outer : (B→ V)→ V
 trial : (X→ V)→ V
 tower (f : X→ V) : trial f=outer (fun b=>inner b f)
 innerAdd (b : B) (f g : X→ V) :
  inner b (fun x=>f x + g x)=inner b f + inner b g
 outerAdd (f g : B→ V) : outer (fun b=>f b + g b)=outer f + outer g
 outerMono {f g : B→ V} : (∀ b,f b ≤ g b)→ outer f ≤ outer g
 outerConst (v : V) : outer (fun _=>v)=v
variable {B X V : Type} [Zero V] [Add V] [LE V]
noncomputable def keep (e : X→ Prop) (f : X→ V) (x : X) : V :=
 if e x then f x else 0
theorem partition (l : Laws V) (e : X→ Prop) (f : X→ V) :
  (fun x=>keep (fun y => ¬ e y) f x + keep e f x)=f:=by
 funext x
 by_cases h : e x <;> simp only [keep,h,not_true,not_false_eq_true,if_true,if_false,
  l.zeroL,l.zeroR]
structure AtBase (d : Pairing B X V) (loss credit excess : X→ V)
  (foreign rare : X→ Prop) (proxy bill : B→ V) (scale : V→ V) (eps : V) (b : B) : Prop where
 ordinary : d.inner b (keep (fun x => ¬ foreign x) (keep (fun x => ¬ rare x) loss)) ≤
  d.inner b (keep (fun x => ¬ foreign x) credit)
 half : d.inner b (keep foreign (keep (fun x => ¬ rare x) loss)) ≤
  d.inner b (keep foreign credit) + d.inner b excess
 exception : d.inner b (keep rare loss) ≤ scale (proxy b) + eps
 priced : proxy b ≤ bill b
theorem at_base (d : Pairing B X V) (loss credit excess : X→ V)
  (foreign rare : X→ Prop) (proxy bill : B→ V) (scale : V→ V) (eps : V) (b : B)
  (mono : ∀ {u v},u ≤ v→ scale u ≤ scale v)
  (h : AtBase d loss credit excess foreign rare proxy bill scale eps b) :
  d.inner b loss ≤ (d.inner b credit + d.inner b excess) + (scale (bill b) + eps):=by
 have both:=d.laws.lift h.ordinary h.half
 rw [← d.innerAdd,partition d.laws,← d.laws.assoc,← d.innerAdd,partition d.laws] at both
 have charged:=d.laws.trans h.exception (d.laws.lift (mono h.priced) (d.laws.refl eps))
 have joined:=d.laws.lift both charged
 rw [← d.innerAdd,partition d.laws] at joined
 exact joined
theorem sheet (d : Pairing B X V) (loss credit excess : X→ V)
   (foreign rare : X→ Prop) (proxy bill fee : B→ V) (scale : V→ V) (eps delta gap : V)
   (mono : ∀ {u v},u ≤ v→ scale u ≤ scale v)
   (linear : d.outer (fun b=>scale (bill b))=scale (d.outer bill))
   (byBase : ∀ b,AtBase d loss credit excess foreign rare proxy bill scale eps b)
   (paid : d.trial excess ≤ d.outer fee + delta)
   (slack : delta + eps ≤ gap) :
   d.trial loss ≤ d.trial credit + d.outer fee + scale (d.outer bill) + gap:=by
 have v:=d.outerMono (fun b =>
   at_base d loss credit excess foreign rare proxy bill scale eps b mono (byBase b))
 rw [← d.tower,d.outerAdd,d.outerAdd,d.outerAdd,← d.tower,← d.tower,
   linear,d.outerConst] at v
 have w:=d.laws.trans v (d.laws.lift
   (d.laws.lift (d.laws.refl _) paid) (d.laws.refl _))
 letI : Std.Associative (α:=V) (· + ·):=⟨d.laws.assoc⟩
 letI : Std.Commutative (α:=V) (· + ·):=⟨d.laws.swap⟩
 have eq : d.trial credit + (d.outer fee + delta) + (scale (d.outer bill) + eps) =
     d.trial credit + d.outer fee + scale (d.outer bill) + (delta + eps):=by ac_rfl
 rw [eq] at w
 exact d.laws.trans w (d.laws.lift (d.laws.refl _) slack)
end Candidate.Scheme.A156.SheetSplit
namespace Candidate.Scheme.A156.SheetSplit
end Candidate.Scheme.A156.SheetSplit
end
section
noncomputable section
namespace A156.SheetLink
open Candidate.Scheme.A156.SheetSplit
open scoped Classical
variable {B X V : Type} [Zero V] [Add V] [LE V]
def avg (d : Pairing B X V) (f : B→ X→ V):=d.outer (fun b ↦ d.inner b (f b))
theorem avg_add (d : Pairing B X V) (f g : B→ X→ V) :
  avg d (fun b x ↦ f b x + g b x)=avg d f + avg d g:=by
 unfold avg
 simp only [d.innerAdd,d.outerAdd]
theorem avg_const (d : Pairing B X V) (f : X→ V) :
  avg d (fun _ ↦ f)=d.trial f :=
 (d.tower f).symm
def below (ev : B→ X→ Prop) (f : B→ X→ V) (b : B) :=
 keep (fun x ↦ ¬ ev b x) (f b)
def above (ev : B→ X→ Prop) (f : B→ X→ V) (b : B):=keep (ev b) (f b)
theorem split_avg (d : Pairing B X V) (ev : B→ X→ Prop) (f : B→ X→ V) :
  avg d (below ev f) + avg d (above ev f)=avg d f:=by
 rw [← avg_add]
 apply congrArg (avg d)
 funext b
 exact partition d.laws (ev b) (f b)
def ordinary (d : Pairing B X V) (half rare : B→ X→ Prop) (loss : X→ V) :=
 avg d (below half (below rare (fun _ ↦ loss)))
def special (d : Pairing B X V) (half rare : B→ X→ Prop) (loss : X→ V) :=
 avg d (above half (below rare (fun _ ↦ loss)))
def exceptional (d : Pairing B X V) (rare : B→ X→ Prop) (loss : X→ V) :=
 avg d (above rare (fun _ ↦ loss))
theorem loss_identity (d : Pairing B X V) (half rare : B→ X→ Prop) (loss : X→ V) :
  ordinary d half rare loss + special d half rare loss + exceptional d rare loss =
   d.trial loss:=by
 unfold ordinary special exceptional
 rw [split_avg,split_avg,avg_const]
theorem three_events (d : Pairing B X V) (loss credit excess : X→ V)
   (half rare : B→ X→ Prop) (fee bill : B→ V) (scale : V→ V)
   (eps delta gap : V)
   (ho : ordinary d half rare loss ≤ avg d (below half (fun _ ↦ credit)))
   (hh : special d half rare loss ≤ avg d (above half (fun _ ↦ credit)) + d.trial excess)
   (hr : exceptional d rare loss ≤ scale (d.outer bill) + eps)
   (hp : d.trial excess ≤ d.outer fee + delta)
   (hs : delta + eps ≤ gap) :
   d.trial loss ≤ d.trial credit + d.outer fee + scale (d.outer bill) + gap:=by
 rw [← loss_identity d half rare loss]
 have h:=d.laws.lift (d.laws.lift ho hh) hr
 rw [← d.laws.assoc (avg d (below half (fun _ ↦ credit))) _ _,split_avg,avg_const] at h
 refine d.laws.trans h ?_
 refine d.laws.trans (d.laws.lift (d.laws.lift (d.laws.refl _) hp) (d.laws.refl _)) ?_
 have reorder : d.trial credit + (d.outer fee + delta) + (scale (d.outer bill) + eps) =
     d.trial credit + d.outer fee + scale (d.outer bill) + (delta + eps):=by
   letI : Std.Associative (α:=V) (· + ·):=⟨d.laws.assoc⟩
   letI : Std.Commutative (α:=V) (· + ·):=⟨d.laws.swap⟩
   ac_rfl
 rw [reorder]
 exact d.laws.lift (d.laws.refl _) hs
end A156.SheetLink
end
end
section
abbrev Candidate.Scheme.Evo.G8e0662e2eccc4a9ac1a39d1c757b7781a201e1f4592cb92f0e842e642b6d8545 : Prop:=(
 ∀ {B X V : Type} [Zero V] [Add V] [LE V]
   (d : Candidate.Scheme.A156.SheetSplit.Pairing B X V) (loss credit excess : X→ V)
   (half rare : B→ X→ Prop) (fee bill : B→ V) (scale : V→ V) (eps delta gap : V),
   A156.SheetLink.ordinary d half rare loss ≤
     A156.SheetLink.avg d (A156.SheetLink.below half (fun _ ↦ credit))→
   A156.SheetLink.special d half rare loss ≤
     A156.SheetLink.avg d (A156.SheetLink.above half (fun _ ↦ credit)) + d.trial excess→
   A156.SheetLink.exceptional d rare loss ≤ scale (d.outer bill) + eps→
   d.trial excess ≤ d.outer fee + delta→
   delta + eps ≤ gap→
   d.trial loss ≤ d.trial credit + d.outer fee + scale (d.outer bill) + gap
)
end
section
theorem Candidate.Scheme.Evo.R0f87a4ed6c90d727c1b3541f4f498de5bb94cd6aa8629a705e05c8d7d4096fe6 : Candidate.Scheme.Evo.G8e0662e2eccc4a9ac1a39d1c757b7781a201e1f4592cb92f0e842e642b6d8545 :=
 show (
 ∀ {B X V : Type} [Zero V] [Add V] [LE V]
   (d : Candidate.Scheme.A156.SheetSplit.Pairing B X V) (loss credit excess : X→ V)
   (half rare : B→ X→ Prop) (fee bill : B→ V) (scale : V→ V) (eps delta gap : V),
   A156.SheetLink.ordinary d half rare loss ≤
     A156.SheetLink.avg d (A156.SheetLink.below half (fun _ ↦ credit))→
   A156.SheetLink.special d half rare loss ≤
     A156.SheetLink.avg d (A156.SheetLink.above half (fun _ ↦ credit)) + d.trial excess→
   A156.SheetLink.exceptional d rare loss ≤ scale (d.outer bill) + eps→
   d.trial excess ≤ d.outer fee + delta→
   delta + eps ≤ gap→
   d.trial loss ≤ d.trial credit + d.outer fee + scale (d.outer bill) + gap
) from (
 @A156.SheetLink.three_events
)
end
section
theorem Candidate.Scheme.Evo.R2a42ee8f0ff42720debcf159c0a0bff22d68d34afc95a7c6dd9286abe5963250 : Candidate.Scheme.Evo.G8e0662e2eccc4a9ac1a39d1c757b7781a201e1f4592cb92f0e842e642b6d8545 :=
 @Candidate.Scheme.Evo.R0f87a4ed6c90d727c1b3541f4f498de5bb94cd6aa8629a705e05c8d7d4096fe6
end
section
noncomputable section
namespace A156.SheetLink.Rare
open Candidate.Scheme.A156.SheetSplit
open A156.SheetReserve
open scoped Classical
variable {B X V : Type} [Zero V] [Add V] [LE V] [Mul V]
structure Data (B X V : Type) [Zero V] [Add V] [LE V] [Mul V] where
 law : Pairing B X V
 toValue : Rat→ V
 add : ∀ a b,0 ≤ a→ 0 ≤ b→ toValue (a+b)=toValue a + toValue b
 loss : X→ V
 unspent : X→ V
 counted : X→ V
 excess : X→ V
 sheet : B→ V
 bill : B→ V
 half : B→ X→ Prop
 rare : B→ X→ Prop
 charged : B→ X→ Prop
variable (s : Data B X V)
def tickets:=fun _ : B ↦ s.counted
def Ordinary:=ordinary s.law s.half s.rare s.loss ≤ avg s.law (below s.half (tickets s))
def Special:=special s.law s.half s.rare s.loss ≤ avg s.law (above s.half (tickets s))
def Counted:=s.law.trial s.counted ≤ s.law.trial s.unspent + s.law.trial s.excess
def Common:=avg s.law (below s.rare (fun _ ↦ s.loss)) ≤ s.law.trial s.counted
theorem ticket (ho : Ordinary s) (hh : Special s) : Common s:=by
 have h:=s.law.laws.lift ho hh
 unfold ordinary special tickets at h
 rw [split_avg,split_avg,avg_const] at h
 exact h
end A156.SheetLink.Rare
end
end
section
namespace A156.SubsetFold
variable {A : Type}
def Stable (F : List A→ Nat) :=
 ∀ xs ys,(∀ a,a ∈ xs ↔ a ∈ ys)→ F xs=F ys
def choose : List A→ Nat→ (List A→ Nat)→ Nat
 | [],k,F=>if k=0 then F [] else 0
 | _ :: _,0,F=>F []
 | x :: xs,k+1,F=>choose xs (k+1) F + choose xs k (fun s ↦ F (x :: s))
theorem zero (xs : List A) (F : List A→ Nat) : choose xs 0 F=F []:=by
 cases xs <;> rfl
def sum (xs : List A) (f : A→ Nat):=(xs.map f).sum
theorem add (xs : List A) (f g : A→ Nat) :
  sum xs (fun x ↦ f x + g x)=sum xs f + sum xs g:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih =>
  simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
  omega
theorem times (xs : List A) (n : Nat) (f : A→ Nat) :
  sum xs (fun x ↦ n * f x)=n * sum xs f:=by
 induction xs with
 | nil=>simp [sum]
 | cons a xs ih=>simp only [sum,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢; rw [ih]
theorem stable_cons {F : List A→ Nat} (h : Stable F) (a : A) :
    Stable (fun s ↦ F (a :: s)):=by
  intro xs ys e
  exact h _ _ (fun x ↦ by simp [e])
theorem extend (xs : List A) (k : Nat) (F : List A→ Nat) (h : Stable F) :
  sum xs (fun x ↦ choose xs k (fun s ↦ F (x :: s))) =
   k * choose xs k F + (k+1) * choose xs (k+1) F:=by
 induction xs generalizing k F with
 | nil=>cases k <;> simp [sum,choose]
 | cons a xs ih =>
  have head (u : A→ Nat) : sum (a :: xs) u=u a + sum xs u:=by
   simp [sum]
  rw [head]
  cases k with
  | zero =>
   have r:=ih 0 F h
   simp only [zero,Nat.zero_mul,Nat.zero_add,Nat.one_mul] at r ⊢
   rw [r,choose,zero,Nat.add_comm]
  | succ k =>
   let G : List A→ Nat:=fun s ↦ F (a :: s)
   have dup : (fun s ↦ F (a :: a :: s))=G :=
    funext fun s ↦ h _ _ (fun x ↦ by simp)
   have swap (x : A) : (fun s ↦ F (x :: a :: s))=(fun s ↦ G (x :: s)) :=
    funext fun s ↦ h _ _ (fun y ↦ by simp only [List.mem_cons]; grind)
   simp only [choose,dup,swap]
   rw [add xs (fun x ↦ choose xs (k+1) (fun s ↦ F (x :: s)))
    (fun x ↦ choose xs k (fun s ↦ G (x :: s))),ih (k+1) F h,ih k G (stable_cons h a)]
   change choose xs (k+1) G + choose xs k G + _ =
    (k+1) * (choose xs (k+1) F + choose xs k G) +
    (k+1+1) * (choose xs (k+1+1) F + choose xs (k+1) G)
   simp only [Nat.mul_add,Nat.succ_mul]
   omega
def triangle : Nat→ (Nat→ Nat)→ Nat→ Nat
 | 0,v,k=>v k
 | q+1,v,k=>k * triangle q v k + (k+1) * triangle q v (k+1)
theorem linear (xs : List A) (v : A→ Nat→ Nat) (q k : Nat) :
  sum xs (fun x ↦ triangle q (v x) k) =
   triangle q (fun n ↦ sum xs (fun x ↦ v x n)) k:=by
 induction q generalizing k with
 | zero=>rfl
 | succ q ih =>
  simp only [triangle]
  rw [add xs (fun x ↦ k * triangle q (v x) k)
   (fun x ↦ (k+1) * triangle q (v x) (k+1)),times,times,ih,ih]
theorem shift (v : Nat→ Nat) (q k : Nat) :
  triangle q (fun n ↦ n * v n + (n+1) * v (n+1)) k=triangle (q+1) v k:=by
 induction q generalizing k with
 | zero=>rfl
 | succ q ih=>rw [triangle,ih,ih]; rfl
def draws (xs : List A) : Nat→ (List A→ Nat)→ Nat
 | 0,F=>F []
 | q+1,F=>sum xs fun x ↦ draws xs q (fun s ↦ F (x :: s))
def compressed (xs : List A) (q : Nat) (F : List A→ Nat) :=
 triangle q (fun k ↦ choose xs k F) 0
theorem exact_count (xs : List A) (q : Nat) (F : List A→ Nat) (h : Stable F) :
  draws xs q F=compressed xs q F:=by
 induction q generalizing F with
 | zero=>exact (zero xs F).symm
 | succ q ih =>
  rw [draws]
  simp only [fun x ↦ ih _ (stable_cons h x),compressed]
  rw [linear xs (fun x k ↦ choose xs k (fun s ↦ F (x :: s))) q 0]
  simp only [fun k ↦ extend xs k F h]
  exact shift (fun k ↦ choose xs k F) q 0
end A156.SubsetFold
end
section
namespace Candidate.Scheme.A156.WildFactor
open scoped Classical
noncomputable section
structure Kernel (V R Z : Type) where
 avg : (V→ Rat)→ Rat
 root : (R→ Prop)→ Rat
 rest : (Z→ Prop)→ Rat
 pair : (R × Z→ Prop)→ Rat
 mono {f g : V→ Rat} : (∀ v,f v ≤ g v)→ avg f ≤ avg g
 right (f : V→ Rat) (c : Rat) : avg (fun v=>f v * c)=avg f * c
 weak {p q : R × Z→ Prop} : (∀ t,p t→ q t)→ pair p ≤ pair q
 product (p : R→ Prop) (q : Z→ Prop) :
  pair (fun t=>p t.1∧q t.2)=root p * rest q
 marginal (q : Z→ Prop) : pair (fun t=>q t.2)=rest q
 empty (p : R × Z→ Prop) : (∀ t,¬ p t)→ pair p=0
 nn (q : Z→ Prop) : 0 ≤ rest q
variable {V R Z : Type} (k : Kernel V R Z)
def layout (event : V→ R × Z→ Prop):=k.avg (fun v=>k.pair (event v))
def windowMass (win : V→ Prop) (ring : V→ Z→ Prop) (v : V) : Rat :=
 if win v then k.rest (ring v) else 0
def weighted (win : V→ Prop) (ring : V→ Z→ Prop) (f : V→ Rat) :=
 k.avg (fun v=>windowMass k win ring v * f v)
def ringMass (ring : V→ Z→ Prop):=k.avg (fun v=>k.rest (ring v))
theorem project_ring (wild : V→ R × Z→ Prop) (ring : V→ Z→ Prop)
  (ignore : ∀ v t,wild v t ↔ ring v t.2) :
  layout k wild=ringMass k ring:=by
 apply congrArg k.avg
 funext v
 have eq : wild v=fun t=>ring v t.2:=funext (fun t=>propext (ignore v t))
 rw [eq,k.marginal]
theorem project_event (event : V→ R × Z→ Prop)
   (win : V→ Prop) (miss : V→ R→ Prop) (ring : V→ Z→ Prop)
   (cover : ∀ v t,event v t→ win v∧miss v t.1∧ring v t.2) :
   layout k event ≤ weighted k win ring (fun v=>k.root (miss v)):=by
 apply k.mono
 intro v
 by_cases h : win v
 · have hit : k.pair (event v) ≤ k.pair (fun t=>miss v t.1∧ring v t.2) :=
     k.weak (fun t ht=>(cover v t ht).2)
   rw [k.product,Rat.mul_comm] at hit
   unfold windowMass
   rw [if_pos h]
   exact hit
 · have zero:=k.empty (event v) (fun t ht=>h (cover v t ht).1)
   unfold windowMass
   rw [zero,if_neg h,Rat.zero_mul]
   exact Rat.le_refl
theorem transfer (event wild : V→ R × Z→ Prop)
  (win : V→ Prop) (miss : V→ R→ Prop) (ring : V→ Z→ Prop)
  (w m : Rat) (hm : 0 ≤ m)
  (ignore : ∀ v t,wild v t ↔ ring v t.2)
  (cover : ∀ v t,event v t→ win v∧miss v t.1∧ring v t.2)
  (windows : k.avg (windowMass k win ring) ≤ ringMass k ring * w)
  (ranks : weighted k win ring (fun v=>k.root (miss v)) ≤
   k.avg (windowMass k win ring) * m) :
  layout k event ≤ layout k wild * (w * m):=by
 rw [project_ring k wild ring ignore,← Rat.mul_assoc]
 exact Rat.le_trans (project_event k event win miss ring cover)
  (Rat.le_trans ranks (Rat.mul_le_mul_of_nonneg_right windows hm))
end
end Candidate.Scheme.A156.WildFactor
end
section
namespace A156.C4
theorem rat_ne_zero_of_pos {a : Rat} (h : 0 < a) : a ≠ 0:=by
  intro h0
  rw [h0] at h
  exact (by decide +kernel : ¬((0 : Rat) < 0)) h
theorem rat_inv_nonneg_of_pos {a : Rat} (h : 0 < a) : 0 ≤ a⁻¹ := by
  have h1 : 0 < a⁻¹ := Rat.inv_pos.mpr h
  grind
theorem rat_mul_right_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c=b * c) : a=b:=by
  have h1:=congrArg (· * c⁻¹) h
  rw [Rat.mul_assoc,Rat.mul_assoc,Rat.mul_inv_cancel _ hc,Rat.mul_one,Rat.mul_one] at h1
  exact h1
theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b:=by
  have h1 : 0 ≤ b - a:=by grind
  have h2 : 0 ≤ c * (b - a):=Rat.mul_nonneg hc h1
  grind
theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c:=by
  have h1 : 0 ≤ b - a:=by grind
  have h2 : 0 ≤ (b - a) * c:=Rat.mul_nonneg h1 hc
  grind
theorem rat_mul_le_mul_both {a A b B : Rat}
    (ha : 0 ≤ a) (hA : a ≤ A) (hb : 0 ≤ b) (hB : b ≤ B) :
    a * b ≤ A * B:=by
  have h1 : a * b ≤ a * B:=rat_mul_le_mul_of_nonneg_left ha hB
  have hB0 : 0 ≤ B:=by grind
  have h2 : a * B ≤ A * B:=rat_mul_le_mul_of_nonneg_right hB0 hA
  grind
theorem rat_pow_add (x : Rat) (a b : Nat) : x ^ (a + b)=x ^ a * x ^ b:=by
 induction b with
 | zero=>rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
 | succ b ih =>
  rw [← Nat.add_assoc,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]
theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n:=by
  induction n with
  | zero=>rw [Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih hx
theorem rat_pow_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < x ^ n:=by
  induction n with
  | zero=>rw [Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_pos ih hx
theorem rat_pow_le_pow_of_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n:=by
  induction n with
  | zero=>rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact rat_mul_le_mul_both (rat_pow_nonneg hx n) ih hx hxy
theorem rat_pow_le_one_of_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    x ^ n ≤ 1:=by
  have h1 : (1 : Rat) ^ n=1:=by
    induction n with
    | zero=>rw [Rat.pow_zero]
    | succ n ih=>rw [Rat.pow_succ,ih]; decide +kernel
  have h:=rat_pow_le_pow_of_le hx0 hx1 n
  grind
theorem rat_pow_antitone {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : Nat} (hab : a ≤ b) :
    x ^ b ≤ x ^ a:=by
  have hsplit : b=a + (b - a):=by omega
  rw [hsplit,rat_pow_add]
  have hle:=rat_pow_le_one_of_le_one hx0 hx1 (b - a)
  have hxa:=rat_pow_nonneg hx0 a
  have hmul:=rat_mul_le_mul_of_nonneg_left hxa hle
  grind
theorem rat_natCast_pow (a n : Nat) : ((a ^ n : Nat) : Rat)=(a : Rat) ^ n:=by
 induction n with
 | zero=>rw [Nat.pow_zero,Rat.pow_zero]; rfl
 | succ n ih=>rw [Nat.pow_succ,Rat.natCast_mul,ih,Rat.pow_succ]
theorem rat_mul_pow (a b : Rat) (n : Nat) : (a * b) ^ n=a ^ n * b ^ n:=by
 induction n with
 | zero=>rw [Rat.pow_zero,Rat.pow_zero,Rat.pow_zero]; decide +kernel
 | succ n ih=>rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,ih]; grind
theorem rat_div_pow (a b : Rat) (n : Nat) : (a / b) ^ n=a ^ n / b ^ n:=by
 induction n with
 | zero=>rw [Rat.pow_zero,Rat.pow_zero,Rat.pow_zero]; decide +kernel
 | succ n ih =>
  rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,ih]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind
theorem rat_div_le_one_iff {a b : Rat} (hb : 0 < b) : a / b ≤ 1 ↔ a ≤ b:=by
  constructor
  · intro h
    have:=rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ b) h
    have hbne : b ≠ 0:=rat_ne_zero_of_pos hb
    have hmul : a / b * b=a:=by
      simp only [Rat.div_def]
      rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hbne,Rat.mul_one]
    grind
  · intro h
    have hinv:=rat_inv_nonneg_of_pos hb
    have:=rat_mul_le_mul_of_nonneg_right hinv h
    have hbne : b ≠ 0:=rat_ne_zero_of_pos hb
    have hmul : b * b⁻¹ = 1:=Rat.mul_inv_cancel _ hbne
    simp only [Rat.div_def]
    grind
def sumRange (f : Nat→ Rat) : Nat→ Rat
 | 0=>0
 | n + 1=>sumRange f n + f n
theorem sumRange_succ (f : Nat→ Rat) (n : Nat) :
  sumRange f (n + 1)=sumRange f n + f n:=rfl
def sumIco (f : Nat→ Rat) (lo hi : Nat) : Rat :=
 sumRange (fun k=>f (lo + k)) (hi - lo)
def ratSum : List Rat→ Rat
 | []=>0
 | x :: xs=>x + ratSum xs
def ratProd : List Rat→ Rat
 | []=>1
 | x :: xs=>x * ratProd xs
theorem ratSum_append (xs ys : List Rat) :
  ratSum (xs ++ ys)=ratSum xs + ratSum ys:=by
 induction xs with
 | nil=>simp [ratSum]; grind
 | cons x xs ih =>
  simp only [List.cons_append,ratSum,ih]
  grind
theorem ratProd_append (xs ys : List Rat) :
  ratProd (xs ++ ys)=ratProd xs * ratProd ys:=by
 induction xs with
 | nil=>simp [ratProd]
 | cons x xs ih =>
  simp only [List.cons_append,ratProd,ih]
  grind
theorem ratSum_replicate (n : Nat) (x : Rat) :
  ratSum (List.replicate n x)=(n : Rat) * x:=by
 induction n with
 | zero=>simp [ratSum]
 | succ n ih =>
  simp only [List.replicate_succ,ratSum,ih,Rat.natCast_add]
  grind
theorem ratProd_replicate (n : Nat) (x : Rat) :
  ratProd (List.replicate n x)=x ^ n:=by
 induction n with
 | zero=>simp [ratProd,Rat.pow_zero]
 | succ n ih =>
  simp only [List.replicate_succ,ratProd,ih]
  rw [Rat.pow_succ]
  grind
theorem ratSum_map_const {α : Type} (xs : List α) (c : Rat) :
    ratSum (xs.map fun _=>c)=(xs.length : Rat) * c:=by
  induction xs with
  | nil=>simp [ratSum]
  | cons _ xs ih =>
    simp only [List.map_cons,ratSum,ih,List.length_cons,Rat.natCast_add]
    grind
theorem ratSum_map_mul_left {α : Type} (xs : List α) (c : Rat) (f : α → Rat) :
    ratSum (xs.map fun x=>c * f x)=c * ratSum (xs.map f):=by
  induction xs with
  | nil=>simp [ratSum]
  | cons x xs ih =>
    simp only [List.map_cons,ratSum,ih]
    grind
theorem ratSum_map_le {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ x ∈ xs,f x ≤ g x) :
    ratSum (xs.map f) ≤ ratSum (xs.map g):=by
  induction xs with
  | nil=>exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons,ratSum]
    have hx:=h x List.mem_cons_self
    have hxs:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    grind
theorem sumRange_congr {f g : Nat→ Rat} {n : Nat} (h : ∀ k < n,f k=g k) :
    sumRange f n=sumRange g n:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [sumRange_succ,sumRange_succ,ih (fun k hk=>h k (by omega)),h n (by omega)]
theorem sumRange_le {f g : Nat→ Rat} {n : Nat} (h : ∀ k < n,f k ≤ g k) :
    sumRange f n ≤ sumRange g n:=by
  induction n with
  | zero=>exact Rat.le_refl
  | succ n ih =>
    rw [sumRange_succ,sumRange_succ]
    have h1:=ih (fun k hk=>h k (by omega))
    have h2:=h n (by omega)
    grind
theorem sumRange_add (f g : Nat→ Rat) (n : Nat) :
  sumRange (fun k=>f k + g k) n=sumRange f n + sumRange g n:=by
 induction n with
 | zero=>simp [sumRange]; grind
 | succ n ih =>
  rw [sumRange_succ,sumRange_succ,sumRange_succ,ih]
  grind
theorem sumRange_mul_left (c : Rat) (f : Nat→ Rat) (n : Nat) :
  sumRange (fun k=>c * f k) n=c * sumRange f n:=by
 induction n with
 | zero=>simp [sumRange]
 | succ n ih =>
  rw [sumRange_succ,sumRange_succ,ih]
  grind
theorem sumRange_split (f : Nat→ Rat) (a b : Nat) :
  sumRange f (a + b)=sumRange f a + sumRange (fun k=>f (a + k)) b:=by
 induction b with
 | zero=>simp [sumRange]; grind
 | succ b ih =>
  rw [show a + (b + 1)=(a + b) + 1 by omega,sumRange_succ,sumRange_succ,ih]
  grind
theorem sumRange_split_two_eighty (f : Nat→ Rat) (N : Nat) (hN : 80 ≤ N) :
  sumRange f (N + 1)=f 0 + f 1 + sumIco f 2 80 + sumIco f 80 (N + 1):=by
 have h1 : N + 1=80 + (N + 1 - 80):=by omega
 have h2 : (80 : Nat)=2 + (80 - 2):=by omega
 rw [h1,sumRange_split,h2,sumRange_split]
 simp only [sumIco,sumRange]
 grind
theorem sumIco_le {f g : Nat→ Rat} {lo hi : Nat}
    (h : ∀ q,lo ≤ q→ q < hi→ f q ≤ g q) :
    sumIco f lo hi ≤ sumIco g lo hi :=
  sumRange_le fun k hk=>h (lo + k) (by omega) (by omega)
theorem sumIco_weighted_le_both {w W a A : Nat→ Rat} {lo hi : Nat}
    (hw : ∀ q,lo ≤ q→ q < hi→ 0 ≤ w q∧w q ≤ W q)
    (ha : ∀ q,lo ≤ q→ q < hi→ 0 ≤ a q∧a q ≤ A q) :
    sumIco (fun q=>w q * a q) lo hi ≤ sumIco (fun q=>W q * A q) lo hi :=
  sumIco_le fun q hlo hhi =>
    rat_mul_le_mul_both (hw q hlo hhi).1 (hw q hlo hhi).2 (ha q hlo hhi).1 (ha q hlo hhi).2
theorem sumIco_mul_left (c : Rat) (f : Nat→ Rat) (lo hi : Nat) :
  sumIco (fun q=>c * f q) lo hi=c * sumIco f lo hi :=
 sumRange_mul_left c (fun k=>f (lo + k)) (hi - lo)
private theorem ratProd_nonneg (xs : List Rat) (h : ∀ x ∈ xs,0 ≤ x) :
  0 ≤ ratProd xs:=by
 induction xs with
 | nil=>decide +kernel
 | cons x xs ih =>
  simp only [ratProd]
  exact Rat.mul_nonneg (h x List.mem_cons_self)
   (ih fun y hy=>h y (List.mem_cons_of_mem x hy))
private theorem ratProd_le_one_of_le_one (xs : List Rat)
   (h0 : ∀ x ∈ xs,0 ≤ x) (h1 : ∀ x ∈ xs,x ≤ 1) :
   ratProd xs ≤ 1:=by
 induction xs with
 | nil=>decide +kernel
 | cons x xs ih =>
   simp only [ratProd]
   have hx0:=h0 x List.mem_cons_self
   have hx1:=h1 x List.mem_cons_self
   have hp0:=ratProd_nonneg xs (fun y hy=>h0 y (List.mem_cons_of_mem x hy))
   have hp1:=ih (fun y hy=>h0 y (List.mem_cons_of_mem x hy))
                  (fun y hy=>h1 y (List.mem_cons_of_mem x hy))
   have hmul : x * ratProd xs ≤ 1 * 1:=rat_mul_le_mul_both hx0 hx1 hp0 hp1
   grind
private theorem ratSum_ge_len_of_ge_one (xs : List Rat) (h : ∀ x ∈ xs,1 ≤ x) :
  (xs.length : Rat) ≤ ratSum xs:=by
 induction xs with
 | nil=>decide +kernel
 | cons x xs ih =>
  simp only [List.length_cons,ratSum,Rat.natCast_add]
  have hx:=h x List.mem_cons_self
  have hxs:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
  grind
private theorem extract_mem (xs : List Rat) {x : Rat} (hx : x ∈ xs) :
    ∃ ys : List Rat,
      xs.length=ys.length + 1 ∧
      (∀ z ∈ ys,z ∈ xs) ∧
      (∀ z ∈ xs,z=x∨z ∈ ys) ∧
      ratSum xs=x + ratSum ys ∧
      ratProd xs=x * ratProd ys:=by
  induction xs with
  | nil=>cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · refine ⟨tl,rfl,fun z hz=>List.mem_cons_of_mem x hz,
        fun z hz=>List.mem_cons.mp hz,rfl,rfl⟩
    · obtain ⟨ys,hlen,hsub,hcov,hsum,hprod⟩:=ih htl
      refine ⟨hd :: ys,?_,?_,?_,?_,?_⟩
      · simp [hlen]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hys
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem hd (hsub z hys)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | htl'
        · exact .inr List.mem_cons_self
        · rcases hcov z htl' with rfl | hys
          · exact .inl rfl
          · exact .inr (List.mem_cons_of_mem hd hys)
      · simp only [ratSum,hsum]
        grind
      · simp only [ratProd,hprod]
        grind
theorem amgm_list (xs : List Rat) (hnn : ∀ x ∈ xs,0 ≤ x)
   (hsum : ratSum xs ≤ (xs.length : Rat)) :
   ratProd xs ≤ 1:=by
 suffices ∀ n : Nat,∀ l : List Rat,l.length=n→
     (∀ x ∈ l,0 ≤ x)→ ratSum l ≤ (l.length : Rat)→ ratProd l ≤ 1 from
   this xs.length xs rfl hnn hsum
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
   intro l hlen h0 hs
   by_cases hall1 : ∀ x ∈ l,x ≤ 1
   · exact ratProd_le_one_of_le_one l h0 hall1
   · have hex_gt : ∃ b ∈ l,1 < b:=by
       apply Classical.byContradiction
       intro hno
       apply hall1
       intro x hx
       by_cases hgt : 1 < x
       · exact False.elim (hno ⟨x,hx,hgt⟩)
       · grind
     obtain ⟨b,hb_mem,hb_gt⟩:=hex_gt
     obtain ⟨l₁,hlen₁,hsub₁,_,hsum₁,hprod₁⟩:=extract_mem l hb_mem
     have hex_lt : ∃ a ∈ l₁,a < 1:=by
       apply Classical.byContradiction
       intro hno
       have hge₁ : ∀ z ∈ l₁,1 ≤ z:=by
         intro z hz
         by_cases hlt : z < 1
         · exact False.elim (hno ⟨z,hz,hlt⟩)
         · grind
       have hsum_l₁ := ratSum_ge_len_of_ge_one l₁ hge₁
       have hlen_rat : (l.length : Rat)=(l₁.length : Rat) + 1:=by
         rw [hlen₁,Rat.natCast_add]; rfl
       grind
     obtain ⟨a,ha_mem,ha_lt⟩:=hex_lt
     obtain ⟨ys,hlen₂,hsub₂,_,hsum₂,hprod₂⟩:=extract_mem l₁ ha_mem
     have ha0 : 0 ≤ a:=h0 a (hsub₁ a ha_mem)
     let c : Rat:=a + b - 1
     let zs : List Rat:=c :: ys
     have hzs_len : zs.length < n:=by
       simp only [zs,List.length_cons]
       omega
     have hzs_0 : ∀ x ∈ zs,0 ≤ x:=by
       intro x hx
       rcases List.mem_cons.mp hx with rfl | hys
       · grind
       · exact h0 x (hsub₁ x (hsub₂ x hys))
     have hzs_sum : ratSum zs ≤ (zs.length : Rat):=by
       simp only [zs,ratSum,List.length_cons,Rat.natCast_add]
       have hlen_rat : (l.length : Rat)=(ys.length : Rat) + 2:=by
         have : l.length=ys.length + 2:=by omega
         rw [this,Rat.natCast_add]; rfl
       grind
     have hzs_prod : ratProd zs ≤ 1:=ih zs.length hzs_len zs rfl hzs_0 hzs_sum
     have hys_nn : 0 ≤ ratProd ys :=
       ratProd_nonneg ys fun x hx=>h0 x (hsub₁ x (hsub₂ x hx))
     have hab_le_c : a * b ≤ c:=by
       have hprod_pos : 0 ≤ (1 - a) * (b - 1):=Rat.mul_nonneg (by grind) (by grind)
       grind
     have hl_prod : ratProd l=(a * b) * ratProd ys:=by
       rw [hprod₁,hprod₂]
       grind
     have hstep : (a * b) * ratProd ys ≤ c * ratProd ys :=
       rat_mul_le_mul_of_nonneg_right hys_nn hab_le_c
     simp only [zs,ratProd] at hzs_prod
     grind
theorem amgm_two (m n : Nat) (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
   (h : (m : Rat) * x + (n : Rat) * y ≤ (m : Rat) + (n : Rat)) :
   x ^ m * y ^ n ≤ 1:=by
 let xs : List Rat:=List.replicate m x ++ List.replicate n y
 have hnn : ∀ z ∈ xs,0 ≤ z:=by
   intro z hz
   rcases List.mem_append.mp hz with h1 | h2
   · rw [List.eq_of_mem_replicate h1]; exact hx
   · rw [List.eq_of_mem_replicate h2]; exact hy
 have hsum : ratSum xs ≤ (xs.length : Rat):=by
   simp only [xs,ratSum_append,ratSum_replicate,List.length_append,List.length_replicate,
     Rat.natCast_add]
   exact h
 have hprod:=amgm_list xs hnn hsum
 simp only [xs,ratProd_append,ratProd_replicate] at hprod
 exact hprod
def natChoose : Nat→ Nat→ Nat
 | _,0=>1
 | 0,_ + 1=>0
 | n + 1,k + 1=>natChoose n k + natChoose n (k + 1)
def natFact : Nat→ Nat
 | 0=>1
 | n + 1=>(n + 1) * natFact n
theorem natFact_pos (n : Nat) : 0 < natFact n:=by
 induction n with
 | zero=>decide
 | succ n ih=>exact Nat.mul_pos (Nat.succ_pos n) ih
theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k=0:=by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero=>omega
    | succ k=>rfl
  | succ n ih =>
    cases k with
    | zero=>omega
    | succ k =>
      simp only [natChoose]
      rw [ih (by omega),ih (by omega)]
theorem natChoose_le_succ_left (n k : Nat) : natChoose n k ≤ natChoose (n + 1) k:=by
 cases k with
 | zero=>simp [natChoose]
 | succ k=>simp [natChoose]
theorem natChoose_succ_right (n k : Nat) :
   (k + 1) * natChoose n (k + 1)=(n - k) * natChoose n k:=by
 induction n generalizing k with
 | zero=>simp [natChoose]
 | succ n ih =>
   cases k with
   | zero =>
     simp only [natChoose,Nat.sub_zero,Nat.mul_one]
     have h1:=ih 0
     simp only [natChoose,Nat.sub_zero,Nat.mul_one] at h1
     omega
   | succ k =>
     simp only [natChoose]
     have h1:=ih k
     have h2:=ih (k + 1)
     by_cases hkn : k + 1 ≤ n
     · have hsplit : (k + 1 + 1) * (natChoose n (k + 1) + natChoose n (k + 1 + 1)) =
           (k + 1) * natChoose n (k + 1) + natChoose n (k + 1) +
             (k + 1 + 1) * natChoose n (k + 1 + 1):=by
         rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
       rw [hsplit,h1,h2]
       have hsub1 : n - k=1 + (n - (k + 1)):=by omega
       have hsub2 : n + 1 - (k + 1)=n - k:=by omega
       rw [hsub2,Nat.mul_add]
       have hmul : (n - k) * natChoose n (k + 1) =
           natChoose n (k + 1) + (n - (k + 1)) * natChoose n (k + 1):=by
         rw [hsub1,Nat.add_mul,Nat.one_mul]
       omega
     · have hz1 : natChoose n (k + 1) = 0 := natChoose_eq_zero_of_lt (by omega)
       have hz2 : natChoose n (k + 1 + 1)=0:=natChoose_eq_zero_of_lt (by omega)
       have hsub : n + 1 - (k + 1)=0:=by omega
       rw [hz1,hz2,hsub]
       simp
theorem natChoose_mul_fact_le_pow (n k : Nat) :
  natChoose n k * natFact k ≤ n ^ k:=by
 induction k with
 | zero=>simp [natChoose,natFact]
 | succ k ih =>
  have hstep : natChoose n (k + 1) * natFact (k + 1) =
    (n - k) * (natChoose n k * natFact k):=by
   simp only [natFact]
   have h:=natChoose_succ_right n k
   calc
    natChoose n (k + 1) * ((k + 1) * natFact k)
      = ((k + 1) * natChoose n (k + 1)) * natFact k:=by ac_rfl
    _=((n - k) * natChoose n k) * natFact k:=by rw [h]
    _=(n - k) * (natChoose n k * natFact k):=by ac_rfl
  rw [hstep,Nat.pow_succ]
  calc
   (n - k) * (natChoose n k * natFact k)
     ≤ n * (n ^ k):=Nat.mul_le_mul (Nat.sub_le n k) ih
   _=n ^ k * n:=by ac_rfl
def binomPMF (N : Nat) (l : Rat) (q : Nat) : Rat :=
 (natChoose N q : Rat) * l ^ q * (1 - l) ^ (N - q)
theorem binomPMF_nonneg (N : Nat) {l : Rat} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (q : Nat) :
    0 ≤ binomPMF N l q:=by
  unfold binomPMF
  apply Rat.mul_nonneg
  · apply Rat.mul_nonneg
    · exact Rat.natCast_nonneg
    · exact rat_pow_nonneg hl0 q
  · exact rat_pow_nonneg (by grind) (N - q)
theorem pow_binom_mono_inc {N q : Nat} {l₁ l₂ : Rat} (hq : q ≤ N)
    (hl1 : 0 < l₁) (hle : l₁ ≤ l₂) (hl2 : l₂ < 1) (hpeak : (N : Rat) * l₂ ≤ (q : Rat)) :
    l₁ ^ q * (1 - l₁) ^ (N - q) ≤ l₂ ^ q * (1 - l₂) ^ (N - q):=by
  have hl2_pos : 0 < l₂ := by grind
  have h1l2_pos : 0 < 1 - l₂ := by grind
  have h1l1_nonneg : 0 ≤ 1 - l₁ := by grind
  have hx : 0 ≤ l₁ / l₂ := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (rat_inv_nonneg_of_pos hl2_pos)
  have hy : 0 ≤ (1 - l₁) / (1 - l₂):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg h1l1_nonneg (rat_inv_nonneg_of_pos h1l2_pos)
  have hN_split : ((N - q : Nat) : Rat)=(N : Rat) - (q : Rat):=by
    have he : N - q + q=N:=by omega
    have:=congrArg (Nat.cast (R:=Rat)) he
    rw [Rat.natCast_add] at this
    grind
  have hsum : (q : Rat) * (l₁ / l₂) + ((N - q : Nat) : Rat) * ((1 - l₁) / (1 - l₂)) ≤
      (q : Rat) + ((N - q : Nat) : Rat):=by
    rw [hN_split]
    have hd_pos : 0 < l₂ * (1 - l₂):=Rat.mul_pos hl2_pos h1l2_pos
    have hdiff_le : (l₂ - l₁) * ((N : Rat) * l₂ - (q : Rat)) ≤ 0:=by
      have : 0 ≤ (l₂ - l₁) * ((q : Rat) - (N : Rat) * l₂) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    have hident :
        (q : Rat) * (l₁ / l₂) + ((N : Rat) - (q : Rat)) * ((1 - l₁) / (1 - l₂)) - (N : Rat) =
        ((l₂ - l₁) * ((N : Rat) * l₂ - (q : Rat))) / (l₂ * (1 - l₂)):=by
      have hne1 : l₂ ≠ 0:=rat_ne_zero_of_pos hl2_pos
      have hne2 : 1 - l₂ ≠ 0:=rat_ne_zero_of_pos h1l2_pos
      have hne3 : l₂ * (1 - l₂) ≠ 0:=rat_ne_zero_of_pos hd_pos
      apply rat_mul_right_cancel hne3
      have hL1 : l₁ / l₂ * (l₂ * (1 - l₂))=l₁ * (1 - l₂):=by
        simp only [Rat.div_def]
        calc l₁ * l₂⁻¹ * (l₂ * (1 - l₂)) = l₁ * (l₂⁻¹ * l₂) * (1 - l₂) := by grind
          _=l₁ * 1 * (1 - l₂):=by rw [Rat.inv_mul_cancel _ hne1]
          _=l₁ * (1 - l₂):=by grind
      have hL2 : (1 - l₁) / (1 - l₂) * (l₂ * (1 - l₂))=(1 - l₁) * l₂ := by
        simp only [Rat.div_def]
        calc (1 - l₁) * (1 - l₂)⁻¹ * (l₂ * (1 - l₂))
            = (1 - l₁) * ((1 - l₂)⁻¹ * (1 - l₂)) * l₂ := by grind
          _=(1 - l₁) * 1 * l₂ := by rw [Rat.inv_mul_cancel _ hne2]
          _=(1 - l₁) * l₂ := by grind
      have hR : ((l₂ - l₁) * ((N : Rat) * l₂ - (q : Rat))) / (l₂ * (1 - l₂)) *
          (l₂ * (1 - l₂))=(l₂ - l₁) * ((N : Rat) * l₂ - (q : Rat)):=by
        simp only [Rat.div_def]
        rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hne3,Rat.mul_one]
      rw [hR]
      calc ((q : Rat) * (l₁ / l₂) + ((N : Rat) - (q : Rat)) * ((1 - l₁) / (1 - l₂)) - (N : Rat)) *
            (l₂ * (1 - l₂))
          = (q : Rat) * (l₁ / l₂ * (l₂ * (1 - l₂))) +
            ((N : Rat) - (q : Rat)) * ((1 - l₁) / (1 - l₂) * (l₂ * (1 - l₂))) -
            (N : Rat) * (l₂ * (1 - l₂)):=by grind
        _=(q : Rat) * (l₁ * (1 - l₂)) + ((N : Rat) - (q : Rat)) * ((1 - l₁) * l₂) -
            (N : Rat) * (l₂ * (1 - l₂)):=by rw [hL1,hL2]
        _=(l₂ - l₁) * ((N : Rat) * l₂ - (q : Rat)):=by grind
    have hdiv_le : ((l₂ - l₁) * ((N : Rat) * l₂ - (q : Rat))) / (l₂ * (1 - l₂)) ≤ 0:=by
      rw [Rat.div_def]
      have:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hd_pos) hdiff_le
      grind
    grind
  have ham:=amgm_two q (N - q) (l₁ / l₂) ((1 - l₁) / (1 - l₂)) hx hy hsum
  rw [rat_div_pow,rat_div_pow] at ham
  have hden_pos : 0 < l₂ ^ q * (1 - l₂) ^ (N - q) :=
    Rat.mul_pos (rat_pow_pos hl2_pos q) (rat_pow_pos h1l2_pos (N - q))
  have hcomb : (l₁ ^ q / l₂ ^ q) * ((1 - l₁) ^ (N - q) / (1 - l₂) ^ (N - q)) =
      (l₁ ^ q * (1 - l₁) ^ (N - q)) / (l₂ ^ q * (1 - l₂) ^ (N - q)):=by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [hcomb] at ham
  exact (rat_div_le_one_iff hden_pos).mp ham
theorem pow_binom_mono_dec {N q : Nat} {l₁ l₂ : Rat} (hq : q ≤ N)
    (hl1 : 0 < l₁) (hle : l₁ ≤ l₂) (hl2 : l₂ < 1) (hpeak : (q : Rat) ≤ (N : Rat) * l₁) :
    l₂ ^ q * (1 - l₂) ^ (N - q) ≤ l₁ ^ q * (1 - l₁) ^ (N - q):=by
  have h1l1_pos : 0 < 1 - l₁ := by grind
  have h1l2_nonneg : 0 ≤ 1 - l₂ := by grind
  have hx : 0 ≤ l₂ / l₁ := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (rat_inv_nonneg_of_pos hl1)
  have hy : 0 ≤ (1 - l₂) / (1 - l₁):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg h1l2_nonneg (rat_inv_nonneg_of_pos h1l1_pos)
  have hN_split : ((N - q : Nat) : Rat)=(N : Rat) - (q : Rat):=by
    have he : N - q + q=N:=by omega
    have:=congrArg (Nat.cast (R:=Rat)) he
    rw [Rat.natCast_add] at this
    grind
  have hsum : (q : Rat) * (l₂ / l₁) + ((N - q : Nat) : Rat) * ((1 - l₂) / (1 - l₁)) ≤
      (q : Rat) + ((N - q : Nat) : Rat):=by
    rw [hN_split]
    have hd_pos : 0 < l₁ * (1 - l₁):=Rat.mul_pos hl1 h1l1_pos
    have hdiff_le : (l₂ - l₁) * ((q : Rat) - (N : Rat) * l₁) ≤ 0:=by
      have : 0 ≤ (l₂ - l₁) * ((N : Rat) * l₁ - (q : Rat)) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    have hident :
        (q : Rat) * (l₂ / l₁) + ((N : Rat) - (q : Rat)) * ((1 - l₂) / (1 - l₁)) - (N : Rat) =
        ((l₂ - l₁) * ((q : Rat) - (N : Rat) * l₁)) / (l₁ * (1 - l₁)):=by
      have hne1 : l₁ ≠ 0:=rat_ne_zero_of_pos hl1
      have hne2 : 1 - l₁ ≠ 0:=rat_ne_zero_of_pos h1l1_pos
      have hne3 : l₁ * (1 - l₁) ≠ 0:=rat_ne_zero_of_pos hd_pos
      apply rat_mul_right_cancel hne3
      have hL1 : l₂ / l₁ * (l₁ * (1 - l₁))=l₂ * (1 - l₁):=by
        simp only [Rat.div_def]
        calc l₂ * l₁⁻¹ * (l₁ * (1 - l₁)) = l₂ * (l₁⁻¹ * l₁) * (1 - l₁) := by grind
          _=l₂ * 1 * (1 - l₁):=by rw [Rat.inv_mul_cancel _ hne1]
          _=l₂ * (1 - l₁):=by grind
      have hL2 : (1 - l₂) / (1 - l₁) * (l₁ * (1 - l₁))=(1 - l₂) * l₁ := by
        simp only [Rat.div_def]
        calc (1 - l₂) * (1 - l₁)⁻¹ * (l₁ * (1 - l₁))
            = (1 - l₂) * ((1 - l₁)⁻¹ * (1 - l₁)) * l₁ := by grind
          _=(1 - l₂) * 1 * l₁ := by rw [Rat.inv_mul_cancel _ hne2]
          _=(1 - l₂) * l₁ := by grind
      have hR : ((l₂ - l₁) * ((q : Rat) - (N : Rat) * l₁)) / (l₁ * (1 - l₁)) *
          (l₁ * (1 - l₁))=(l₂ - l₁) * ((q : Rat) - (N : Rat) * l₁):=by
        simp only [Rat.div_def]
        rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hne3,Rat.mul_one]
      rw [hR]
      calc ((q : Rat) * (l₂ / l₁) + ((N : Rat) - (q : Rat)) * ((1 - l₂) / (1 - l₁)) - (N : Rat)) *
            (l₁ * (1 - l₁))
          = (q : Rat) * (l₂ / l₁ * (l₁ * (1 - l₁))) +
            ((N : Rat) - (q : Rat)) * ((1 - l₂) / (1 - l₁) * (l₁ * (1 - l₁))) -
            (N : Rat) * (l₁ * (1 - l₁)):=by grind
        _=(q : Rat) * (l₂ * (1 - l₁)) + ((N : Rat) - (q : Rat)) * ((1 - l₂) * l₁) -
            (N : Rat) * (l₁ * (1 - l₁)):=by rw [hL1,hL2]
        _=(l₂ - l₁) * ((q : Rat) - (N : Rat) * l₁):=by grind
    have hdiv_le : ((l₂ - l₁) * ((q : Rat) - (N : Rat) * l₁)) / (l₁ * (1 - l₁)) ≤ 0:=by
      rw [Rat.div_def]
      have:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hd_pos) hdiff_le
      grind
    grind
  have ham:=amgm_two q (N - q) (l₂ / l₁) ((1 - l₂) / (1 - l₁)) hx hy hsum
  rw [rat_div_pow,rat_div_pow] at ham
  have hden_pos : 0 < l₁ ^ q * (1 - l₁) ^ (N - q) :=
    Rat.mul_pos (rat_pow_pos hl1 q) (rat_pow_pos h1l1_pos (N - q))
  have hcomb : (l₂ ^ q / l₁ ^ q) * ((1 - l₂) ^ (N - q) / (1 - l₁) ^ (N - q)) =
      (l₂ ^ q * (1 - l₂) ^ (N - q)) / (l₁ ^ q * (1 - l₁) ^ (N - q)):=by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [hcomb] at ham
  exact (rat_div_le_one_iff hden_pos).mp ham
theorem binomPMF_mono_inc {N q : Nat} {l₁ l₂ : Rat} (hq : q ≤ N)
    (hl1 : 0 < l₁) (hle : l₁ ≤ l₂) (hl2 : l₂ < 1) (hpeak : (N : Rat) * l₂ ≤ (q : Rat)) :
    binomPMF N l₁ q ≤ binomPMF N l₂ q:=by
  unfold binomPMF
  have hc : (0 : Rat) ≤ (natChoose N q : Rat):=Rat.natCast_nonneg
  have h:=pow_binom_mono_inc hq hl1 hle hl2 hpeak
  calc (natChoose N q : Rat) * l₁ ^ q * (1 - l₁) ^ (N - q)
      = (natChoose N q : Rat) * (l₁ ^ q * (1 - l₁) ^ (N - q)):=by grind
    _ ≤ (natChoose N q : Rat) * (l₂ ^ q * (1 - l₂) ^ (N - q)) :=
        rat_mul_le_mul_of_nonneg_left hc h
    _=(natChoose N q : Rat) * l₂ ^ q * (1 - l₂) ^ (N - q):=by grind
theorem binomPMF_mono_dec {N q : Nat} {l₁ l₂ : Rat} (hq : q ≤ N)
    (hl1 : 0 < l₁) (hle : l₁ ≤ l₂) (hl2 : l₂ < 1) (hpeak : (q : Rat) ≤ (N : Rat) * l₁) :
    binomPMF N l₂ q ≤ binomPMF N l₁ q:=by
  unfold binomPMF
  have hc : (0 : Rat) ≤ (natChoose N q : Rat):=Rat.natCast_nonneg
  have h:=pow_binom_mono_dec hq hl1 hle hl2 hpeak
  calc (natChoose N q : Rat) * l₂ ^ q * (1 - l₂) ^ (N - q)
      = (natChoose N q : Rat) * (l₂ ^ q * (1 - l₂) ^ (N - q)):=by grind
    _ ≤ (natChoose N q : Rat) * (l₁ ^ q * (1 - l₁) ^ (N - q)) :=
        rat_mul_le_mul_of_nonneg_left hc h
    _=(natChoose N q : Rat) * l₁ ^ q * (1 - l₁) ^ (N - q):=by grind
theorem binomPMF_endpoint_bound {N q k : Nat} {l_lo l l_hi B : Rat}
    (hq : q ≤ N) (hlo : 0 < l_lo) (hl1 : l_lo ≤ l) (hl2 : l ≤ l_hi) (hhi : l_hi < 1)
    (hk1 : (k : Rat) ≤ (N : Rat) * l_lo) (hk2 : (N : Rat) * l_hi ≤ ((k + 1 : Nat) : Rat))
    (hB_lo : binomPMF N l_lo q ≤ B) (hB_hi : binomPMF N l_hi q ≤ B) :
    binomPMF N l q ≤ B:=by
  by_cases hqk : q ≤ k
  · have hqk_rat : (q : Rat) ≤ (k : Rat):=Rat.natCast_le_natCast.mpr hqk
    have hdec:=binomPMF_mono_dec hq hlo hl1 (by grind) (by grind)
    grind
  · have hkq : k + 1 ≤ q := by omega
    have hkq_rat : ((k + 1 : Nat) : Rat) ≤ (q : Rat):=Rat.natCast_le_natCast.mpr hkq
    have hinc:=binomPMF_mono_inc hq (by grind) hl2 hhi (by grind)
    grind
theorem binomPMF_succ_ratio_le {N q₀ q : Nat} {l l_hi r : Rat}
    (hq : q₀ ≤ q) (hl0 : 0 ≤ l) (hlle : l ≤ l_hi) (hhi : l_hi < 1)
    (hr : ((N - q₀ : Nat) : Rat) / ((q₀ + 1 : Nat) : Rat) * (l_hi / (1 - l_hi)) ≤ r)
    (hr0 : 0 ≤ r) :
    binomPMF N l (q + 1) ≤ r * binomPMF N l q:=by
  by_cases hqN : q < N
  · have hq1_pos : (0 : Rat) < ((q + 1 : Nat) : Rat):=Rat.natCast_pos.mpr (Nat.succ_pos q)
    have hq01_pos : (0 : Rat) < ((q₀ + 1 : Nat) : Rat):=Rat.natCast_pos.mpr (Nat.succ_pos q₀)
    have h1l_pos : 0 < 1 - l:=by grind
    have h1lhi_pos : 0 < 1 - l_hi:=by grind
    have hchoose : ((q + 1 : Nat) : Rat) * (natChoose N (q + 1) : Rat) =
        ((N - q : Nat) : Rat) * (natChoose N q : Rat):=by
      have h:=congrArg (Nat.cast (R:=Rat)) (natChoose_succ_right N q)
      rw [Rat.natCast_mul,Rat.natCast_mul] at h
      exact h
    have hsub : N - q=(N - (q + 1)) + 1:=by omega
    have hident :
        binomPMF N l (q + 1) =
        (((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat) * (l / (1 - l))) * binomPMF N l q:=by
      unfold binomPMF
      have hne1 : ((q + 1 : Nat) : Rat) ≠ 0:=rat_ne_zero_of_pos hq1_pos
      have hne2 : 1 - l ≠ 0:=rat_ne_zero_of_pos h1l_pos
      have hne : ((q + 1 : Nat) : Rat) * (1 - l) ≠ 0:=rat_ne_zero_of_pos (Rat.mul_pos hq1_pos h1l_pos)
      apply rat_mul_right_cancel hne
      have hpow_sub : (1 - l) ^ (N - q)=(1 - l) ^ (N - (q + 1)) * (1 - l):=by
        rw [hsub,Rat.pow_succ]
      rw [Rat.pow_succ,hpow_sub]
      have hL :
          (natChoose N (q + 1) : Rat) * (l ^ q * l) * (1 - l) ^ (N - (q + 1)) *
            (((q + 1 : Nat) : Rat) * (1 - l)) =
          (((q + 1 : Nat) : Rat) * (natChoose N (q + 1) : Rat)) *
            (l ^ q * l * ((1 - l) ^ (N - (q + 1)) * (1 - l))):=by grind
      rw [hL,hchoose]
      have hR1 : ((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat) * (l / (1 - l)) *
          (((q + 1 : Nat) : Rat) * (1 - l))=((N - q : Nat) : Rat) * l:=by
        simp only [Rat.div_def]
        calc ((N - q : Nat) : Rat) * ((q + 1 : Nat) : Rat)⁻¹ * (l * (1 - l)⁻¹) *
              (((q + 1 : Nat) : Rat) * (1 - l))
            = ((N - q : Nat) : Rat) * l *
              (((q + 1 : Nat) : Rat)⁻¹ * ((q + 1 : Nat) : Rat)) *
              ((1 - l)⁻¹ * (1 - l)):=by grind
          _=((N - q : Nat) : Rat) * l * 1 * 1:=by
              rw [Rat.inv_mul_cancel _ hne1,Rat.inv_mul_cancel _ hne2]
          _=((N - q : Nat) : Rat) * l:=by grind
      calc ((N - q : Nat) : Rat) * (natChoose N q : Rat) *
            (l ^ q * l * ((1 - l) ^ (N - (q + 1)) * (1 - l)))
          = (((N - q : Nat) : Rat) * l) *
            ((natChoose N q : Rat) * l ^ q * ((1 - l) ^ (N - (q + 1)) * (1 - l))):=by grind
        _=(((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat) * (l / (1 - l)) *
            (((q + 1 : Nat) : Rat) * (1 - l))) *
            ((natChoose N q : Rat) * l ^ q * ((1 - l) ^ (N - (q + 1)) * (1 - l))):=by
              rw [hR1]
        _=(((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat) * (l / (1 - l))) *
            ((natChoose N q : Rat) * l ^ q * ((1 - l) ^ (N - (q + 1)) * (1 - l))) *
            (((q + 1 : Nat) : Rat) * (1 - l)):=by grind
    rw [hident]
    have hfrac1 : ((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat) ≤
        ((N - q₀ : Nat) : Rat) / ((q₀ + 1 : Nat) : Rat):=by
      have hnum : ((N - q : Nat) : Rat) ≤ ((N - q₀ : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      have hden : ((q₀ + 1 : Nat) : Rat) ≤ ((q + 1 : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by omega)
      have hcross : ((N - q : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat) ≤
          ((N - q₀ : Nat) : Rat) * ((q + 1 : Nat) : Rat) :=
        rat_mul_le_mul_both Rat.natCast_nonneg hnum (by grind) hden
      have hm:=rat_mul_le_mul_of_nonneg_right
        (rat_inv_nonneg_of_pos (Rat.mul_pos hq1_pos hq01_pos)) hcross
      have hne1 : ((q + 1 : Nat) : Rat) ≠ 0:=rat_ne_zero_of_pos hq1_pos
      have hne2 : ((q₀ + 1 : Nat) : Rat) ≠ 0:=rat_ne_zero_of_pos hq01_pos
      have hL : ((N - q : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat) *
          (((q + 1 : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat))⁻¹ =
          ((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat):=by
        simp only [Rat.div_def,Rat.inv_mul_rev]
        calc ((N - q : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat) *
              (((q₀ + 1 : Nat) : Rat)⁻¹ * ((q + 1 : Nat) : Rat)⁻¹)
            = ((N - q : Nat) : Rat) * (((q₀ + 1 : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat)⁻¹) *
              ((q + 1 : Nat) : Rat)⁻¹ := by grind
          _=((N - q : Nat) : Rat) * 1 * ((q + 1 : Nat) : Rat)⁻¹ := by
              rw [Rat.mul_inv_cancel _ hne2]
          _=((N - q : Nat) : Rat) * ((q + 1 : Nat) : Rat)⁻¹ := by grind
      have hR : ((N - q₀ : Nat) : Rat) * ((q + 1 : Nat) : Rat) *
          (((q + 1 : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat))⁻¹ =
          ((N - q₀ : Nat) : Rat) / ((q₀ + 1 : Nat) : Rat):=by
        simp only [Rat.div_def,Rat.inv_mul_rev]
        calc ((N - q₀ : Nat) : Rat) * ((q + 1 : Nat) : Rat) *
              (((q₀ + 1 : Nat) : Rat)⁻¹ * ((q + 1 : Nat) : Rat)⁻¹)
            = ((N - q₀ : Nat) : Rat) * (((q + 1 : Nat) : Rat) * ((q + 1 : Nat) : Rat)⁻¹) *
              ((q₀ + 1 : Nat) : Rat)⁻¹ := by grind
          _=((N - q₀ : Nat) : Rat) * 1 * ((q₀ + 1 : Nat) : Rat)⁻¹ := by
              rw [Rat.mul_inv_cancel _ hne1]
          _=((N - q₀ : Nat) : Rat) * ((q₀ + 1 : Nat) : Rat)⁻¹ := by grind
      rw [hL,hR] at hm
      exact hm
    have hfrac2 : l / (1 - l) ≤ l_hi / (1 - l_hi):=by
      have hcross : l * (1 - l_hi) ≤ l_hi * (1 - l):=by
        have : l_hi - l ≥ 0:=by grind
        grind
      have hm:=rat_mul_le_mul_of_nonneg_right
        (rat_inv_nonneg_of_pos (Rat.mul_pos h1l_pos h1lhi_pos)) hcross
      have hne1 : 1 - l ≠ 0:=rat_ne_zero_of_pos h1l_pos
      have hne2 : 1 - l_hi ≠ 0:=rat_ne_zero_of_pos h1lhi_pos
      have hL : l * (1 - l_hi) * ((1 - l) * (1 - l_hi))⁻¹ = l / (1 - l):=by
        simp only [Rat.div_def,Rat.inv_mul_rev]
        calc l * (1 - l_hi) * ((1 - l_hi)⁻¹ * (1 - l)⁻¹)
            = l * ((1 - l_hi) * (1 - l_hi)⁻¹) * (1 - l)⁻¹ := by grind
          _=l * 1 * (1 - l)⁻¹ := by rw [Rat.mul_inv_cancel _ hne2]
          _=l * (1 - l)⁻¹ := by grind
      have hR : l_hi * (1 - l) * ((1 - l) * (1 - l_hi))⁻¹ = l_hi / (1 - l_hi):=by
        simp only [Rat.div_def,Rat.inv_mul_rev]
        calc l_hi * (1 - l) * ((1 - l_hi)⁻¹ * (1 - l)⁻¹)
            = l_hi * ((1 - l) * (1 - l)⁻¹) * (1 - l_hi)⁻¹ := by grind
          _=l_hi * 1 * (1 - l_hi)⁻¹ := by rw [Rat.mul_inv_cancel _ hne1]
          _=l_hi * (1 - l_hi)⁻¹ := by grind
      rw [hL,hR] at hm
      exact hm
    have hf1_nn : 0 ≤ ((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hq1_pos)
    have hf2_nn : 0 ≤ l / (1 - l):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg hl0 (rat_inv_nonneg_of_pos h1l_pos)
    have hprod_le : ((N - q : Nat) : Rat) / ((q + 1 : Nat) : Rat) * (l / (1 - l)) ≤ r:=by
      have hm:=rat_mul_le_mul_both hf1_nn hfrac1 hf2_nn hfrac2
      grind
    exact rat_mul_le_mul_of_nonneg_right (binomPMF_nonneg N hl0 (by grind) q) hprod_le
  · have hz : natChoose N (q + 1) = 0 := natChoose_eq_zero_of_lt (by omega)
    have h0 : binomPMF N l (q + 1)=0:=by unfold binomPMF; rw [hz]; simp
    rw [h0]
    exact Rat.mul_nonneg hr0 (binomPMF_nonneg N hl0 (by grind) q)
theorem pow_le_mChoose_mul_fact (m i : Nat) :
   (m + 1) ^ i ≤ natChoose (m + i) i * natFact i:=by
 induction i with
 | zero=>simp [natChoose,natFact]
 | succ i ih =>
   have hstep : natChoose (m + (i + 1)) (i + 1) * natFact (i + 1) =
       (m + 1) * (natChoose (m + (i + 1)) i * natFact i):=by
     simp only [natFact]
     have h:=natChoose_succ_right (m + (i + 1)) i
     have hsub : m + (i + 1) - i=m + 1:=by omega
     rw [hsub] at h
     calc natChoose (m + (i + 1)) (i + 1) * ((i + 1) * natFact i)
         = ((i + 1) * natChoose (m + (i + 1)) (i + 1)) * natFact i:=by ac_rfl
       _=((m + 1) * natChoose (m + (i + 1)) i) * natFact i:=by rw [h]
       _=(m + 1) * (natChoose (m + (i + 1)) i * natFact i):=by ac_rfl
   rw [hstep,Nat.pow_succ]
   have hmono : natChoose (m + i) i ≤ natChoose (m + (i + 1)) i:=by
     have : m + (i + 1)=(m + i) + 1:=by omega
     rw [this]
     exact natChoose_le_succ_left (m + i) i
   calc (m + 1) ^ i * (m + 1)
       = (m + 1) * (m + 1) ^ i:=by ac_rfl
     _ ≤ (m + 1) * (natChoose (m + i) i * natFact i):=Nat.mul_le_mul_left _ ih
     _ ≤ (m + 1) * (natChoose (m + (i + 1)) i * natFact i) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmono)
private theorem one_sub_mul_mChoose_step (m D : Nat) (l : Rat) :
  (1 - l) * sumRange (fun i=>(natChoose (m + 1 + i) i : Rat) * l ^ i) (D + 1) =
  sumRange (fun i=>(natChoose (m + i) i : Rat) * l ^ i) (D + 1) -
   (natChoose (m + 1 + D) D : Rat) * l ^ (D + 1):=by
 induction D with
 | zero =>
  simp only [sumRange,natChoose,Nat.add_zero]
  rw [Rat.pow_zero,Rat.pow_succ,Rat.pow_zero]
  grind
 | succ D ih =>
  rw [sumRange_succ (n:=D + 1),sumRange_succ (n:=D + 1)]
  have hident :
    (1 - l) * (sumRange (fun i=>(natChoose (m + 1 + i) i : Rat) * l ^ i) (D + 1) +
     (natChoose (m + 1 + (D + 1)) (D + 1) : Rat) * l ^ (D + 1)) =
    (1 - l) * sumRange (fun i=>(natChoose (m + 1 + i) i : Rat) * l ^ i) (D + 1) +
     (1 - l) * ((natChoose (m + 1 + (D + 1)) (D + 1) : Rat) * l ^ (D + 1)):=by grind
  rw [hident,ih]
  have hpascal : natChoose (m + 1 + (D + 1)) (D + 1) =
    natChoose (m + 1 + D) D + natChoose (m + (D + 1)) (D + 1):=by
   have h1 : m + 1 + (D + 1)=(m + 1 + D) + 1:=by omega
   have h2 : m + 1 + D=m + (D + 1):=by omega
   rw [h1,natChoose,h2]
  have hpascal_r : (natChoose (m + 1 + (D + 1)) (D + 1) : Rat) =
    (natChoose (m + 1 + D) D : Rat) + (natChoose (m + (D + 1)) (D + 1) : Rat):=by
   rw [hpascal,Rat.natCast_add]
  rw [Rat.pow_succ (q:=l) (n:=D + 1)]
  grind
private theorem one_sub_mul_geom_sum (D : Nat) (l : Rat) :
  (1 - l) * sumRange (fun i=>(natChoose i i : Rat) * l ^ i) (D + 1)=1 - l ^ (D + 1):=by
 have hchoose_self : ∀ i,natChoose i i=1:=by
  intro i
  induction i with
  | zero=>rfl
  | succ i ih =>
   simp only [natChoose,ih,natChoose_eq_zero_of_lt (by omega : i < i + 1),Nat.add_zero]
 induction D with
 | zero =>
  simp only [sumRange,hchoose_self]
  rw [Rat.pow_zero,Rat.pow_succ,Rat.pow_zero]
  grind
 | succ D ih =>
  rw [sumRange_succ (n:=D + 1)]
  have hc : (natChoose (D + 1) (D + 1) : Rat)=1:=by rw [hchoose_self]; rfl
  have hsplit : (1 - l) * (sumRange (fun i=>(natChoose i i : Rat) * l ^ i) (D + 1) +
    (natChoose (D + 1) (D + 1) : Rat) * l ^ (D + 1)) =
   (1 - l) * sumRange (fun i=>(natChoose i i : Rat) * l ^ i) (D + 1) +
    (1 - l) * l ^ (D + 1):=by rw [hc]; grind
  rw [hsplit,ih,Rat.pow_succ (q:=l) (n:=D + 1)]
  grind
theorem one_sub_pow_mul_mChoose_sum_le_one (m D : Nat) {l : Rat}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (1 - l) ^ (m + 1) * sumRange (fun i=>(natChoose (m + i) i : Rat) * l ^ i) (D + 1) ≤ 1:=by
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    rw [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    rw [one_sub_mul_geom_sum]
    have hpow:=rat_pow_nonneg hl0 (D + 1)
    grind
  | succ m ih =>
    have hpow : (1 - l) ^ (m + 1 + 1)=(1 - l) ^ (m + 1) * (1 - l) :=
      Rat.pow_succ (1 - l) (m + 1)
    rw [hpow,Rat.mul_assoc,one_sub_mul_mChoose_step]
    have hnn : 0 ≤ (natChoose (m + 1 + D) D : Rat) * l ^ (D + 1) :=
      Rat.mul_nonneg Rat.natCast_nonneg (rat_pow_nonneg hl0 (D + 1))
    have hle : sumRange (fun i=>(natChoose (m + i) i : Rat) * l ^ i) (D + 1) -
        (natChoose (m + 1 + D) D : Rat) * l ^ (D + 1) ≤
        sumRange (fun i=>(natChoose (m + i) i : Rat) * l ^ i) (D + 1):=by grind
    have hpow_nn : 0 ≤ (1 - l) ^ (m + 1):=rat_pow_nonneg (by grind) (m + 1)
    have hmul:=rat_mul_le_mul_of_nonneg_left hpow_nn hle
    grind
def taylorSum (D : Nat) (x : Rat) : Rat :=
 sumRange (fun i=>x ^ i / (natFact i : Rat)) (D + 1)
theorem taylorSum_ge_one (D : Nat) {x : Rat} (hx : 0 ≤ x) : 1 ≤ taylorSum D x:=by
  unfold taylorSum
  induction D with
  | zero =>
    simp only [sumRange,natFact]
    rw [Rat.pow_zero]
    decide +kernel
  | succ D ih =>
    rw [sumRange_succ (n:=D + 1)]
    have hterm : 0 ≤ x ^ (D + 1) / (natFact (D + 1) : Rat):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_pow_nonneg hx (D + 1))
        (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (natFact_pos (D + 1))))
    grind
theorem one_sub_pow_le_inv_taylor {M : Nat} (hM : 0 < M) (D : Nat) {l x : Rat}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx0 : 0 ≤ x) (hxl : x ≤ (M : Rat) * l) :
    (1 - l) ^ M ≤ 1 / taylorSum D x:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hts_le : taylorSum D x ≤
      sumRange (fun i=>(natChoose (m + i) i : Rat) * l ^ i) (D + 1):=by
    unfold taylorSum
    apply sumRange_le
    intro i _
    have hpow_x : x ^ i ≤ (((m + 1 : Nat) : Rat) * l) ^ i :=
      rat_pow_le_pow_of_le hx0 hxl i
    have hmul_pow : (((m + 1 : Nat) : Rat) * l) ^ i=(((m + 1) ^ i : Nat) : Rat) * l ^ i:=by
      rw [rat_mul_pow,rat_natCast_pow]
    have hm_le : (((m + 1) ^ i : Nat) : Rat) ≤ (natChoose (m + i) i : Rat) * (natFact i : Rat):=by
      have h:=Rat.natCast_le_natCast.mpr (pow_le_mChoose_mul_fact m i)
      rw [Rat.natCast_mul] at h
      exact h
    have hf_pos : (0 : Rat) < (natFact i : Rat):=Rat.natCast_pos.mpr (natFact_pos i)
    have hf_ne : (natFact i : Rat) ≠ 0:=rat_ne_zero_of_pos hf_pos
    have hnum : x ^ i ≤ (natChoose (m + i) i : Rat) * (natFact i : Rat) * l ^ i:=by
      have h1 : (((m + 1) ^ i : Nat) : Rat) * l ^ i ≤
          ((natChoose (m + i) i : Rat) * (natFact i : Rat)) * l ^ i :=
        rat_mul_le_mul_of_nonneg_right (rat_pow_nonneg hl0 i) hm_le
      grind
    have hdiv:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hf_pos) hnum
    rw [Rat.div_def]
    have hR : (natChoose (m + i) i : Rat) * (natFact i : Rat) * l ^ i * (natFact i : Rat)⁻¹ =
        (natChoose (m + i) i : Rat) * l ^ i:=by
      calc (natChoose (m + i) i : Rat) * (natFact i : Rat) * l ^ i * (natFact i : Rat)⁻¹
          = (natChoose (m + i) i : Rat) * l ^ i * ((natFact i : Rat) * (natFact i : Rat)⁻¹):=by grind
        _=(natChoose (m + i) i : Rat) * l ^ i * 1:=by rw [Rat.mul_inv_cancel _ hf_ne]
        _=(natChoose (m + i) i : Rat) * l ^ i:=by grind
    rw [hR] at hdiv
    exact hdiv
  have h1:=one_sub_pow_mul_mChoose_sum_le_one m D hl0 hl1
  have hpow_nn : 0 ≤ (1 - l) ^ (m + 1):=rat_pow_nonneg (by grind) (m + 1)
  have h2 : (1 - l) ^ (m + 1) * taylorSum D x ≤ 1:=by
    have:=rat_mul_le_mul_of_nonneg_left hpow_nn hts_le
    grind
  have hts_pos : 0 < taylorSum D x:=by have:=taylorSum_ge_one D hx0; grind
  have hts_ne : taylorSum D x ≠ 0:=rat_ne_zero_of_pos hts_pos
  have h3:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hts_pos) h2
  rw [Rat.div_def]
  have hL : (1 - l) ^ (m + 1) * taylorSum D x * (taylorSum D x)⁻¹ = (1 - l) ^ (m + 1):=by
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ hts_ne,Rat.mul_one]
  rw [hL] at h3
  exact h3
theorem binomPMF_le_taylor_majorant {N q qmax D : Nat} {l x eHi : Rat}
    (hq : q ≤ qmax) (hqmax : qmax < N)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hx0 : 0 ≤ x) (hxl : x ≤ ((N - qmax : Nat) : Rat) * l)
    (he : 1 / taylorSum D x ≤ eHi) :
    binomPMF N l q ≤ ((N : Rat) * l) ^ q / (natFact q : Rat) * eHi:=by
  unfold binomPMF
  have hchoose : (natChoose N q : Rat) ≤ (N : Rat) ^ q / (natFact q : Rat):=by
    have hnat : (natChoose N q : Rat) * (natFact q : Rat) ≤ ((N ^ q : Nat) : Rat):=by
      have h:=Rat.natCast_le_natCast.mpr (natChoose_mul_fact_le_pow N q)
      rw [Rat.natCast_mul] at h
      exact h
    rw [rat_natCast_pow] at hnat
    have hf_pos : (0 : Rat) < (natFact q : Rat):=Rat.natCast_pos.mpr (natFact_pos q)
    have hf_ne : (natFact q : Rat) ≠ 0:=rat_ne_zero_of_pos hf_pos
    have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hf_pos) hnat
    rw [Rat.div_def]
    have hL : (natChoose N q : Rat) * (natFact q : Rat) * (natFact q : Rat)⁻¹ =
        (natChoose N q : Rat):=by
      rw [Rat.mul_assoc,Rat.mul_inv_cancel _ hf_ne,Rat.mul_one]
    rw [hL] at hm
    exact hm
  have hpart1 : (natChoose N q : Rat) * l ^ q ≤ ((N : Rat) * l) ^ q / (natFact q : Rat):=by
    have hm:=rat_mul_le_mul_of_nonneg_right (rat_pow_nonneg hl0 q) hchoose
    rw [rat_mul_pow]
    simp only [Rat.div_def] at hm ⊢
    grind
  have hpart2 : (1 - l) ^ (N - q) ≤ eHi:=by
    have hant : (1 - l) ^ (N - q) ≤ (1 - l) ^ (N - qmax) :=
      rat_pow_antitone (by grind) (by grind) (by omega)
    have hinv:=one_sub_pow_le_inv_taylor (by omega : 0 < N - qmax) D hl0 hl1 hx0 hxl
    grind
  have hnn1 : 0 ≤ (natChoose N q : Rat) * l ^ q :=
    Rat.mul_nonneg Rat.natCast_nonneg (rat_pow_nonneg hl0 q)
  have hnn2 : 0 ≤ (1 - l) ^ (N - q):=rat_pow_nonneg (by grind) (N - q)
  exact rat_mul_le_mul_both hnn1 hpart1 hnn2 hpart2
theorem geom_sum_exact (r : Rat) (M : Nat) :
  (1 - r) * sumRange (fun k=>r ^ k) M + r ^ M=1:=by
 induction M with
 | zero=>simp [sumRange,Rat.pow_zero]; grind
 | succ M ih =>
  rw [sumRange_succ,Rat.pow_succ]
  grind
theorem geom_sum1_exact (r : Rat) (M : Nat) :
  (1 - r) ^ 2 * sumRange (fun k=>(k : Rat) * r ^ k) M +
   r ^ M * ((M : Rat) * (1 - r) + r)=r:=by
 induction M with
 | zero=>simp [sumRange,Rat.pow_zero]; grind
 | succ M ih =>
  rw [sumRange_succ,Rat.natCast_add,Rat.pow_succ (q:=r) (n:=M)]
  have hsq : (1 - r) ^ 2=(1 - r) * (1 - r):=by
   rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  grind
theorem geom_sum2_exact (r : Rat) (M : Nat) :
  (1 - r) ^ 3 * sumRange (fun k=>(k : Rat) * ((k : Rat) - 1) * r ^ k) M +
   r ^ M * ((M : Rat) * ((M : Rat) - 1) * (1 - r) ^ 2 +
    2 * (M : Rat) * r * (1 - r) + 2 * r ^ 2)=2 * r ^ 2:=by
 induction M with
 | zero=>simp [sumRange,Rat.pow_zero]; grind
 | succ M ih =>
  rw [sumRange_succ,Rat.natCast_add,Rat.pow_succ (q:=r) (n:=M)]
  have h2 : (1 - r) ^ 2=(1 - r) * (1 - r):=by
   rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  have h3 : (1 - r) ^ 3=(1 - r) * (1 - r) * (1 - r):=by
   rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  have hr2 : r ^ 2=r * r:=by
   rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
  grind
theorem nat_mul_pred_nonneg (M : Nat) : (0 : Rat) ≤ (M : Rat) * ((M : Rat) - 1):=by
 cases M with
 | zero=>decide +kernel
 | succ M =>
  have h1 : (0 : Rat) ≤ ((M + 1 : Nat) : Rat):=Rat.natCast_nonneg
  have h2 : (0 : Rat) ≤ ((M + 1 : Nat) : Rat) - 1:=by
   rw [Rat.natCast_add]
   have hM : (0 : Rat) ≤ (M : Rat):=Rat.natCast_nonneg
   grind
  exact Rat.mul_nonneg h1 h2
theorem geom_sum_le {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : Nat) :
    sumRange (fun k=>r ^ k) M ≤ 1 / (1 - r):=by
  have h:=geom_sum_exact r M
  have hrem : 0 ≤ r ^ M:=rat_pow_nonneg hr0 M
  have hle : (1 - r) * sumRange (fun k=>r ^ k) M ≤ 1:=by grind
  have hpos : 0 < 1 - r:=by grind
  have hne : 1 - r ≠ 0:=rat_ne_zero_of_pos hpos
  have hm:=rat_mul_le_mul_of_nonneg_left (rat_inv_nonneg_of_pos hpos) hle
  rw [Rat.div_def]
  have hL : (1 - r)⁻¹ * ((1 - r) * sumRange (fun k=>r ^ k) M)=sumRange (fun k=>r ^ k) M:=by
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hne,Rat.one_mul]
  grind
theorem geom_sum1_le {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : Nat) :
    sumRange (fun k=>(k : Rat) * r ^ k) M ≤ r / (1 - r) ^ 2:=by
  have h:=geom_sum1_exact r M
  have hrem : 0 ≤ r ^ M * ((M : Rat) * (1 - r) + r):=by
    apply Rat.mul_nonneg (rat_pow_nonneg hr0 M)
    have h1 : 0 ≤ (M : Rat) * (1 - r):=Rat.mul_nonneg Rat.natCast_nonneg (by grind)
    grind
  have hle : (1 - r) ^ 2 * sumRange (fun k=>(k : Rat) * r ^ k) M ≤ r:=by grind
  have hpos : 0 < (1 - r) ^ 2:=rat_pow_pos (by grind) 2
  have hne : (1 - r) ^ 2 ≠ 0:=rat_ne_zero_of_pos hpos
  have hm:=rat_mul_le_mul_of_nonneg_left (rat_inv_nonneg_of_pos hpos) hle
  rw [Rat.div_def]
  have hL : ((1 - r) ^ 2)⁻¹ * ((1 - r) ^ 2 * sumRange (fun k=>(k : Rat) * r ^ k) M) =
      sumRange (fun k=>(k : Rat) * r ^ k) M:=by
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hne,Rat.one_mul]
  grind
theorem geom_sum2_le {r : Rat} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : Nat) :
    sumRange (fun k=>(k : Rat) * ((k : Rat) - 1) * r ^ k) M ≤ 2 * r ^ 2 / (1 - r) ^ 3:=by
  have h:=geom_sum2_exact r M
  have hrem : 0 ≤ r ^ M * ((M : Rat) * ((M : Rat) - 1) * (1 - r) ^ 2 +
      2 * (M : Rat) * r * (1 - r) + 2 * r ^ 2):=by
    apply Rat.mul_nonneg (rat_pow_nonneg hr0 M)
    have t1 : 0 ≤ (M : Rat) * ((M : Rat) - 1) * (1 - r) ^ 2 :=
      Rat.mul_nonneg (nat_mul_pred_nonneg M) (rat_pow_nonneg (by grind) 2)
    have t2 : 0 ≤ 2 * (M : Rat) * r * (1 - r):=by
      have hmr : 0 ≤ (M : Rat) * r:=Rat.mul_nonneg Rat.natCast_nonneg hr0
      have h2mr : 0 ≤ 2 * ((M : Rat) * r) * (1 - r) :=
        Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) hmr) (by grind)
      grind
    have t3 : 0 ≤ 2 * r ^ 2:=Rat.mul_nonneg (by decide +kernel) (rat_pow_nonneg hr0 2)
    grind
  have hle : (1 - r) ^ 3 * sumRange (fun k=>(k : Rat) * ((k : Rat) - 1) * r ^ k) M ≤ 2 * r ^ 2:=by
    grind
  have hpos : 0 < (1 - r) ^ 3:=rat_pow_pos (by grind) 3
  have hne : (1 - r) ^ 3 ≠ 0:=rat_ne_zero_of_pos hpos
  have hm:=rat_mul_le_mul_of_nonneg_left (rat_inv_nonneg_of_pos hpos) hle
  rw [Rat.div_def]
  have hL : ((1 - r) ^ 3)⁻¹ * ((1 - r) ^ 3 * sumRange (fun k=>(k : Rat) * ((k : Rat) - 1) * r ^ k) M) =
      sumRange (fun k=>(k : Rat) * ((k : Rat) - 1) * r ^ k) M:=by
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hne,Rat.one_mul]
  grind
private theorem geom_decay_bound {p : Nat→ Rat} {q₀ M : Nat} {A r : Rat}
    (hr0 : 0 ≤ r) (hp0 : p q₀ ≤ A)
    (hstep : ∀ k,k + 1 < M→ p (q₀ + k + 1) ≤ r * p (q₀ + k)) :
    ∀ k < M,p (q₀ + k) ≤ A * r ^ k:=by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.add_zero,Rat.pow_zero]
    grind
  | succ k ih =>
    intro hk
    have h1:=hstep k hk
    have h2:=ih (by omega)
    have h3:=rat_mul_le_mul_of_nonneg_left hr0 h2
    rw [Rat.pow_succ]
    grind
theorem finite_geom_quad_tail {q₀ M : Nat} {r A a b C : Rat} {p f : Nat→ Rat}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : p q₀ ≤ A)
    (hp_nn : ∀ k < M,0 ≤ p (q₀ + k))
    (hp_step : ∀ k,k + 1 < M→ p (q₀ + k + 1) ≤ r * p (q₀ + k))
    (hf : ∀ k < M,
      f (q₀ + k) ≤ a * ((q₀ + k : Nat) : Rat) +
        b * ((q₀ + k : Nat) : Rat) * (((q₀ + k : Nat) : Rat) - 1))
    (hcap :
      a * ((q₀ : Rat) + r / (1 - r)) +
        b * ((q₀ : Rat) * ((q₀ : Rat) - 1) + 2 * (q₀ : Rat) * r / (1 - r) +
          2 * r ^ 2 / (1 - r) ^ 2) ≤ C) :
    sumRange (fun k=>p (q₀ + k) * f (q₀ + k)) M ≤ (C / (1 - r)) * A:=by
  have hdecay:=geom_decay_bound hr0 hp0 hp_step
  let c0 : Rat:=a * (q₀ : Rat) + b * (q₀ : Rat) * ((q₀ : Rat) - 1)
  let c1 : Rat:=a + 2 * b * (q₀ : Rat)
  let c2 : Rat:=b
  have hc0 : 0 ≤ c0:=by
    have t1 : 0 ≤ a * (q₀ : Rat):=Rat.mul_nonneg ha Rat.natCast_nonneg
    have t2 : 0 ≤ b * ((q₀ : Rat) * ((q₀ : Rat) - 1)) :=
      Rat.mul_nonneg hb (nat_mul_pred_nonneg q₀)
    grind
  have hc1 : 0 ≤ c1:=by
    have t1 : 0 ≤ 2 * b * (q₀ : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) hb) Rat.natCast_nonneg
    grind
  have hquad_eq : ∀ k : Nat,
      a * ((q₀ + k : Nat) : Rat) + b * ((q₀ + k : Nat) : Rat) * (((q₀ + k : Nat) : Rat) - 1) =
      c0 + c1 * (k : Rat) + c2 * ((k : Rat) * ((k : Rat) - 1)):=by
    intro k
    rw [Rat.natCast_add]
    grind
  have hterm_le : sumRange (fun k=>p (q₀ + k) * f (q₀ + k)) M ≤
      sumRange (fun k=>A * (c0 * r ^ k + c1 * ((k : Rat) * r ^ k) +
        c2 * ((k : Rat) * ((k : Rat) - 1) * r ^ k))) M:=by
    apply sumRange_le
    intro k hk
    have hu_nn : 0 ≤ c0 + c1 * (k : Rat) + c2 * ((k : Rat) * ((k : Rat) - 1)):=by
      have t1 : 0 ≤ c1 * (k : Rat):=Rat.mul_nonneg hc1 Rat.natCast_nonneg
      have t2 : 0 ≤ c2 * ((k : Rat) * ((k : Rat) - 1)) :=
        Rat.mul_nonneg hb (nat_mul_pred_nonneg k)
      grind
    have hfk : f (q₀ + k) ≤ c0 + c1 * (k : Rat) + c2 * ((k : Rat) * ((k : Rat) - 1)):=by
      rw [← hquad_eq k]
      exact hf k hk
    have h1:=rat_mul_le_mul_of_nonneg_left (hp_nn k hk) hfk
    have h2:=rat_mul_le_mul_of_nonneg_right hu_nn (hdecay k hk)
    have heq : A * r ^ k * (c0 + c1 * (k : Rat) + c2 * ((k : Rat) * ((k : Rat) - 1))) =
        A * (c0 * r ^ k + c1 * ((k : Rat) * r ^ k) +
          c2 * ((k : Rat) * ((k : Rat) - 1) * r ^ k)):=by grind
    grind
  rw [sumRange_mul_left,sumRange_add,sumRange_add,
      sumRange_mul_left,sumRange_mul_left,sumRange_mul_left] at hterm_le
  have hs0:=rat_mul_le_mul_of_nonneg_left hc0 (geom_sum_le hr0 hr1 M)
  have hs1:=rat_mul_le_mul_of_nonneg_left hc1 (geom_sum1_le hr0 hr1 M)
  have hs2:=rat_mul_le_mul_of_nonneg_left hb (geom_sum2_le hr0 hr1 M)
  have h1mr_pos : 0 < 1 - r:=by grind
  have h1mr_ne : 1 - r ≠ 0:=rat_ne_zero_of_pos h1mr_pos
  have hcomb :
      c0 * (1 / (1 - r)) + c1 * (r / (1 - r) ^ 2) + c2 * (2 * r ^ 2 / (1 - r) ^ 3) =
      (a * ((q₀ : Rat) + r / (1 - r)) +
        b * ((q₀ : Rat) * ((q₀ : Rat) - 1) + 2 * (q₀ : Rat) * r / (1 - r) +
          2 * r ^ 2 / (1 - r) ^ 2)) / (1 - r):=by
    have hne3 : (1 - r) ^ 3 ≠ 0:=rat_ne_zero_of_pos (rat_pow_pos h1mr_pos 3)
    have hne2 : (1 - r) ^ 2 ≠ 0:=rat_ne_zero_of_pos (rat_pow_pos h1mr_pos 2)
    apply rat_mul_right_cancel hne3
    have h2 : (1 - r) ^ 2=(1 - r) * (1 - r):=by
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
    have h3 : (1 - r) ^ 3=(1 - r) * (1 - r) * (1 - r):=by
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,Rat.pow_zero]; grind
    have hd1 : ∀ u : Rat,u / (1 - r) * (1 - r) ^ 3=u * (1 - r) ^ 2:=by
      intro u
      simp only [Rat.div_def]
      calc u * (1 - r)⁻¹ * (1 - r) ^ 3
          = u * ((1 - r)⁻¹ * (1 - r)) * (1 - r) ^ 2:=by rw [h3,h2]; grind
        _=u * 1 * (1 - r) ^ 2:=by rw [Rat.inv_mul_cancel _ h1mr_ne]
        _=u * (1 - r) ^ 2:=by grind
    have hd2 : ∀ u : Rat,u / (1 - r) ^ 2 * (1 - r) ^ 3=u * (1 - r):=by
      intro u
      simp only [Rat.div_def]
      calc u * ((1 - r) ^ 2)⁻¹ * (1 - r) ^ 3
          = u * (((1 - r) ^ 2)⁻¹ * (1 - r) ^ 2) * (1 - r):=by rw [h3,h2]; grind
        _=u * 1 * (1 - r):=by rw [Rat.inv_mul_cancel _ hne2]
        _=u * (1 - r):=by grind
    have hd3 : ∀ u : Rat,u / (1 - r) ^ 3 * (1 - r) ^ 3=u:=by
      intro u
      simp only [Rat.div_def]
      rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hne3,Rat.mul_one]
    have hL :
        (c0 * (1 / (1 - r)) + c1 * (r / (1 - r) ^ 2) + c2 * (2 * r ^ 2 / (1 - r) ^ 3)) *
          (1 - r) ^ 3 =
        c0 * (1 - r) ^ 2 + c1 * (r * (1 - r)) + c2 * (2 * r ^ 2):=by
      calc (c0 * (1 / (1 - r)) + c1 * (r / (1 - r) ^ 2) + c2 * (2 * r ^ 2 / (1 - r) ^ 3)) *
            (1 - r) ^ 3
          = c0 * (1 / (1 - r) * (1 - r) ^ 3) + c1 * (r / (1 - r) ^ 2 * (1 - r) ^ 3) +
            c2 * (2 * r ^ 2 / (1 - r) ^ 3 * (1 - r) ^ 3):=by grind
        _=c0 * (1 * (1 - r) ^ 2) + c1 * (r * (1 - r)) + c2 * (2 * r ^ 2):=by
            rw [hd1,hd2,hd3]
        _=c0 * (1 - r) ^ 2 + c1 * (r * (1 - r)) + c2 * (2 * r ^ 2):=by grind
    rw [hL,hd1]
    have hR :
        (a * ((q₀ : Rat) + r / (1 - r)) +
          b * ((q₀ : Rat) * ((q₀ : Rat) - 1) + 2 * (q₀ : Rat) * r / (1 - r) +
            2 * r ^ 2 / (1 - r) ^ 2)) * (1 - r) ^ 2 =
        a * ((q₀ : Rat) * (1 - r) ^ 2 + r * (1 - r)) +
          b * ((q₀ : Rat) * ((q₀ : Rat) - 1) * (1 - r) ^ 2 +
            2 * (q₀ : Rat) * r * (1 - r) + 2 * r ^ 2):=by
      have ha1 : r / (1 - r) * (1 - r) ^ 2=r * (1 - r):=by
        simp only [Rat.div_def]
        calc r * (1 - r)⁻¹ * (1 - r) ^ 2 = r * ((1 - r)⁻¹ * (1 - r)) * (1 - r) := by rw [h2]; grind
          _=r * 1 * (1 - r):=by rw [Rat.inv_mul_cancel _ h1mr_ne]
          _=r * (1 - r):=by grind
      have hb1 : 2 * (q₀ : Rat) * r / (1 - r) * (1 - r) ^ 2=2 * (q₀ : Rat) * r * (1 - r):=by
        simp only [Rat.div_def]
        calc 2 * (q₀ : Rat) * r * (1 - r)⁻¹ * (1 - r) ^ 2
            = 2 * (q₀ : Rat) * r * ((1 - r)⁻¹ * (1 - r)) * (1 - r):=by rw [h2]; grind
          _=2 * (q₀ : Rat) * r * 1 * (1 - r):=by rw [Rat.inv_mul_cancel _ h1mr_ne]
          _=2 * (q₀ : Rat) * r * (1 - r):=by grind
      have hb2 : 2 * r ^ 2 / (1 - r) ^ 2 * (1 - r) ^ 2=2 * r ^ 2:=by
        simp only [Rat.div_def]
        rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hne2,Rat.mul_one]
      calc (a * ((q₀ : Rat) + r / (1 - r)) +
            b * ((q₀ : Rat) * ((q₀ : Rat) - 1) + 2 * (q₀ : Rat) * r / (1 - r) +
              2 * r ^ 2 / (1 - r) ^ 2)) * (1 - r) ^ 2
          = a * ((q₀ : Rat) * (1 - r) ^ 2 + r / (1 - r) * (1 - r) ^ 2) +
            b * ((q₀ : Rat) * ((q₀ : Rat) - 1) * (1 - r) ^ 2 +
              2 * (q₀ : Rat) * r / (1 - r) * (1 - r) ^ 2 +
              2 * r ^ 2 / (1 - r) ^ 2 * (1 - r) ^ 2):=by grind
        _=a * ((q₀ : Rat) * (1 - r) ^ 2 + r * (1 - r)) +
            b * ((q₀ : Rat) * ((q₀ : Rat) - 1) * (1 - r) ^ 2 +
              2 * (q₀ : Rat) * r * (1 - r) + 2 * r ^ 2):=by rw [ha1,hb1,hb2]
    rw [hR]
    grind
  have hbound_inner :
      c0 * sumRange (fun k=>r ^ k) M +
        c1 * sumRange (fun k=>(k : Rat) * r ^ k) M +
        c2 * sumRange (fun k=>(k : Rat) * ((k : Rat) - 1) * r ^ k) M ≤ C / (1 - r):=by
    have hdiv_le :
        (a * ((q₀ : Rat) + r / (1 - r)) +
          b * ((q₀ : Rat) * ((q₀ : Rat) - 1) + 2 * (q₀ : Rat) * r / (1 - r) +
            2 * r ^ 2 / (1 - r) ^ 2)) / (1 - r) ≤ C / (1 - r):=by
      simp only [Rat.div_def]
      exact rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos h1mr_pos) hcap
    grind
  have hfin:=rat_mul_le_mul_of_nonneg_left hA hbound_inner
  grind
def lastEdgeCap (q : Nat) : Rat :=
 (1 / 2048) * (1121 / 6084) * (q : Rat) +
  (3 / (2048 : Rat) ^ 2) * (q : Rat) * ((q : Rat) - 1)
theorem last_edge_geom_cap :
  ((1 / 2048) * (1121 / 6084)) * ((80 : Rat) + (1 / 5) / (1 - 1 / 5)) +
   (3 / (2048 : Rat) ^ 2) *
    ((80 : Rat) * ((80 : Rat) - 1) + 2 * (80 : Rat) * (1 / 5) / (1 - 1 / 5) +
     2 * (1 / 5 : Rat) ^ 2 / (1 - 1 / 5) ^ 2) ≤ 4 / 335:=by
 decide +kernel
theorem last_edge_tail_bound {N : Nat} (hN : 80 ≤ N) {A : Rat} (hA : 0 ≤ A)
    {p f : Nat→ Rat}
    (hp80 : p 80 ≤ A)
    (hp_nn : ∀ q,80 ≤ q→ q ≤ N→ 0 ≤ p q)
    (hp_step : ∀ q,80 ≤ q→ q < N→ p (q + 1) ≤ (1 / 5) * p q)
    (hf : ∀ q,80 ≤ q→ q ≤ N→ f q ≤ lastEdgeCap q) :
    sumIco (fun q=>p q * f q) 80 (N + 1) ≤ (1 / 67) * A:=by
  unfold sumIco
  have h:=finite_geom_quad_tail (q₀ := 80) (M:=N + 1 - 80)
    (r:=1 / 5) (A:=A) (a:=(1 / 2048) * (1121 / 6084)) (b:=3 / (2048 : Rat) ^ 2)
    (C:=4 / 335) (p:=p) (f:=f)
    (by decide +kernel) (by decide +kernel) hA (by decide +kernel) (by decide +kernel)
    hp80
    (fun k hk=>hp_nn (80 + k) (by omega) (by omega))
    (fun k hk=>hp_step (80 + k) (by omega) (by omega))
    (fun k hk=>hf (80 + k) (by omega) (by omega))
    last_edge_geom_cap
  have hconst : (4 / 335 : Rat) / (1 - 1 / 5)=1 / 67:=by decide +kernel
  rw [hconst] at h
  exact h
end A156.C4
end
section
noncomputable section
namespace A156.Tail
open A156.C4
open scoped Classical
variable {A B : Type}
structure Mean (A : Type) where
 run : (A→ Rat)→ Rat
 const : ∀ c,run (fun _ ↦ c)=c
 add : ∀ f g,run (fun x ↦ f x + g x)=run f + run g
 scale : ∀ c f,run (fun x ↦ c * f x)=c * run f
 mono : ∀ {f g},(∀ x,f x ≤ g x)→ run f ≤ run g
theorem sum_add (xs : List A) (f g : A→ Rat) :
  ratSum (xs.map fun x ↦ f x + g x)=ratSum (xs.map f) + ratSum (xs.map g):=by
 induction xs with
 | nil=>simp [ratSum]; grind
 | cons x xs ih =>
  simp only [List.map_cons,ratSum,ih]
  grind
def uniform (n : Nat) (h : 0 < n) : Mean (Fin n) where
 run f:=(n : Rat)⁻¹ * ratSum ((List.finRange n).map f)
 const c:=by
  rw [ratSum_map_const,List.length_finRange,← Rat.mul_assoc,
   Rat.inv_mul_cancel _ (rat_ne_zero_of_pos (Rat.natCast_pos.mpr h)),Rat.one_mul]
 add f g:=by rw [sum_add,Rat.mul_add]
 scale c f:=by rw [ratSum_map_mul_left]; grind
 mono hfg:=rat_mul_le_mul_of_nonneg_left
  (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr h)) (ratSum_map_le _ _ _ (fun a _ ↦ hfg a))
def ind (P : Prop) : Rat:=if P then 1 else 0
namespace Mean
variable (a : Mean A)
def point (x : A) : Mean A where
 run f:=f x
 const _:=rfl
 add _ _:=rfl
 scale _ _:=rfl
 mono h:=h x
def bind (k : A→ Mean B) : Mean B where
 run f:=a.run fun x ↦ (k x).run f
 const c:=by simp only [Mean.const]
 add f g:=by simp only [Mean.add]
 scale c f:=by simp only [Mean.scale]
 mono h:=a.mono fun x ↦ (k x).mono h
theorem cong {f g : A→ Rat} (h : ∀ x,f x=g x) : a.run f=a.run g :=
  congrArg a.run (funext h)
theorem upper {f : A→ Rat} {c : Rat} (h : ∀ x,f x ≤ c) : a.run f ≤ c :=
  (a.const c) ▸ (a.mono (g:=fun _ ↦ c) h)
theorem right (f : A→ Rat) (c : Rat) : a.run (fun x ↦ f x*c)=a.run f * c:=by
 rw [a.cong (g:=fun x ↦ c*f x) (fun x ↦ Rat.mul_comm _ _),a.scale,Rat.mul_comm]
def prob (P : A→ Prop):=a.run fun x ↦ ind (P x)
theorem nonneg (P : A→ Prop) : 0 ≤ a.prob P:=by
 rw [← a.const 0]
 apply a.mono
 intro x
 simp only [ind]
 split <;> decide
theorem empty (P : A→ Prop) (h : ∀ x,¬P x) : a.prob P=0:=by
 simp only [prob,ind,h,if_false,Mean.const]
theorem weak {P Q : A→ Prop} (h : ∀ x,P x→ Q x) : a.prob P ≤ a.prob Q:=by
  apply a.mono
  intro x
  by_cases e : P x
  · simp [ind,e,h x e]
  by_cases m : Q x <;> simp [ind,e,m] <;> decide
theorem union (P Q : A→ Prop) :
  a.prob (fun x ↦ P x∨Q x) ≤ a.prob P + a.prob Q:=by
 unfold prob
 rw [← a.add]
 apply a.mono
 intro x
 by_cases p : P x <;> by_cases q : Q x <;> simp [ind,p,q] <;> decide +kernel
theorem cover {xs : List B} (E : B→ A→ Prop) {c : Rat}
    (h : ∀ i ∈ xs,a.prob (E i) ≤ c) :
    a.prob (fun x ↦ ∃ i ∈ xs,E i x) ≤ (xs.length : Rat) * c:=by
  induction xs with
  | nil=>rw [a.empty _ (by simp)]; simp
  | cons i xs ih =>
    have hu:=a.union (E i) (fun x ↦ ∃ j ∈ xs,E j x)
    simp only [List.length_cons,Rat.natCast_add,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    have:=ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    have:=h i List.mem_cons_self
    grind
end Mean
end A156.Tail
end
end
section
namespace A156.C4
def taylorAux (m base : Nat) : Nat→ Nat→ Nat→ Nat→ Nat→ Nat × Nat
 | 0,_,num,den,_=>(num,den)
 | n + 1,i,num,den,mPow =>
   let i' := i + 1
   let mPow' := mPow * m
   taylorAux m base n i' (num * (i' * base) + mPow') (den * (i' * base)) mPow'
def taylorCheck (D m base r : Nat) : Bool :=
 let (num,den):=taylorAux m base D 0 1 1 1
 decide (den * 2 ^ 160 ≤ r * num)
private theorem taylorAux_spec (m base : Nat) (hbase : 0 < base) :
   ∀ n i (num den mPow : Nat),
     den=natFact i * base ^ i→
     mPow=m ^ i→
     (num : Rat) / (den : Rat) =
       sumRange (fun k=>((m : Rat) / (base : Rat)) ^ k / (natFact k : Rat)) (i + 1)→
     let res:=taylorAux m base n i num den mPow
     res.2=natFact (i + n) * base ^ (i + n) ∧
     (res.1 : Rat) / (res.2 : Rat) =
       sumRange (fun k=>((m : Rat) / (base : Rat)) ^ k / (natFact k : Rat)) (i + n + 1):=by
 intro n
 induction n with
 | zero =>
   intro i num den mPow hden _ hsum
   simp only [taylorAux,Nat.add_zero]
   exact ⟨hden,hsum⟩
 | succ n ih =>
   intro i num den mPow hden hmPow hsum
   simp only [taylorAux]
   have hden' : den * ((i + 1) * base) = natFact (i + 1) * base ^ (i + 1) := by
     rw [hden,natFact,Nat.pow_succ]
     ac_rfl
   have hmPow' : mPow * m = m ^ (i + 1) := by
     rw [hmPow,Nat.pow_succ]
   have hden_pos : 0 < den:=by
     rw [hden]
     exact Nat.mul_pos (natFact_pos i) (Nat.pow_pos hbase)
   have hstep_pos : 0 < (i + 1) * base:=Nat.mul_pos (Nat.succ_pos i) hbase
   have hstep_ne : (((i + 1) * base : Nat) : Rat) ≠ 0 :=
     rat_ne_zero_of_pos (Rat.natCast_pos.mpr hstep_pos)
   have hsum' :
       ((num * ((i + 1) * base) + mPow * m : Nat) : Rat) /
         ((den * ((i + 1) * base) : Nat) : Rat) =
       sumRange (fun k=>((m : Rat) / (base : Rat)) ^ k / (natFact k : Rat)) ((i + 1) + 1):=by
     rw [sumRange_succ (n:=i + 1),← hsum]
     rw [Rat.natCast_add,Rat.natCast_mul (a:=num),Rat.natCast_mul (a:=den)]
     have hterm1 : (num : Rat) * (((i + 1) * base : Nat) : Rat) /
         ((den : Rat) * (((i + 1) * base : Nat) : Rat))=(num : Rat) / (den : Rat):=by
       simp only [Rat.div_def,Rat.inv_mul_rev]
       calc (num : Rat) * (((i + 1) * base : Nat) : Rat) *
             ((((i + 1) * base : Nat) : Rat)⁻¹ * (den : Rat)⁻¹)
           = (num : Rat) * ((((i + 1) * base : Nat) : Rat) *
             ((((i + 1) * base : Nat) : Rat)⁻¹)) * (den : Rat)⁻¹ := by grind
         _=(num : Rat) * 1 * (den : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hstep_ne]
         _=(num : Rat) * (den : Rat)⁻¹ := by grind
     have hterm2 : ((mPow * m : Nat) : Rat) /
         ((den : Rat) * (((i + 1) * base : Nat) : Rat)) =
         ((m : Rat) / (base : Rat)) ^ (i + 1) / (natFact (i + 1) : Rat):=by
       rw [← Rat.natCast_mul,hden',hmPow',rat_div_pow,rat_natCast_pow,
           Rat.natCast_mul,rat_natCast_pow]
       simp only [Rat.div_def,Rat.inv_mul_rev]
       grind
     have hsplit : ((num : Rat) * (((i + 1) * base : Nat) : Rat) + ((mPow * m : Nat) : Rat)) /
         ((den : Rat) * (((i + 1) * base : Nat) : Rat)) =
         (num : Rat) * (((i + 1) * base : Nat) : Rat) /
           ((den : Rat) * (((i + 1) * base : Nat) : Rat)) +
         ((mPow * m : Nat) : Rat) / ((den : Rat) * (((i + 1) * base : Nat) : Rat)):=by
       simp only [Rat.div_def]
       grind
     rw [hsplit,hterm1,hterm2]
   have hrec:=ih (i + 1) (num * ((i + 1) * base) + mPow * m) (den * ((i + 1) * base))
     (mPow * m) hden' hmPow' hsum'
   have hidx : i + 1 + n=i + (n + 1):=by omega
   rw [hidx] at hrec
   exact hrec
theorem taylorCheck_sound {D m base r : Nat} (hbase : 0 < base)
    (hcheck : taylorCheck D m base r=true) :
    1 / taylorSum D ((m : Rat) / (base : Rat)) ≤ (r : Rat) / ((2 ^ 160 : Nat) : Rat):=by
  unfold taylorCheck at hcheck
  have hspec := taylorAux_spec m base hbase D 0 1 1 1 (by simp [natFact]) rfl (by
    simp only [sumRange,natFact]
    rw [Rat.pow_zero]
    decide +kernel)
  simp only [Nat.zero_add] at hspec
  let res:=taylorAux m base D 0 1 1 1
  have hnat : res.2 * 2 ^ 160 ≤ r * res.1:=of_decide_eq_true hcheck
  have hts_eq : taylorSum D ((m : Rat) / (base : Rat))=(res.1 : Rat) / (res.2 : Rat):=by
    unfold taylorSum
    exact hspec.2.symm
  have hden_pos : 0 < res.2:=by
    rw [hspec.1]
    exact Nat.mul_pos (natFact_pos D) (Nat.pow_pos hbase)
  have hbase_pos : (0 : Rat) < (base : Rat):=Rat.natCast_pos.mpr hbase
  have hx_nn : 0 ≤ (m : Rat) / (base : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hbase_pos)
  have hts_ge1 : 1 ≤ taylorSum D ((m : Rat) / (base : Rat)):=taylorSum_ge_one D hx_nn
  have hden_rpos : (0 : Rat) < (res.2 : Rat):=Rat.natCast_pos.mpr hden_pos
  have hnum_rpos : (0 : Rat) < (res.1 : Rat):=by
    have hne : (res.2 : Rat) ≠ 0:=rat_ne_zero_of_pos hden_rpos
    have hmul : (res.1 : Rat) / (res.2 : Rat) * (res.2 : Rat)=(res.1 : Rat):=by
      simp only [Rat.div_def]
      rw [Rat.mul_assoc,Rat.inv_mul_cancel _ hne,Rat.mul_one]
    have hts1 : 1 * (res.2 : Rat) ≤ (res.1 : Rat) / (res.2 : Rat) * (res.2 : Rat) :=
      rat_mul_le_mul_of_nonneg_right (by grind : 0 ≤ (res.2 : Rat)) (by rw [← hts_eq]; exact hts_ge1)
    grind
  have hrat_nat : (res.2 : Rat) * ((2 ^ 160 : Nat) : Rat) ≤ (r : Rat) * (res.1 : Rat):=by
    have h:=Rat.natCast_le_natCast.mpr hnat
    rw [Rat.natCast_mul,Rat.natCast_mul] at h
    exact h
  have hpow_pos : (0 : Rat) < ((2 ^ 160 : Nat) : Rat):=by decide +kernel
  have hprod_pos : 0 < (res.1 : Rat) * ((2 ^ 160 : Nat) : Rat):=Rat.mul_pos hnum_rpos hpow_pos
  have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hprod_pos) hrat_nat
  have hnum_ne : (res.1 : Rat) ≠ 0:=rat_ne_zero_of_pos hnum_rpos
  have hpow_ne : ((2 ^ 160 : Nat) : Rat) ≠ 0:=rat_ne_zero_of_pos hpow_pos
  have hL : (res.2 : Rat) * ((2 ^ 160 : Nat) : Rat) *
      ((res.1 : Rat) * ((2 ^ 160 : Nat) : Rat))⁻¹ = 1 / taylorSum D ((m : Rat) / (base : Rat)):=by
    rw [hts_eq]
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.inv_inv]
    calc (res.2 : Rat) * ((2 ^ 160 : Nat) : Rat) *
          (((2 ^ 160 : Nat) : Rat)⁻¹ * (res.1 : Rat)⁻¹)
        = (res.2 : Rat) * (((2 ^ 160 : Nat) : Rat) * ((2 ^ 160 : Nat) : Rat)⁻¹) *
          (res.1 : Rat)⁻¹ := by grind
      _=(res.2 : Rat) * 1 * (res.1 : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hpow_ne]
      _=1 * ((res.2 : Rat) * (res.1 : Rat)⁻¹):=by grind
  have hR : (r : Rat) * (res.1 : Rat) *
      ((res.1 : Rat) * ((2 ^ 160 : Nat) : Rat))⁻¹ = (r : Rat) / ((2 ^ 160 : Nat) : Rat):=by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    calc (r : Rat) * (res.1 : Rat) * (((2 ^ 160 : Nat) : Rat)⁻¹ * (res.1 : Rat)⁻¹)
        = (r : Rat) * ((res.1 : Rat) * (res.1 : Rat)⁻¹) * ((2 ^ 160 : Nat) : Rat)⁻¹ := by grind
      _=(r : Rat) * 1 * ((2 ^ 160 : Nat) : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hnum_ne]
      _=(r : Rat) * ((2 ^ 160 : Nat) : Rat)⁻¹ := by grind
  rw [hL,hR] at hm
  exact hm
def pricesCheckAux (NW Y r q powNW factPowY : Nat) : List Nat→ Bool
 | []=>true
 | p :: ps =>
   decide (powNW * r ≤ p * factPowY * 2 ^ 40) &&
   pricesCheckAux NW Y r (q + 1) (powNW * NW) (factPowY * (q + 1) * Y) ps
def pricesCheck (N w Y r : Nat) (ps : List Nat) : Bool :=
 let NW:=N * w
 pricesCheckAux NW Y r 2 (NW * NW) (2 * Y * Y) ps
private theorem pricesCheckAux_sound (N w Y r : Nat) (hY : 0 < Y) :
   ∀ ps q powNW factPowY,
     powNW=(N * w) ^ q→
     factPowY=natFact q * Y ^ q→
     pricesCheckAux (N * w) Y r q powNW factPowY ps=true→
     ∀ j,j < ps.length→
       (((N : Rat) * ((w : Rat) / (Y : Rat))) ^ (q + j) / (natFact (q + j) : Rat)) *
         ((r : Rat) / ((2 ^ 160 : Nat) : Rat)) ≤
       ((ps.getD j 0 : Nat) : Rat) / ((2 ^ 120 : Nat) : Rat):=by
 intro ps
 induction ps with
 | nil =>
   intro _ _ _ _ _ _ j hj
   simp at hj
 | cons p ps ih =>
   intro q powNW factPowY hpow hfp hchk j hj
   simp only [pricesCheckAux,Bool.and_eq_true] at hchk
   cases j with
   | zero =>
     simp only [Nat.add_zero,List.getD_cons_zero]
     have hnat : (N * w) ^ q * r ≤ p * (natFact q * Y ^ q) * 2 ^ 40:=by
       rw [← hpow,← hfp]
       exact of_decide_eq_true hchk.1
     have hrat : (((N * w) ^ q : Nat) : Rat) * (r : Rat) ≤
         (p : Rat) * ((natFact q : Rat) * ((Y ^ q : Nat) : Rat)) * ((2 ^ 40 : Nat) : Rat):=by
       have h:=Rat.natCast_le_natCast.mpr hnat
       rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul] at h
       exact h
     have hden_pos : (0 : Rat) < (natFact q : Rat) * ((Y ^ q : Nat) : Rat) * ((2 ^ 160 : Nat) : Rat):=by
       apply Rat.mul_pos
       · apply Rat.mul_pos (Rat.natCast_pos.mpr (natFact_pos q))
         exact Rat.natCast_pos.mpr (Nat.pow_pos hY)
       · decide +kernel
     have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hden_pos) hrat
     have hnw_pow : (((N * w) ^ q : Nat) : Rat)=(N : Rat) ^ q * (w : Rat) ^ q:=by
       rw [rat_natCast_pow,Rat.natCast_mul,rat_mul_pow]
     have hNl : ((N : Rat) * ((w : Rat) / (Y : Rat))) ^ q =
         ((N : Rat) ^ q * (w : Rat) ^ q) / ((Y ^ q : Nat) : Rat):=by
       rw [rat_mul_pow,rat_div_pow,rat_natCast_pow]
       simp only [Rat.div_def]
       grind
     have hpow160 : ((2 ^ 160 : Nat) : Rat)=((2 ^ 120 : Nat) : Rat) * ((2 ^ 40 : Nat) : Rat):=by
       decide +kernel
     have hf_ne : (natFact q : Rat) ≠ 0:=rat_ne_zero_of_pos (Rat.natCast_pos.mpr (natFact_pos q))
     have hYq_ne : ((Y ^ q : Nat) : Rat) ≠ 0 :=
       rat_ne_zero_of_pos (Rat.natCast_pos.mpr (Nat.pow_pos hY (n:=q)))
     have h240_ne : ((2 ^ 40 : Nat) : Rat) ≠ 0:=by decide +kernel
     have hL : (((N * w) ^ q : Nat) : Rat) * (r : Rat) *
         ((natFact q : Rat) * ((Y ^ q : Nat) : Rat) * ((2 ^ 160 : Nat) : Rat))⁻¹ =
         (((N : Rat) * ((w : Rat) / (Y : Rat))) ^ q / (natFact q : Rat)) *
           ((r : Rat) / ((2 ^ 160 : Nat) : Rat)):=by
       rw [hnw_pow,hNl]
       simp only [Rat.div_def,Rat.inv_mul_rev]
       grind
     have hR : (p : Rat) * ((natFact q : Rat) * ((Y ^ q : Nat) : Rat)) * ((2 ^ 40 : Nat) : Rat) *
         ((natFact q : Rat) * ((Y ^ q : Nat) : Rat) * ((2 ^ 160 : Nat) : Rat))⁻¹ =
         (p : Rat) / ((2 ^ 120 : Nat) : Rat):=by
       rw [hpow160]
       simp only [Rat.div_def,Rat.inv_mul_rev]
       calc (p : Rat) * ((natFact q : Rat) * ((Y ^ q : Nat) : Rat)) * ((2 ^ 40 : Nat) : Rat) *
             (((2 ^ 40 : Nat) : Rat)⁻¹ * ((2 ^ 120 : Nat) : Rat)⁻¹ *
               (((Y ^ q : Nat) : Rat)⁻¹ * (natFact q : Rat)⁻¹))
           = (p : Rat) * ((natFact q : Rat) * (natFact q : Rat)⁻¹) *
             (((Y ^ q : Nat) : Rat) * ((Y ^ q : Nat) : Rat)⁻¹) *
             (((2 ^ 40 : Nat) : Rat) * ((2 ^ 40 : Nat) : Rat)⁻¹) *
             ((2 ^ 120 : Nat) : Rat)⁻¹ := by grind
         _=(p : Rat) * 1 * 1 * 1 * ((2 ^ 120 : Nat) : Rat)⁻¹ := by
             rw [Rat.mul_inv_cancel _ hf_ne,Rat.mul_inv_cancel _ hYq_ne,Rat.mul_inv_cancel _ h240_ne]
         _=(p : Rat) * ((2 ^ 120 : Nat) : Rat)⁻¹ := by grind
     rw [hL,hR] at hm
     exact hm
   | succ j =>
     simp only [List.getD_cons_succ]
     have hpow' : powNW * (N * w) = (N * w) ^ (q + 1) := by rw [hpow, Nat.pow_succ]
     have hfp' : factPowY * (q + 1) * Y = natFact (q + 1) * Y ^ (q + 1) := by
       rw [hfp,natFact,Nat.pow_succ]; ac_rfl
     have hrec := ih (q + 1) (powNW * (N * w)) (factPowY * (q + 1) * Y) hpow' hfp' hchk.2 j
       (by simp at hj; omega)
     have hidx : q + 1 + j=q + (j + 1):=by omega
     rw [hidx] at hrec
     exact hrec
theorem pricesCheck_sound {N w Y r : Nat} {ps : List Nat} (hY : 0 < Y)
    (hchk : pricesCheck N w Y r ps=true) :
    ∀ q,2 ≤ q→ q < 2 + ps.length→
      (((N : Rat) * ((w : Rat) / (Y : Rat))) ^ q / (natFact q : Rat)) *
        ((r : Rat) / ((2 ^ 160 : Nat) : Rat)) ≤
      ((ps.getD (q - 2) 0 : Nat) : Rat) / ((2 ^ 120 : Nat) : Rat):=by
  intro q hlo hhi
  have hpow2 : (N * w) * (N * w)=(N * w) ^ 2:=by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  have hfp2 : 2 * Y * Y=natFact 2 * Y ^ 2:=by
    simp only [natFact,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    ac_rfl
  have h:=pricesCheckAux_sound N w Y r hY ps 2 ((N * w) * (N * w)) (2 * Y * Y)
    hpow2 hfp2 hchk (q - 2) (by omega)
  have hidx : 2 + (q - 2)=q:=by omega
  rw [hidx] at h
  exact h
def natDot : List Nat→ List Nat→ Nat
 | [],_=>0
 | _,[]=>0
 | a :: as,b :: bs=>a * b + natDot as bs
private theorem sumRange_succ_front (f : Nat→ Rat) (n : Nat) :
  sumRange f (n + 1)=f 0 + sumRange (fun k=>f (k + 1)) n:=by
 induction n with
 | zero=>simp [sumRange]; grind
 | succ n ih =>
  rw [sumRange_succ (n:=n + 1),ih,sumRange_succ (n:=n)]
  grind
theorem sumIco_getD_mul_eq_natDot (as bs : List Nat) (lo : Nat) (hlen : as.length=bs.length) :
  sumIco (fun q=>((as.getD (q - lo) 0 : Nat) : Rat) * ((bs.getD (q - lo) 0 : Nat) : Rat))
   lo (lo + as.length)=(natDot as bs : Rat):=by
 unfold sumIco
 rw [show lo + as.length - lo=as.length by omega]
 induction as generalizing bs with
 | nil =>
  cases bs with
  | nil=>simp [sumRange,natDot]
  | cons _ _=>simp at hlen
 | cons a as ih =>
  cases bs with
  | nil=>simp at hlen
  | cons b bs =>
   simp only [List.length_cons] at hlen ⊢
   rw [sumRange_succ_front]
   simp only [Nat.add_zero,Nat.sub_self,List.getD_cons_zero,natDot,Rat.natCast_add,
    Rat.natCast_mul]
   have hcongr :
     sumRange (fun k =>
      (((a :: as).getD (lo + (k + 1) - lo) 0 : Nat) : Rat) *
      (((b :: bs).getD (lo + (k + 1) - lo) 0 : Nat) : Rat)) as.length =
     sumRange (fun k =>
      ((as.getD (lo + k - lo) 0 : Nat) : Rat) *
      ((bs.getD (lo + k - lo) 0 : Nat) : Rat)) as.length:=by
    apply sumRange_congr
    intro k _
    have h1 : lo + (k + 1) - lo=k + 1:=by omega
    have h2 : lo + k - lo=k:=by omega
    rw [h1,h2]
    simp only [List.getD_cons_succ]
   rw [hcongr,ih bs (by omega)]
set_option exponentiation.threshold 512 in
theorem cleared_total_le {zNum lowNum tailNum Y upNum : Nat} (hY : 0 < Y)
    (hnat :
      10 ^ 18 * zNum * (lowNum * (67 * natFact 80 * Y ^ 80) + tailNum * 2 ^ 260) ≤
      upNum * (2 ^ 442 * 67 * natFact 80 * Y ^ 81)) :
    ((zNum : Rat) / ((2 ^ 22 : Nat) : Rat)) *
      ((lowNum : Rat) / (((2 ^ 420 : Nat) : Rat) * (Y : Rat))) +
    ((zNum : Rat) / ((2 ^ 22 : Nat) : Rat)) *
      ((tailNum : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 67 * (natFact 80 : Rat) * (Y : Rat) ^ 81)) ≤
    (upNum : Rat) / ((10 ^ 18 : Nat) : Rat):=by
  have hY_pos : (0 : Rat) < (Y : Rat):=Rat.natCast_pos.mpr hY
  have hf80_pos : (0 : Rat) < (natFact 80 : Rat):=Rat.natCast_pos.mpr (natFact_pos 80)
  have hY80_pos : (0 : Rat) < (Y : Rat) ^ 80:=rat_pow_pos hY_pos 80
  have hY81_pos : (0 : Rat) < (Y : Rat) ^ 81:=rat_pow_pos hY_pos 81
  let D : Rat:=((2 ^ 442 : Nat) : Rat) * 67 * (natFact 80 : Rat) * (Y : Rat) ^ 81
  have hD_pos : 0 < D:=by
    apply Rat.mul_pos
    · apply Rat.mul_pos
      · exact Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pow_pos (a:=2) (n:=442) (by decide))) (by decide +kernel)
      · exact hf80_pos
    · exact hY81_pos
  have h10_pos : (0 : Rat) < ((10 ^ 18 : Nat) : Rat):=by decide +kernel
  have hrat :
      ((10 ^ 18 : Nat) : Rat) * (zNum : Rat) *
        ((lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) +
          (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat)) ≤
      (upNum : Rat) * D:=by
    have h:=Rat.natCast_le_natCast.mpr hnat
    dsimp only [D]
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add,
        Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,
        Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,
        Rat.natCast_mul,Rat.natCast_mul,
        rat_natCast_pow Y 80,rat_natCast_pow Y 81] at h
    exact h
  have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos (Rat.mul_pos h10_pos hD_pos)) hrat
  have h2_442_a : ((2 ^ 442 : Nat) : Rat)=((2 ^ 22 : Nat) : Rat) * ((2 ^ 420 : Nat) : Rat):=by
    rw [← Rat.natCast_mul,← Nat.pow_add]
  have h2_442_b : ((2 ^ 442 : Nat) : Rat) =
      ((2 ^ 22 : Nat) : Rat) * ((2 ^ 160 : Nat) : Rat) * ((2 ^ 260 : Nat) : Rat):=by
    rw [← Rat.natCast_mul,← Rat.natCast_mul,← Nat.pow_add,← Nat.pow_add]
  have hY81_eq : (Y : Rat) ^ 81=(Y : Rat) ^ 80 * (Y : Rat):=Rat.pow_succ (Y : Rat) 80
  have h10_ne : ((10 ^ 18 : Nat) : Rat) ≠ 0:=by decide +kernel
  have hD_ne : D ≠ 0:=rat_ne_zero_of_pos hD_pos
  have h80_ne : (67 : Rat) ≠ 0:=by decide +kernel
  have hf80_ne : (natFact 80 : Rat) ≠ 0:=rat_ne_zero_of_pos hf80_pos
  have hY80_ne : (Y : Rat) ^ 80 ≠ 0:=rat_ne_zero_of_pos hY80_pos
  have h2260_ne : ((2 ^ 260 : Nat) : Rat) ≠ 0 :=
    rat_ne_zero_of_pos (Rat.natCast_pos.mpr (Nat.pow_pos (a:=2) (n:=260) (by decide)))
  have hR : (upNum : Rat) * D * (((10 ^ 18 : Nat) : Rat) * D)⁻¹ =
      (upNum : Rat) / ((10 ^ 18 : Nat) : Rat):=by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    calc (upNum : Rat) * D * (D⁻¹ * ((10 ^ 18 : Nat) : Rat)⁻¹)
        = (upNum : Rat) * (D * D⁻¹) * ((10 ^ 18 : Nat) : Rat)⁻¹ := by grind
      _=(upNum : Rat) * 1 * ((10 ^ 18 : Nat) : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hD_ne]
      _=(upNum : Rat) * ((10 ^ 18 : Nat) : Rat)⁻¹ := by grind
  have hL :
      ((10 ^ 18 : Nat) : Rat) * (zNum : Rat) *
        ((lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) +
          (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat)) *
        (((10 ^ 18 : Nat) : Rat) * D)⁻¹ =
      ((zNum : Rat) / ((2 ^ 22 : Nat) : Rat)) *
        ((lowNum : Rat) / (((2 ^ 420 : Nat) : Rat) * (Y : Rat))) +
      ((zNum : Rat) / ((2 ^ 22 : Nat) : Rat)) *
        ((tailNum : Rat) /
          (((2 ^ 160 : Nat) : Rat) * 67 * (natFact 80 : Rat) * (Y : Rat) ^ 81)):=by
    have hstep1 :
        ((10 ^ 18 : Nat) : Rat) * (zNum : Rat) *
          ((lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) +
            (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat)) *
          (((10 ^ 18 : Nat) : Rat) * D)⁻¹ =
        (zNum : Rat) * (lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) * D⁻¹ +
        (zNum : Rat) * (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat) * D⁻¹ := by
      simp only [Rat.inv_mul_rev]
      calc ((10 ^ 18 : Nat) : Rat) * (zNum : Rat) *
            ((lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) +
              (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat)) *
            (D⁻¹ * ((10 ^ 18 : Nat) : Rat)⁻¹)
          = (((10 ^ 18 : Nat) : Rat) * ((10 ^ 18 : Nat) : Rat)⁻¹) *
            ((zNum : Rat) * (lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) * D⁻¹ +
             (zNum : Rat) * (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat) * D⁻¹):=by grind
        _=1 * ((zNum : Rat) * (lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) * D⁻¹ +
             (zNum : Rat) * (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat) * D⁻¹):=by
            rw [Rat.mul_inv_cancel _ h10_ne]
        _=_:=by grind
    rw [hstep1]
    have hlow_eq :
        (zNum : Rat) * (lowNum : Rat) * (67 * (natFact 80 : Rat) * (Y : Rat) ^ 80) * D⁻¹ =
        ((zNum : Rat) / ((2 ^ 22 : Nat) : Rat)) *
          ((lowNum : Rat) / (((2 ^ 420 : Nat) : Rat) * (Y : Rat))):=by
      dsimp only [D]
      rw [h2_442_a,hY81_eq]
      simp only [Rat.div_def,Rat.inv_mul_rev]
      calc _ = (zNum : Rat) * ((2 ^ 22 : Nat) : Rat)⁻¹ *
            ((lowNum : Rat) * ((Y : Rat)⁻¹ * ((2 ^ 420 : Nat) : Rat)⁻¹)) *
            (67 * 67⁻¹) * ((natFact 80 : Rat) * (natFact 80 : Rat)⁻¹) *
            ((Y : Rat) ^ 80 * ((Y : Rat) ^ 80)⁻¹):=by grind
        _=(zNum : Rat) * ((2 ^ 22 : Nat) : Rat)⁻¹ *
            ((lowNum : Rat) * ((Y : Rat)⁻¹ * ((2 ^ 420 : Nat) : Rat)⁻¹)) * 1 * 1 * 1:=by
            rw [Rat.mul_inv_cancel _ h80_ne,Rat.mul_inv_cancel _ hf80_ne,
                Rat.mul_inv_cancel _ hY80_ne]
        _=_:=by grind
    have htail_eq :
        (zNum : Rat) * (tailNum : Rat) * ((2 ^ 260 : Nat) : Rat) * D⁻¹ =
        ((zNum : Rat) / ((2 ^ 22 : Nat) : Rat)) *
          ((tailNum : Rat) /
            (((2 ^ 160 : Nat) : Rat) * 67 * (natFact 80 : Rat) * (Y : Rat) ^ 81)):=by
      dsimp only [D]
      rw [h2_442_b]
      simp only [Rat.div_def,Rat.inv_mul_rev]
      calc _ = (zNum : Rat) * ((2 ^ 22 : Nat) : Rat)⁻¹ *
            ((tailNum : Rat) *
              (((Y : Rat) ^ 81)⁻¹ * (natFact 80 : Rat)⁻¹ * 67⁻¹ * ((2 ^ 160 : Nat) : Rat)⁻¹)) *
            (((2 ^ 260 : Nat) : Rat) * ((2 ^ 260 : Nat) : Rat)⁻¹):=by grind
        _=(zNum : Rat) * ((2 ^ 22 : Nat) : Rat)⁻¹ *
            ((tailNum : Rat) *
              (((Y : Rat) ^ 81)⁻¹ * (natFact 80 : Rat)⁻¹ * 67⁻¹ * ((2 ^ 160 : Nat) : Rat)⁻¹)) *
            1:=by rw [Rat.mul_inv_cancel _ h2260_ne]
        _=_:=by grind
    rw [hlow_eq,htail_eq]
  rw [hL,hR] at hm
  exact hm
def selectedCols : List Nat:=[4,5,12,19,22,27,28,29,30,31,32]
def colSlot : Nat→ Option Nat
 | 4=>some 0
 | 5=>some 1
 | 12=>some 2
 | 19=>some 3
 | 22=>some 4
 | 27=>some 5
 | 28=>some 6
 | 29=>some 7
 | 30=>some 8
 | 31=>some 9
 | 32=>some 10
 | _=>none
def colLookup (row : List Nat) (c : Nat) : Nat :=
 match colSlot c with
 | some idx=>row.getD idx 0
 | none=>0
theorem ratSum_selectedCols_eq_rowSum {row : List Nat} (hlen : row.length=11) (scale : Rat) :
    ratSum (selectedCols.map fun c=>((colLookup row c : Nat) : Rat) / scale) =
    (row.sum : Rat) / scale:=by
  match row,hlen with
  | [a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10],_ =>
    simp only [selectedCols,List.map_cons,List.map_nil,ratSum,colLookup,colSlot,
      List.getD_cons_zero,List.getD_cons_succ,List.sum_cons,List.sum_nil,Nat.add_zero,
      Rat.natCast_add,Rat.div_def]
    grind
end A156.C4
end

