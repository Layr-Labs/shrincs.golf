-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
section
namespace A156.Episodes.Fast.Fiber.Positive
open A156.Bill17.Or17
theorem list_sum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l,f x=g x) : (l.map f).sum=(l.map g).sum:=by
  induction l with
  | nil=>rfl
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [h x List.mem_cons_self,ih (fun y hy=>h y (List.mem_cons_of_mem x hy))]
theorem list_sum_zero {α : Type} (l : List α) :
    (l.map fun _=>0).sum=0:=by
  induction l with
  | nil=>rfl
  | cons _ xs ih=>simp [ih]
theorem list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _=>c).sum=c * l.length:=by
  induction l with
  | nil=>simp
  | cons _ xs ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]; omega
theorem list_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x=>f x + g x).sum=(l.map f).sum + (l.map g).sum:=by
  induction l with
  | nil=>rfl
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      omega
theorem list_sum_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map fun x=>c * f x).sum=c * (l.map f).sum:=by
  induction l with
  | nil=>simp
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
theorem list_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x=>(ys.map fun y=>f x y).sum).sum =
      (ys.map fun y=>(xs.map fun x=>f x y).sum).sum:=by
  induction xs with
  | nil=>simp [list_sum_zero]
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      rw [← list_sum_add]
theorem list_sum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    {l : List α} (hn : l.Nodup) (f : α → Nat) (a : α) :
    (l.map fun x=>if x=a then f x else 0).sum=if a ∈ l then f a else 0:=by
  induction l with
  | nil=>simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hn
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      by_cases hxa : x=a
      · subst hxa
        rw [if_pos rfl,ih hn.2,if_neg hn.1,if_pos (Or.inl rfl),Nat.add_zero]
      · rw [if_neg hxa,Nat.zero_add,ih hn.2]
        have hax : a ≠ x:=Ne.symm hxa
        simp [hax]
theorem sumFin_congr {n : Nat} {f g : Fin n→ Nat} (h : ∀ i,f i=g i) :
    sumFin n f=sumFin n g :=
  list_sum_congr (fun i _=>h i)
theorem sumFin_zero (n : Nat) : sumFin n (fun _=>0)=0 :=
 list_sum_zero (List.finRange n)
theorem sumFin_add {n : Nat} (f g : Fin n→ Nat) :
    sumFin n (fun i=>f i + g i)=sumFin n f + sumFin n g :=
  list_sum_add (List.finRange n) f g
theorem sumFin_ite_val_eq {n : Nat} (k : Fin n) (f : Fin n→ Nat) :
    sumFin n (fun i=>if i.val == k.val then f i else 0)=f k:=by
  unfold sumFin
  have h1 : (List.finRange n).map (fun i=>if i.val == k.val then f i else 0) =
      (List.finRange n).map (fun i=>if i=k then f i else 0):=by
    apply List.map_congr_left
    intro i _
    by_cases h : i=k
    · subst h; simp
    · have hv : i.val ≠ k.val:=fun heq=>h (Fin.ext heq)
      simp [h,hv]
  rw [h1,list_sum_ite_eq_of_nodup (List.nodup_finRange n) f k,if_pos (List.mem_finRange k)]
end A156.Episodes.Fast.Fiber.Positive
end
section
namespace A156.Sampling
structure Position where
 f0 : Fin 512
 f1 : Fin 992
 f2 : Fin 512
 f3 : Fin 412
def arity (deep leaf : Nat) : Nat:=if leaf < deep then 1 else 2
def residual (deep leaf : Nat) : Nat:=if leaf < deep then 5 else 3
def weight (deep leaf : Nat) : Nat:=if leaf < deep then 5 else 6
def owners (p : Position):=16 * arity 960 p.f1.val * arity 312 p.f3.val
def slots (p : Position):=weight 960 p.f1.val * weight 312 p.f3.val
structure Draw where
 pos : Position
 owner : Fin (owners pos)
 route : Fin (2 ^ 44)
 root : Fin 8112
 ordinary : Fin (52 ^ 12)
 terminal : Fin 178
def pick (d v : Nat):=if v < 5*d then v/5 else d + (v-5*d)/6
def sh (d v : Nat):=if v < 5*d then 0 else (v-5*d)%6/3
def spare (d v : Nat):=if v < 5*d then v%5 else (v-5*d)%3
def make (d l b r : Nat):=if l < d then 5*l+r else 5*d + 6*(l-d) + 3*b + r
theorem slot_expand (d n l b r : Nat) (hd : d ≤ n) (hl : l < n)
  (hb : b < arity d l) (hr : r < residual d l) :
  let v:=make d l b r
  v < 5*d+6*(n-d)∧pick d v=l∧sh d v=b∧spare d v=r:=by
 unfold arity at hb
 unfold residual at hr
 dsimp [make,pick,sh,spare]
 by_cases h : l < d <;> simp [h] at hb hr ⊢ <;> split <;> omega
theorem slot_contract (d v : Nat) :
  spare d v < residual d (pick d v)∧sh d v < arity d (pick d v) ∧
  make d (pick d v) (sh d v) (spare d v)=v∧(pick d v < d ↔ v < 5*d):=by
 unfold make arity residual pick sh spare
 by_cases h : v < 5*d <;> simp [h] <;> (repeat' first | omega | split)
def ownerIdx (x y low : Nat):=low%16 + 16*(if x < 4800 then sh 312 y else sh 960 x + 2*sh 312 y)
def b1 (d : Draw):=if d.pos.f1.val < 960 then 0 else d.owner.val/16%2
def b3 (d : Draw):=if d.pos.f1.val < 960 then d.owner.val/16 else d.owner.val/32
theorem bit_bounds (d : Draw) :
  b1 d < arity 960 d.pos.f1.val∧b3 d < arity 312 d.pos.f3.val:=by
 have h:=d.owner.isLt
 unfold owners arity at h
 unfold b1 b3 arity
 by_cases a : d.pos.f1.val < 960 <;> by_cases b : d.pos.f3.val < 312 <;> simp [a,b] at h ⊢ <;> omega
def AtOwner (d : Draw) (x y : Nat) : Prop :=
 x < 4992∧y < 2160∧pick 960 x=d.pos.f1.val∧pick 312 y=d.pos.f3.val ∧
 ownerIdx x y d.owner.val=d.owner.val
theorem owner_iff (d : Draw) (x y : Nat) (px : pick 960 x=d.pos.f1.val)
  (py : pick 312 y=d.pos.f3.val) :
  ownerIdx x y d.owner.val=d.owner.val ↔ sh 960 x=b1 d∧sh 312 y=b3 d:=by
 have sx:=(slot_contract 960 x).2.1
 have sy:=(slot_contract 312 y).2.1
 have hx:=(slot_contract 960 x).2.2.2
 have hy:=(slot_contract 312 y).2.2.2
 have ho:=d.owner.isLt
 unfold owners arity at ho
 rw [px] at sx hx
 rw [py] at sy hy
 unfold arity at sx sy
 unfold ownerIdx b1 b3
 by_cases a : d.pos.f1.val < 960 <;> by_cases b : d.pos.f3.val < 312 <;>
  simp [a,b] at sx sy hx hy ho ⊢ <;> split <;> omega
abbrev Slots (d : Draw):=Fin (residual 960 d.pos.f1.val) × Fin (residual 312 d.pos.f3.val)
def x1 (d : Draw) (s : Slots d):=make 960 d.pos.f1.val (b1 d) s.1.val
def x3 (d : Draw) (s : Slots d):=make 312 d.pos.f3.val (b3 d) s.2.val
theorem expand (d : Draw) (s : Slots d) :
  AtOwner d (x1 d s) (x3 d s) ∧
  spare 960 (x1 d s)=s.1.val∧spare 312 (x3 d s)=s.2.val:=by
 have a:=slot_expand 960 992 _ _ _ (by decide) d.pos.f1.isLt (bit_bounds d).1 s.1.isLt
 have b:=slot_expand 312 412 _ _ _ (by decide) d.pos.f3.isLt (bit_bounds d).2 s.2.isLt
 exact ⟨⟨a.1,b.1,a.2.1,b.2.1,(owner_iff d _ _ a.2.1 b.2.1).2 ⟨a.2.2.1,b.2.2.1⟩⟩,
  a.2.2.2,b.2.2.2⟩
theorem contract (d : Draw) (x y : Nat) (h : AtOwner d x y) :
  ∃ s : Slots d,x1 d s=x∧x3 d s=y:=by
 obtain ⟨_,_,px,py,ho⟩:=h
 obtain ⟨u,v⟩:=(owner_iff d x y px py).1 ho
 have hx:=slot_contract 960 x
 have hy:=slot_contract 312 y
 rw [px,u] at hx
 rw [py,v] at hy
 exact ⟨(⟨_,hx.1⟩,⟨_,hy.1⟩),hx.2.2.1,hy.2.2.1⟩
theorem slot_balance (p : Position) :
  owners p * (residual 960 p.f1.val * residual 312 p.f3.val)=16 * slots p:=by
 unfold owners arity slots weight residual
 by_cases x : p.f1.val < 960 <;> by_cases y : p.f3.val < 312 <;> simp [x,y]
end A156.Sampling
end
section
namespace A156.Sampling
open A156.Digest
def raw (d : Draw) (x y : Nat) : Nat :=
 d.pos.f0.val + 512*(d.pos.f2.val + 512*(x%128 + 128*(y%16 + 16*(d.owner.val%16 + 16*d.route.val))))
def first (d : Draw) (x y : Nat) : Nat :=
 x/128%39 + 39*(y/16%135 + 135*(d.root.val/156 + 52*(d.root.val/3%52 + 52*(d.ordinary.val%2704))))
def middle (d : Draw) : Nat:=d.ordinary.val/2704%19770609664
def last (d : Draw) : Nat:=d.ordinary.val/53459728531456 + 7311616*d.terminal.val
theorem raw_bound (d : Draw) (x y : Nat) : raw d x y < 2 ^ 77:=by
 have hr : d.route.val < 17592186044416:=d.route.isLt
 unfold raw
 omega
def cell (d : Draw) (t : Fin T) (x y : Nat) : Digest.Cell where
 r₁ := ⟨first d x y,by unfold first B₁; omega⟩
 r₂ := ⟨middle d,by unfold middle B₂; omega⟩
 r₃ := ⟨last d,by
  have ho : d.ordinary.val < 0x1530821671b1000000:=d.ordinary.isLt
  unfold last B₃
  omega⟩
 trit:=⟨d.root.val%3,by omega⟩
 carry:=t
def bit (d : Draw) (i : Nat) : Nat:=d.route.val / 2^i % 2
def leaf (d : Draw) : Nat :=
 32*bit d 0 + 16*bit d 1 + 8*bit d 2 + 4*bit d 3 + 2*bit d 4 + bit d 5
def guard (d : Draw):=leaf d % 2
theorem guard_rule (d : Draw) : leaf d < 64∧guard d=d.route.val / 32 % 2:=by
 unfold guard leaf bit
 omega
structure Fields where
 r : Nat
 v : Digest.Limbs
def v1 (a : Fields):=a.r/262144%128 + 128*(a.v.f₁%39)
def v3 (a : Fields):=a.r/33554432%16 + 16*(a.v.f₁/39%135)
def who (a : Fields):=ownerIdx (v1 a) (v3 a) (a.r/536870912)
def whichRoot (f tr : Nat):=3*(52*(f/5265%52)+(f/5265/52%52))+tr
def whichOrdinary (f g h : Nat):=f/5265/2704 + 2704*(g + 19770609664*(h%7311616))
theorem unpack_words (d : Draw) (x y : Nat) :
  whichRoot (first d x y) (d.root.val%3)=d.root.val ∧
  whichOrdinary (first d x y) (middle d) (last d)=d.ordinary.val ∧
  last d / 7311616=d.terminal.val:=by
 have ho : d.ordinary.val < 0x1530821671b1000000:=d.ordinary.isLt
 have h0 : first d x y / 5265=d.root.val/156 + 52*(d.root.val/3%52 + 52*(d.ordinary.val%2704)):=by
  unfold first
  omega
 have h1 : d.root.val/156=d.root.val/3/52:=by rw [Nat.div_div_eq_div_mul]
 have h2 : ∀ i j k : Nat,i < 52→ j < 52→
   let z:=i+52*(j+52*k)
   z%52=i∧z/52%52=j∧z/2704=k:=by
  intro i j k hi hj
  dsimp
  omega
 have h3:=h2 (d.root.val/156) (d.root.val/3%52) (d.ordinary.val%2704) (by omega) (by omega)
 unfold whichRoot whichOrdinary
 rw [h0,h3.1,h3.2.1,h3.2.2]
 have h4 : d.ordinary.val/53459728531456=d.ordinary.val/2704/19770609664:=by
  rw [Nat.div_div_eq_div_mul]
 have h5 : last d%7311616=d.ordinary.val/53459728531456 ∧
   last d/7311616=d.terminal.val:=by unfold last; omega
 rw [h5.1,h5.2,h4,h1]
 unfold middle
 omega
theorem unpack_raw (d : Draw) (x y : Nat) :
  raw d x y % 512=d.pos.f0.val∧raw d x y / 512 % 512=d.pos.f2.val ∧
  raw d x y / 536870912 % 16=d.owner.val % 16∧raw d x y / 8589934592=d.route.val:=by
 unfold raw
 omega
theorem recover (d : Draw) (t : Fin T) (x y : Nat) (v : Limbs)
  (hx : x < 4992) (hy : y < 2160) (h : Accepted (cell d t x y) v) :
  v1 ⟨raw d x y,v⟩=x∧v3 ⟨raw d x y,v⟩=y:=by
 have h1 : v.f₁ % 38495658240=first d x y:=h.2.2.2.2.2.2.1
 dsimp [v1,v3,raw]
 unfold first at h1
 omega
end A156.Sampling
end
section
namespace A156.Sampling
open A156.Digest
def Hit (d : Draw) (t : Fin T) (a : Fields) : Prop :=
 AtOwner d (v1 a) (v3 a)∧a.r=raw d (v1 a) (v3 a) ∧
 Accepted (cell d t (v1 a) (v3 a)) a.v
abbrev Ix (d : Draw):=Slots d × Digest.Index
def encode (d : Draw) (t : Fin T) (i : Ix d) : Fields :=
 ⟨raw d (x1 d i.1) (x3 d i.1),fill (cell d t (x1 d i.1) (x3 d i.1)) i.2⟩
theorem indices (d : Draw) (t : Fin T) (i : Ix d) :
  v1 (encode d t i)=x1 d i.1∧v3 (encode d t i)=x3 d i.1:=by
 have h:=(expand d i.1).1
 exact recover d t _ _ _ h.1 h.2.1 (fill_accepted _ _)
theorem hit_encode (d : Draw) (t : Fin T) (i : Ix d) : Hit d t (encode d t i):=by
 unfold Hit
 rw [(indices d t i).1,(indices d t i).2]
 exact ⟨(expand d i.1).1,rfl,fill_accepted _ _⟩
theorem encode_inj (d : Draw) (t : Fin T) (i j : Ix d)
   (h : encode d t i=encode d t j) : i=j:=by
 have h1 : x1 d i.1=x1 d j.1:=by rw [← (indices d t i).1,h,(indices d t j).1]
 have h3 : x3 d i.1=x3 d j.1:=by rw [← (indices d t i).2,h,(indices d t j).2]
 have hs : i.1=j.1:=by
   apply Prod.ext <;> apply Fin.ext
   · rw [← (expand d i.1).2.1,h1,(expand d j.1).2.1]
   · rw [← (expand d i.1).2.2,h3,(expand d j.1).2.2]
 refine Prod.ext hs ?_
 let c:=cell d t (x1 d j.1) (x3 d j.1)
 have hf : toFiber c i.2=toFiber c j.2:=by
   have hv:=congrArg Fields.v h
   dsimp only [encode] at hv
   rw [hs] at hv
   exact Subtype.ext hv
 exact (index_fill c i.2).symm.trans ((congrArg (toIndex c) hf).trans (index_fill c j.2))
theorem hit_surj (d : Draw) (t : Fin T) (a : Fields) (h : Hit d t a) :
  ∃ i : Ix d,encode d t i=a:=by
 obtain ⟨s,h1,h3⟩:=contract d _ _ h.1
 let c:=cell d t (v1 a) (v3 a)
 let w : Fiber c:=⟨a.v,h.2.2⟩
 refine ⟨(s,toIndex c w),?_⟩
 dsimp only [encode]
 rw [h1,h3,← h.2.1]
 have hv : fill c (toIndex c w)=a.v:=congrArg Subtype.val (fill_index c w)
 change Fields.mk a.r (fill c (toIndex c w))=a
 rw [hv]
def observation (d : Draw) :=
 (d.pos.f0.val,d.pos.f1.val,d.pos.f2.val,d.pos.f3.val,d.owner.val,d.route.val,
  guard d,d.root.val,d.ordinary.val,d.terminal.val)
def decoded (a : Fields) :=
 let f:=a.v.f₁%B₁
 let g:=a.v.f₂%B₂
 let l:=a.v.f₃%B₃
 let route:=a.r/8589934592
 (a.r%512,pick 960 (v1 a),a.r/512%512,pick 312 (v3 a),who a,route,route/32%2,
  whichRoot f (a.v.f₂/B₂%3),whichOrdinary f g l,l/7311616)
theorem reads (d : Draw) (t : Fin T) (a : Fields) (h : Hit d t a) :
  decoded a=observation d∧gate a.v % T=t.val:=by
 obtain ⟨⟨_,_,hp,hq,hu⟩,hr,hc⟩:=h
 obtain ⟨_,_,_,_,_,_,e1,e2,e3,_,et,es⟩:=hc
 dsimp only [cell] at e1 e2 e3 es et
 have hpck:=unpack_raw d (v1 a) (v3 a)
 rw [← hr] at hpck
 have own : who a=d.owner.val:=by
  unfold who ownerIdx
  rw [hpck.2.2.1]
  exact hu
 have w:=unpack_words d (v1 a) (v3 a)
 refine ⟨?_,et⟩
 dsimp only [decoded,observation]
 rw [hp,hq,own,hpck.1,hpck.2.1,hpck.2.2.2,e1,e2,e3,es,w.1,w.2.1,w.2.2,(guard_rule d).2]
end A156.Sampling
end
section
namespace A156.Sampling
open A156.Digest
theorem takeLow {x r : Nat} (hx : x < r) (y : Nat) : (x + r*y)%r=x:=by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
theorem takeHigh {x r : Nat} (hx : x < r) (y : Nat) : (x + r*y)/r=y:=by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,Nat.zero_add]
theorem combine {x r y s : Nat} (hx : x < r) (hy : y < s) : x + r*y < r*s:=by
  have h:=Nat.mul_le_mul_left r hy
  rw [Nat.mul_succ] at h
  omega
def packBits (a : Fields) : Nat :=
 a.r % 2^68 + 2^68*(a.v.f₁ + 2^60*(a.r/2^68%32 +
 32*(a.v.f₂ + 2^59*(a.r/2^68/32 + 16*a.v.f₃))))
def fields (n : Nat) : Fields :=
 let a:=n/2^68
 let b:=a/2^60
 let c:=b/32
 let d:=c/2^59
 ⟨n%2^68 + 2^68*(b%32+32*(d%16)),⟨a%2^60,c%2^59,d/16⟩⟩
theorem read_back (n : Nat) : packBits (fields n)=n:=by
 let b:=n / 2^68 / 2^60
 have lo : n%2^68 < 2^68:=Nat.mod_lt _ (by decide)
 have mid : b%32 < 32:=Nat.mod_lt _ (by decide)
 dsimp only [packBits,fields]
 rw [takeLow lo,takeHigh lo,takeLow mid,takeHigh mid]
 simp only [b,Nat.mod_add_div]
theorem write_back (a : Fields) (hr : a.r < 2^77) (h1 : a.v.f₁ < 2^60)
   (h2 : a.v.f₂ < 2^59) (h3 : a.v.f₃ < 2^60) :
   packBits a < 2^256∧fields (packBits a)=a:=by
 have lo : a.r%2^68 < 2^68:=Nat.mod_lt _ (by decide)
 have mid : a.r/2^68%32 < 32:=Nat.mod_lt _ (by decide)
 have hi : a.r/2^68/32 < 16:=by omega
 constructor
 · exact combine lo (combine h1 (combine mid (combine h2 (combine hi h3))))
 · dsimp only [packBits,fields]
   simp only [takeLow lo,takeHigh lo,takeLow h1,takeHigh h1,takeLow mid,takeHigh mid,
     takeLow h2,takeHigh h2,takeLow hi,takeHigh hi,Nat.mod_add_div]
abbrev Answer:=BitVec 256
theorem to_answer (d : Draw) (t : Fin T) (i : Ix d) :
  packBits (encode d t i) < 2^256∧fields (packBits (encode d t i))=encode d t i:=by
 have h:=hit_encode d t i
 have ha:=h.2.2
 apply write_back _ _ ha.1 ha.2.1 ha.2.2.1
 exact raw_bound d _ _
def answer (d : Draw) (t : Fin T) (i : Ix d) : Answer :=
 BitVec.ofNatLT (packBits (encode d t i)) (to_answer d t i).1
theorem answer_fields (d : Draw) (t : Fin T) (i : Ix d) :
  fields (answer d t i).toNat=encode d t i :=
 (to_answer d t i).2
theorem answer_injective (d : Draw) (t : Fin T) (i j : Ix d)
  (h : answer d t i=answer d t j) : i=j:=by
 apply encode_inj d t
 rw [← answer_fields,← answer_fields,h]
theorem hit_answer (d : Draw) (t : Fin T) (a : Answer) :
   Hit d t (fields a.toNat) ↔ ∃ i : Ix d,answer d t i=a:=by
 constructor
 · intro h
   obtain ⟨i,hi⟩:=hit_surj _ _ _ h
   refine ⟨i,?_⟩
   apply BitVec.eq_of_toNat_eq
   change packBits (encode d t i)=_
   rw [hi,read_back]
 · rintro ⟨i,rfl⟩
   rw [answer_fields]
   exact hit_encode _ _ _
end A156.Sampling
end
section
namespace A156.Sampling
open A156.Digest
def Cut (t : Fin T) (a : Fields) : Prop :=
 a.v.f₁ < 2^60∧a.v.f₂ < 2^59∧a.v.f₃ < 2^60 ∧
 a.v.f₁ / B₁ < Q₁ ∧ a.v.f₂ / B₂ < Q₂ ∧ a.v.f₃ / B₃ < Q₃ ∧
 gate a.v < K*T∧gate a.v % T=t.val
theorem root_split (f s : Nat) (hs : s < 3) :
  whichRoot f s / 156=f/5265%52∧whichRoot f s/3%52=f/5265/52%52 ∧
  whichRoot f s%3=s:=by
 have aux : ∀ i j : Nat,j < 52→
   (3*(52*i+j)+s)/156=i∧(3*(52*i+j)+s)/3%52=j∧(3*(52*i+j)+s)%3=s:=by
  intro i j hj
  omega
 exact aux _ _ (by omega)
theorem ordinary_split (f g h : Nat) (hf : f < B₁) (hg : g < B₂) :
  whichOrdinary f g h%2704=f/5265/2704 ∧
  whichOrdinary f g h/2704%19770609664=g ∧
  whichOrdinary f g h/53459728531456 + 7311616*(h/7311616)=h:=by
 have hf' : f/5265/2704 < 2704 := by unfold B₁ at hf; omega
 have hg' : g < 19770609664 := hg
 have step (x : Nat) : x/53459728531456=x/2704/19770609664:=by
  rw [Nat.div_div_eq_div_mul]
 unfold whichOrdinary
 rw [step,takeLow hf',takeHigh hf',takeLow hg',takeHigh hg',Nat.mod_add_div]
 exact ⟨rfl,rfl,rfl⟩
theorem assembleFirst (f : Nat) :
   f%39+39*(f/39%135+135*(f/5265%52+52*(f/5265/52%52+52*(f/5265/2704))))=f:=by
 rw [show f/5265/2704 = f/5265/52/52 by rw [Nat.div_div_eq_div_mul (f/5265)],
     Nat.mod_add_div,Nat.mod_add_div,show f/5265=f/39/135 by rw [Nat.div_div_eq_div_mul],
     Nat.mod_add_div,Nat.mod_add_div]
theorem upper (a : Fields) :
   v1 a/128%39=a.v.f₁%B₁%39∧v3 a/16%135=a.v.f₁%B₁/39%135:=by
 unfold v1 v3
 rw [takeHigh (Nat.mod_lt _ (by decide : 0 < 128)), takeHigh (Nat.mod_lt _ (by decide : 0 < 16)),
   Nat.mod_mod,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 39 ∣ B₁)]
 change _∧_=a.v.f₁%(39*987068160)/39%135
 rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (by decide : 135 ∣ 987068160)]
 exact ⟨rfl,rfl⟩
theorem lower (a : Fields) :
  v1 a%128=a.r/262144%128∧v3 a%16=a.r/33554432%16 ∧
  who a%16=a.r/536870912%16:=by
 simp only [v1,v3,who,ownerIdx,Nat.add_mul_mod_self_left,Nat.mod_mod,true_and]
theorem slot_bounds (a : Fields) : v1 a < 4992∧v3 a < 2160:=by
 unfold v1 v3
 omega
theorem assembleRaw (n : Nat) :
   n%512 + 512*(n/512%512 + 512*(n/262144%128 +
     128*(n/33554432%16 + 16*(n/536870912%16 + 16*(n/8589934592)))))=n:=by
 rw [show n/8589934592 = n/536870912/16 by rw [Nat.div_div_eq_div_mul],Nat.mod_add_div,
     show n/536870912=n/33554432/16 by rw [Nat.div_div_eq_div_mul],Nat.mod_add_div,
     show n/33554432=n/262144/128 by rw [Nat.div_div_eq_div_mul],Nat.mod_add_div,
     show n/262144=n/512/512 by rw [Nat.div_div_eq_div_mul],Nat.mod_add_div,Nat.mod_add_div]
theorem canonical_iff (d : Draw) (t : Fin T) (a : Fields) :
   Hit d t a ↔ Cut t a∧decoded a=observation d:=by
 constructor
 · intro h
   obtain ⟨e1,e2,e3,q1,q2,q3,_,_,_,g,c,_⟩:=h.2.2
   exact ⟨⟨e1,e2,e3,q1,q2,q3,g,c⟩,(reads d t a h).1⟩
 · rintro ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8⟩,h⟩
   simp only [decoded,observation,Prod.mk.injEq] at h
   obtain ⟨p0,p1,p2,p3,ow,route,_,rank,ord,term⟩:=h
   have hi:=upper a
   have lo:=lower a
   have hu : ownerIdx (v1 a) (v3 a) d.owner.val=d.owner.val:=by
     have he : d.owner.val%16=a.r/536870912%16:=ow ▸ lo.2.2
     unfold ownerIdx
     rw [he]
     exact ow
   refine ⟨⟨(slot_bounds a).1,(slot_bounds a).2,p1,p3,hu⟩,?_,
     h1,h2,h3,h4,h5,h6,?_,?_,?_,h7,h8,?_⟩
   · unfold raw
     rw [← p0,← p2,← ow,← route,lo.1,lo.2.1,lo.2.2,assembleRaw]
   · change _=first _ _ _
     unfold first
     have a1:=root_split (a.v.f₁%B₁) (a.v.f₂/B₂%3) (by omega)
     have a2:=ordinary_split (a.v.f₁%B₁) (a.v.f₂%B₂) (a.v.f₃%B₃)
       (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
     rw [hi.1,hi.2,← rank,← ord,a1.1,a1.2.1,a2.1,assembleFirst]
   · change _=middle _
     unfold middle
     rw [← ord]
     exact (ordinary_split _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).2.1.symm
   · change _=last _
     unfold last
     rw [← ord,← term]
     exact (ordinary_split _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).2.2.symm
   · change _=d.root.val%3
     rw [← rank]
     exact (root_split _ _ (by omega)).2.2.symm
end A156.Sampling
end
section
namespace A156.Sampling
open A156.Digest
theorem field_bounds (a : Answer) :
   (fields a.toNat).r < 2^77∧(fields a.toNat).v.f₁ < 2^60 ∧
   (fields a.toNat).v.f₂ < 2^59∧(fields a.toNat).v.f₃ < 2^60:=by
 have h : a.toNat < 2^256:=a.isLt
 dsimp only [fields]
 refine ⟨combine (Nat.mod_lt _ (by decide)) (combine (Nat.mod_lt _ (by decide))
     (Nat.mod_lt _ (by decide))),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),?_⟩
 simp only [Nat.div_div_eq_div_mul]
 omega
def position (a : Fields) : Position :=
 have h:=slot_bounds a
 ⟨⟨a.r%512, by omega⟩,⟨pick 960 (v1 a), by unfold pick; split <;> omega⟩,
  ⟨a.r/512%512,by omega⟩,⟨pick 312 (v3 a),by unfold pick; split <;> omega⟩⟩
theorem who_lt (a : Fields) : who a < owners (position a):=by
 have hx:=(slot_contract 960 (v1 a)).2.1
 have hy:=(slot_contract 312 (v3 a)).2.1
 have hm:=(slot_contract 960 (v1 a)).2.2.2
 dsimp only [position,owners,arity,who,ownerIdx]
 unfold arity at hx hy
 by_cases x : pick 960 (v1 a) < 960 <;> by_cases y : pick 312 (v3 a) < 312 <;>
  simp [x,y] at hx hy hm ⊢ <;> split <;> omega
theorem whichOrdinary_lt (f g h : Nat) (hf : f < B₁) (hg : g < B₂) :
  whichOrdinary f g h < 52^12:=by
 have hf' : f/5265/2704 < 2704 := by unfold B₁ at hf; omega
 have hg' : g < 19770609664 := hg
 exact combine hf' (combine hg' (Nat.mod_lt _ (by decide : 0 < 7311616)))
def readDraw (z : Answer) : Draw :=
 let a:=fields z.toNat
 { pos := position a
   owner:=⟨who a,who_lt a⟩
   route:=⟨a.r/8589934592,by have h : a.r < 2^77:=(field_bounds z).1; omega⟩
   root:=⟨whichRoot (a.v.f₁%B₁) (a.v.f₂/B₂%3),by unfold whichRoot; omega⟩
   ordinary:=⟨whichOrdinary (a.v.f₁%B₁) (a.v.f₂%B₂) (a.v.f₃%B₃),
       whichOrdinary_lt _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))⟩
   terminal:=⟨a.v.f₃%B₃/7311616,by unfold B₃; omega⟩ }
theorem readDraw_spec (a : Answer) : decoded (fields a.toNat)=observation (readDraw a):=by
 unfold observation
 rw [(guard_rule _).2]
 rfl
theorem observation_injective (d e : Draw) (h : observation d=observation e) : d=e:=by
 rcases d with ⟨⟨a,b,c,d⟩,u,r,k,o,t⟩
 rcases e with ⟨⟨a',b',c',d'⟩,u',r',k',o',t'⟩
 simp only [observation,Prod.mk.injEq] at h
 obtain ⟨ha,hb,hc,hd,hu,hr,hk,hw,ho,ht⟩:=h
 have ea:=Fin.ext ha
 have eb:=Fin.ext hb
 have ec:=Fin.ext hc
 have ed:=Fin.ext hd
 subst a' b' c' d'
 have eo:=Fin.ext ho
 have er:=Fin.ext hr
 have ew:=Fin.ext hw
 have et:=Fin.ext ht
 have eu:=Fin.ext hu
 subst o' r' k' t' u'
 rfl
abbrev Target:=Fin 412→ Fin T
abbrev Mask:=Position→ Prop
def Pass (keep : Mask) (target : Target) (a : Answer) : Prop :=
 keep (readDraw a).pos∧Cut (target (readDraw a).pos.f3) (fields a.toNat)
theorem sample (keep : Mask) (target : Target) (d : Draw) (a : Answer) :
   (Pass keep target a∧readDraw a=d) ↔
   keep d.pos ∧ ∃ i : Ix d,answer d (target d.pos.f3) i=a:=by
 rw [← hit_answer,canonical_iff,readDraw_spec]
 constructor
 · rintro ⟨⟨m,h⟩,rfl⟩
   exact ⟨m,h,rfl⟩
 · rintro ⟨m,h,o⟩
   have e:=observation_injective _ _ o
   subst d
   exact ⟨⟨m,h⟩,rfl⟩
end A156.Sampling
end
section
namespace A156.Sampling
open A156.Digest
def splitPair {m n : Nat} (x : Fin (m*n)) : Fin m × Fin n :=
  have hp : 0 < m:=by
    have h:=x.isLt
    by_cases hm : m=0
    · simp [hm] at h
    · omega
  (⟨x.val%m,Nat.mod_lt _ hp⟩,⟨x.val/m,(Nat.div_lt_iff_lt_mul hp).2 (by rw [Nat.mul_comm n m]; exact x.isLt)⟩)
def packPair {m n : Nat} (s : Fin m × Fin n) : Fin (m*n) :=
  ⟨s.1.val+m*s.2.val,combine s.1.isLt s.2.isLt⟩
theorem pack_split {m n : Nat} (x : Fin (m*n)) : packPair (splitPair x)=x :=
  Fin.ext (Nat.mod_add_div _ _)
theorem split_pack {m n : Nat} (s : Fin m × Fin n) : splitPair (packPair s)=s:=by
  exact Prod.ext (Fin.ext (takeLow s.1.isLt s.2.val)) (Fin.ext (takeHigh s.1.isLt s.2.val))
def copies (p : Position):=residual 960 p.f1.val * residual 312 p.f3.val
def count (p : Position):=copies p * (K*J)
def index (d : Draw) (n : Fin (count d.pos)) : Ix d :=
 let s:=splitPair (m:=copies d.pos) (n:=K*J) n
 (splitPair s.1,splitPair s.2)
def number (d : Draw) (i : Ix d) : Fin (count d.pos) :=
 packPair (packPair i.1,packPair i.2)
theorem index_number (d : Draw) (i : Ix d) : index d (number d i)=i:=by
 dsimp only [index,number]
 rw [split_pack]
 simp only [split_pack]
theorem number_index (d : Draw) (n : Fin (count d.pos)) : number d (index d n)=n:=by
 dsimp only [index,number]
 let t:=splitPair (m:=copies d.pos) (n:=K*J) n
 have h : packPair (splitPair (m:=residual 960 d.pos.f1.val)
   (n:=residual 312 d.pos.f3.val) t.1)=t.1:=pack_split _
 rw [h,pack_split]
 exact pack_split (m:=copies d.pos) (n:=K*J) n
def nth (target : Target) (d : Draw) (i : Fin (count d.pos)) : Answer :=
 answer d (target d.pos.f3) (index d i)
theorem exact_count (keep : Mask) (target : Target) (d : Draw) :
   (∀ i j,nth target d i=nth target d j→ i=j) ∧
   (∀ a,(Pass keep target a∧readDraw a=d) ↔
     keep d.pos ∧ ∃ i : Fin (count d.pos),nth target d i=a):=by
 constructor
 · intro i j h
   have eq : index d i=index d j:=answer_injective d _ _ _ h
   rw [← number_index d i,eq,number_index]
 · intro a
   rw [sample]
   constructor
   · rintro ⟨hm,w,rfl⟩
     refine ⟨hm,number d w,?_⟩
     unfold nth
     rw [index_number]
   · rintro ⟨hm,i,rfl⟩
     exact ⟨hm,index d i,rfl⟩
theorem count_balance (p : Position) :
  owners p * count p=16 * slots p * (K*J):=by
 unfold count copies
 rw [← Nat.mul_assoc,slot_balance]
theorem four_cases (p : Position) :
  ((p.f1.val < 960∧p.f3.val < 312)→ owners p=16∧slots p=25∧copies p=25) ∧
  ((p.f1.val < 960∧312 ≤ p.f3.val)→ owners p=32∧slots p=30∧copies p=15) ∧
  ((960 ≤ p.f1.val∧p.f3.val < 312)→ owners p=32∧slots p=30∧copies p=15) ∧
  ((960 ≤ p.f1.val∧312 ≤ p.f3.val)→ owners p=64∧slots p=36∧copies p=9):=by
 unfold owners slots copies residual weight arity
 by_cases a : p.f1.val < 960 <;> by_cases b : p.f3.val < 312 <;> simp [a,b] <;> omega
end A156.Sampling
end
section
namespace A156.Sampling
def digit {r n : Nat} (hr : 0 < r) (x : Fin (r^n)) (i : Fin n) : Fin r :=
  ⟨x.val / r^i.val % r,Nat.mod_lt _ hr⟩
def rank {r : Nat} : (n : Nat)→ (Fin n→ Fin r)→ Fin (r^n)
  | 0,_=>⟨0,by simp⟩
  | n+1,f =>
    Fin.cast Nat.pow_succ'.symm (packPair (f 0,rank n (fun j=>f j.succ)))
theorem digits_rank {r : Nat} (hr : 0 < r) (n : Nat) (f : Fin n→ Fin r) :
    digit hr (rank n f)=f:=by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    let z:=rank n (fun j=>f j.succ)
    have h : (rank (n+1) f).val=(f 0).val+r*z.val:=by rfl
    cases i using Fin.cases with
    | zero =>
      apply Fin.ext
      change (rank (n+1) f).val/r^0%r=_
      rw [h,Nat.pow_zero,Nat.div_one,takeLow (f 0).isLt]
    | succ i =>
      apply Fin.ext
      change (rank (n+1) f).val/r^(i.val+1)%r=_
      rw [h,Nat.pow_succ',← Nat.div_div_eq_div_mul,takeHigh (f 0).isLt]
      exact congrArg Fin.val (congrFun (ih (fun j=>f j.succ)) i)
theorem rank_digits {r : Nat} (hr : 0 < r) (n : Nat) (x : Fin (r^n)) :
    rank n (digit hr x)=x:=by
  induction n with
  | zero =>
    have h:=x.isLt
    simp at h
    apply Fin.ext
    change 0=_
    omega
  | succ n ih =>
    let tail : Fin (r^n):=⟨x.val/r,(Nat.div_lt_iff_lt_mul hr).2 (by rw [← Nat.pow_succ]; exact x.isLt)⟩
    have he : (fun j : Fin n=>digit hr x j.succ)=digit hr tail:=by
      funext j
      apply Fin.ext
      change x.val/r^(j.val+1)%r=x.val/r/r^j.val%r
      rw [Nat.pow_succ' (n:=j.val), Nat.div_div_eq_div_mul]
    apply Fin.ext
    change (x.val / r^0 % r) + r*(rank n (fun j=>digit hr x j.succ)).val=x.val
    rw [he,ih,Nat.pow_zero,Nat.div_one]
    exact Nat.mod_add_div _ _
end A156.Sampling
end
section
namespace A156.Fts
open A156.Sampling
def lexWords : List Nat→ Nat→ List (List Nat)
 | [],s=>if s=0 then [[]] else []
 | c :: cs,s=>(List.range (min c s + 1)).flatMap fun j =>
     (lexWords cs (s - j)).map (j :: ·)
def lexLt : List Nat→ List Nat→ Bool
 | [],[]=>false
 | x :: xs,y :: ys=>if x < y then true else if x=y then lexLt xs ys else false
 | _,_=>false
def c52List : List (List Nat):=lexWords [8,8,8] 9
def c178List : List (List Nat):=lexWords [8,8,5,5] 9
theorem c52_length : c52List.length=52:=by decide +kernel
theorem c178_length : c178List.length=178:=by decide +kernel
def guardWord (w : List Nat) : Nat:=(w.getD 1 0 + w.getD 3 0 + w.getD 5 0) % 2
def guardSuff (pos : Nat) : List Nat→ Nat
 | []=>0
 | d :: ds=>((if pos % 2=1 then d else 0) + guardSuff (pos + 1) ds) % 2
theorem guardSuff_zero_len6 (w : List Nat) (h : w.length=6) :
  guardSuff 0 w=guardWord w:=by
 rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
 simp only [guardSuff,guardWord,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
  List.getElem?_cons_succ,Option.getD_some,Nat.zero_add]
 have h0 : ¬ (0 : Nat) % 2=1:=by decide
 simp only [if_neg h0,if_true]
 omega
def rootMax (i : Nat) : Nat := ([5,7,8,8,9,10] : List Nat).getD i 0
def rootCaps (pos : Nat) : Nat → List Nat
 | 0 => []
 | rem+1 => rootMax pos :: rootCaps (pos+1) rem
theorem rootMax_le (k : Nat) (hk : k < 6) : rootMax k ≤ 10 := by
 match k,hk with
 | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide
def rootSuff (pos rem s par : Nat) : List (List Nat) :=
 (lexWords (rootCaps pos rem) s).filter (fun w=>guardSuff pos w == par % 2)
def rootFullList (g : Nat) : List (List Nat) :=
 (lexWords [5,7,8,8,9,10] 17).filter (fun w=>guardWord w == g % 2)
def rootCountSpec (pos : Nat) : Nat→ Nat→ Nat→ Nat
 | 0,s,par=>if s=0∧par % 2=0 then 1 else 0
 | rem + 1,s,par =>
   ((List.range (min (rootMax pos) s + 1)).map fun j =>
    rootCountSpec (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).sum
def dpCell (tbl : List (Nat × Nat)) (s par : Nat) : Nat :=
 let cell:=tbl.getD s (0,0)
 if par % 2=0 then cell.1 else cell.2
def rootTable : Nat→ Nat→ List (Nat × Nat)
 | _,0=>(1,0) :: List.replicate 17 (0,0)
 | pos,rem + 1 =>
     let prev:=rootTable (pos + 1) rem
     (List.range 18).map fun s =>
       let cnt := fun par =>
         ((List.range (min (rootMax pos) s + 1)).map fun j =>
           dpCell prev (s - j) ((par + if pos % 2=1 then j else 0) % 2)).sum
       (cnt 0,cnt 1)
def rootCount (pos rem s par : Nat) : Nat :=
 dpCell (rootTable pos rem) s par
theorem rootCount_eq_spec (pos rem s par : Nat) (hs : s ≤ 17) :
   rootCount pos rem s par=rootCountSpec pos rem s par:=by
 induction rem generalizing pos s par with
 | zero =>
   unfold rootCount rootCountSpec dpCell rootTable
   cases s with
   | zero =>
     simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,
       true_and]
   | succ s' =>
     have hs' : s' < 17 := by omega
     simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
       List.getElem?_replicate,if_pos hs',Option.getD_some,
       show ¬ (s' + 1 = 0 ∧ par % 2 = 0) by omega, if_false]
     split <;> rfl
 | succ rem ih =>
   unfold rootCount rootCountSpec dpCell
   simp only [rootTable,List.getD_eq_getElem?_getD,List.getElem?_map,
     List.getElem?_range (by omega : s < 18),Option.map_some,Option.getD_some]
   by_cases hp : par % 2=0
   · rw [if_pos hp]
     congr 1
     apply List.map_congr_left
     intro j hj
     have hje : s - j ≤ 17:=by omega
     have hmod : (par + if pos % 2=1 then j else 0) % 2 =
         (0 + if pos % 2=1 then j else 0) % 2:=by omega
     rw [hmod]
     exact ih (pos + 1) (s - j) _ hje
   · rw [if_neg hp]
     congr 1
     apply List.map_congr_left
     intro j hj
     have hje : s - j ≤ 17:=by omega
     have hmod : (par + if pos % 2=1 then j else 0) % 2 =
         (1 + if pos % 2=1 then j else 0) % 2:=by omega
     rw [hmod]
     exact ih (pos + 1) (s - j) _ hje
theorem root_class_sizes :
  rootCount 0 6 17 0=8126∧rootCount 0 6 17 1=8117:=by
 decide +kernel
def pickDigit (cnt : Nat→ Nat) : Nat→ Nat→ Nat→ Nat × Nat
 | 0,d,r=>(d,r)
 | fuel + 1,d,r =>
   let c:=cnt d
   if r < c then (d,r) else pickDigit cnt fuel (d + 1) (r - c)
def unrankRootFull (pos : Nat) : Nat→ Nat→ Nat→ Nat→ List Nat
 | 0,_,_,_=>[]
 | rem + 1,s,par,rank =>
     let cap:=min (rootMax pos) s
     let cnt := fun j =>
       rootCount (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)
     let (j,remRank):=pickDigit cnt cap 0 rank
     j :: unrankRootFull (pos + 1) rem (s - j)
       ((par + if pos % 2=1 then j else 0) % 2) remRank
def rootWord (g r : Nat) : List Nat :=
 let g' := g % 2
 let n:=rootCount 0 6 17 g'
 unrankRootFull 0 6 17 g' (r * n / 8112)
theorem mem_lexWords {cs : List Nat} {s : Nat} {w : List Nat} (hw : w ∈ lexWords cs s) :
    w.length=cs.length∧w.sum=s ∧
    ∀ k (hk : k < w.length),w[k] ≤ cs.getD k 0:=by
  induction cs generalizing s w with
  | nil =>
    unfold lexWords at hw
    split at hw
    · rename_i hs
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨rfl,hs.symm,fun k hk=>by simp at hk⟩
    · simp at hw
  | cons c cs ih =>
    simp only [lexWords,List.mem_flatMap,List.mem_range,List.mem_map] at hw
    rcases hw with ⟨j,hj,ws,hws,rfl⟩
    obtain ⟨hlen,hsum,hbound⟩:=ih hws
    refine ⟨by simp [hlen],by simp [hsum]; omega,?_⟩
    intro k hk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
        Option.getD_some]
      omega
    | succ k' =>
      simp only [List.getElem_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
      exact hbound k' (by simp at hk; omega)
private theorem guardSuff_cons_eq (pos j par : Nat) (ws : List Nat) :
   (guardSuff pos (j :: ws) == par % 2) =
   (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2):=by
 have hlt : guardSuff (pos + 1) ws < 2:=by
   cases ws with
   | nil=>simp [guardSuff]
   | cons _ _=>simp only [guardSuff]; exact Nat.mod_lt _ (by decide)
 simp only [guardSuff]
 cases hb : (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2)
 · simp only [beq_eq_false_iff_ne] at hb ⊢
   omega
 · simp only [beq_iff_eq] at hb ⊢
   omega
private theorem rootSuff_succ (pos rem s par : Nat) :
   rootSuff pos (rem + 1) s par =
     (List.range (min (rootMax pos) s + 1)).flatMap fun j =>
       (rootSuff (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·):=by
 unfold rootSuff
 simp only [rootCaps,lexWords,List.filter_flatMap,List.filter_map]
 congr 1
 funext j
 congr 1
 apply List.filter_congr
 intro ws _
 simpa [Function.comp] using guardSuff_cons_eq pos j par ws
theorem rootSuff_length (pos rem s par : Nat) :
   (rootSuff pos rem s par).length=rootCountSpec pos rem s par:=by
 induction rem generalizing pos s par with
 | zero =>
   unfold rootSuff rootCountSpec rootCaps lexWords
   by_cases hs : s=0
   · subst hs
     simp only [ite_true,List.filter_cons,List.filter_nil,guardSuff]
     by_cases hp : par % 2=0
     · simp [hp]
     · have hne : (0 == par % 2)=false:=beq_false_of_ne (Ne.symm hp)
       simp [hp,hne]
   · simp [hs]
 | succ rem ih =>
   rw [rootSuff_succ,rootCountSpec,List.length_flatMap]
   congr 1
   apply List.map_congr_left
   intro j _
   rw [List.length_map,ih]
theorem rootSuff_length_eq_count (pos rem s par : Nat) (hs : s ≤ 17) :
  (rootSuff pos rem s par).length=rootCount pos rem s par:=by
 rw [rootSuff_length,rootCount_eq_spec pos rem s par hs]
theorem rootFullList_eq_rootSuff (g : Nat) : rootFullList g=rootSuff 0 6 17 g:=by
 unfold rootFullList rootSuff
 change (lexWords ([5,7,8,8,9,10]) 17).filter (fun w=>guardWord w == g % 2) =
  (lexWords ([5,7,8,8,9,10]) 17).filter (fun w=>guardSuff 0 w == g % 2)
 apply List.filter_congr
 intro w hw
 have hlen : w.length=6:=(mem_lexWords hw).1
 rw [guardSuff_zero_len6 w hlen]
theorem rootFullList_length (g : Nat) :
  (rootFullList g).length=rootCount 0 6 17 (g % 2):=by
 rw [rootFullList_eq_rootSuff,rootSuff_length_eq_count 0 6 17 g (by decide)]
 unfold rootCount dpCell
 rw [Nat.mod_mod]
private theorem flatMap_range'_getElem? {α : Type} (f : Nat→ List α)
    (n start r : Nat) (hr : r < ((List.range' start n).map (fun j => (f j).length)).sum) :
    let (j,rem):=pickDigit (fun k=>(f k).length) (n - 1) start r
    ((List.range' start n).flatMap f)[r]? = (f j)[rem]? ∧
    start ≤ j∧j < start + n∧rem < (f j).length:=by
  induction n generalizing start r with
  | zero=>simp at hr
  | succ n ih =>
    rw [List.range'_succ,List.flatMap_cons]
    cases n with
    | zero =>
      simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero] at hr
      simp only [Nat.add_sub_cancel,pickDigit,List.range'_zero,List.flatMap_nil,
        List.append_nil]
      exact ⟨trivial,Nat.le_refl _,by omega,hr⟩
    | succ n' =>
      simp only [Nat.add_sub_cancel,pickDigit]
      simp only [List.range'_succ,List.map_cons,List.sum_cons] at hr
      by_cases hlt : r < (f start).length
      · rw [if_pos hlt]
        refine ⟨by rw [List.getElem?_append_left hlt],Nat.le_refl _,by omega,hlt⟩
      · rw [if_neg hlt]
        have hr' : r - (f start).length <
            ((List.range' (start + 1) (n' + 1)).map (fun j => (f j).length)).sum := by
          simp only [List.range'_succ,List.map_cons,List.sum_cons] at hr ⊢
          omega
        have step:=ih (start + 1) (r - (f start).length) hr'
        have hge : (f start).length ≤ r:=Nat.le_of_not_lt hlt
        simp only [Nat.add_sub_cancel] at step
        rw [List.getElem?_append_right hge]
        exact ⟨step.1,by omega,by omega,step.2.2.2⟩
theorem unrankRootFull_eq_getElem? (pos rem s par r : Nat) (hs : s ≤ 17)
   (hr : r < rootCount pos rem s par) :
   (rootSuff pos rem s par)[r]? = some (unrankRootFull pos rem s par r):=by
 induction rem generalizing pos s par r with
 | zero =>
   rw [rootCount_eq_spec pos 0 s par hs] at hr
   unfold rootCountSpec at hr
   split at hr
   · rename_i hsp
     obtain ⟨rfl,hp⟩:=hsp
     have hr0 : r=0:=by omega
     subst hr0
     unfold rootSuff unrankRootFull rootCaps lexWords
     simp [guardSuff,hp]
   · omega
 | succ rem ih =>
   rw [rootSuff_succ]
   have hsum : r < ((List.range' 0 (min (rootMax pos) s + 1)).map fun j =>
       ((rootSuff (pos + 1) rem (s - j)
         ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·)).length).sum:=by
     rw [← List.range_eq_range']
     have hlen:=rootSuff_length_eq_count pos (rem + 1) s par hs
     rw [rootSuff_succ,List.length_flatMap] at hlen
     omega
   have hstep:=flatMap_range'_getElem?
     (fun j=>(rootSuff (pos + 1) rem (s - j)
       ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·))
     (min (rootMax pos) s + 1) 0 r hsum
   have hcntEq :
       (fun k=>((rootSuff (pos + 1) rem (s - k)
         ((par + if pos % 2=1 then k else 0) % 2)).map (k :: ·)).length) =
       (fun k=>rootCount (pos + 1) rem (s - k)
         ((par + if pos % 2=1 then k else 0) % 2)):=by
     funext k
     rw [List.length_map,rootSuff_length_eq_count (pos + 1) rem (s - k) _ (by omega)]
   rw [← List.range_eq_range',Nat.add_sub_cancel] at hstep
   rw [hcntEq] at hstep
   rcases hstep with ⟨hget,_,_,hremLt⟩
   rw [List.length_map,rootSuff_length_eq_count (pos + 1) rem (s - _) _ (by omega)] at hremLt
   unfold unrankRootFull
   dsimp only at hget hremLt ⊢
   rw [hget,List.getElem?_map,ih (pos + 1) (s - _) _ _ (by omega) hremLt]
   rfl
theorem rootWord_eq_getElem? (g : Nat) (r : Fin 8112) :
   (rootFullList g)[r.val * (rootFullList g).length / 8112]? = some (rootWord g r.val):=by
 rw [rootFullList_length,rootFullList_eq_rootSuff]
 have hn : 0 < rootCount 0 6 17 (g % 2):=by
   rcases Nat.mod_two_eq_zero_or_one g with h | h <;> rw [h]
   · rw [root_class_sizes.1]; decide
   · rw [root_class_sizes.2]; decide
 have hlt : r.val * rootCount 0 6 17 (g % 2) / 8112 < rootCount 0 6 17 (g % 2):=by
   have hmul : r.val * rootCount 0 6 17 (g % 2) < 8112 * rootCount 0 6 17 (g % 2) :=
     Nat.mul_lt_mul_of_pos_right r.isLt hn
   exact Nat.div_lt_of_lt_mul hmul
 have hmod : rootSuff 0 6 17 g=rootSuff 0 6 17 (g % 2):=by
   unfold rootSuff
   simp
 rw [hmod]
 exact unrankRootFull_eq_getElem? 0 6 17 (g % 2) _ (by decide) hlt
theorem rootWord_eq_getD (g : Nat) (r : Fin 8112) :
  rootWord g r.val=(rootFullList g).getD (r.val * (rootFullList g).length / 8112) []:=by
 rw [List.getD_eq_getElem?_getD,rootWord_eq_getElem? g r]
 rfl
theorem rootWord_mem (g : Nat) (r : Fin 8112) : rootWord g r.val ∈ rootFullList g :=
 List.mem_of_getElem? (rootWord_eq_getElem? g r)
theorem rootWord_spec (g : Nat) (r : Fin 8112) :
  (rootWord g r.val).length=6 ∧
  (rootWord g r.val).sum=17 ∧
  guardWord (rootWord g r.val)=g % 2 ∧
  ∀ k < 6,(rootWord g r.val).getD k 0 ≤ 10:=by
 have hm:=rootWord_mem g r
 unfold rootFullList at hm
 obtain ⟨hmem,hguard⟩:=List.mem_filter.mp hm
 obtain ⟨hlen,hsum,hbound⟩:=mem_lexWords hmem
 have hlen6 : (rootWord g r.val).length=6:=hlen
 refine ⟨hlen6,hsum,beq_iff_eq.mp hguard,?_⟩
 intro k hk
 have hb:=hbound k (by omega)
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k < (rootWord g r.val).length)]
 exact Nat.le_trans hb (rootMax_le k hk)
private theorem lexWords_pairwise (cs : List Nat) (s : Nat) :
   (lexWords cs s).Pairwise (fun a b=>lexLt a b=true):=by
 induction cs generalizing s with
 | nil =>
   unfold lexWords
   split <;> simp
 | cons c cs ih =>
   unfold lexWords
   rw [List.pairwise_flatMap]
   refine ⟨?_,?_⟩
   · intro j _
     rw [List.pairwise_map]
     refine (ih (s - j)).imp ?_
     intro a b hab
     simp [lexLt,hab]
   · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range)
     intro j₁ j₂ _ _ hlt a ha b hb
     rcases List.mem_map.mp ha with ⟨a',_,rfl⟩
     rcases List.mem_map.mp hb with ⟨b',_,rfl⟩
     simp [lexLt,hlt]
theorem rootFullList_strictMono (g : Nat) :
  (rootFullList g).Pairwise (fun a b=>lexLt a b=true) :=
 (lexWords_pairwise [5,7,8,8,9,10] 17).filter _
theorem rootWord_strictMono (g : Nat) {r₁ r₂ : Fin 8112} (hlt : r₁.val < r₂.val) :
    lexLt (rootWord g r₁.val) (rootWord g r₂.val)=true:=by
  have hn : 8112 ≤ (rootFullList g).length:=by
    rw [rootFullList_length]
    rcases Nat.mod_two_eq_zero_or_one g with h | h <;> rw [h]
    · rw [root_class_sizes.1]; decide
    · rw [root_class_sizes.2]; decide
  have hidx : r₁.val * (rootFullList g).length / 8112 <
      r₂.val * (rootFullList g).length / 8112:=by
    have hdiff : (r₁.val + 1) * (rootFullList g).length ≤ r₂.val * (rootFullList g).length :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul,Nat.one_mul] at hdiff
    omega
  have h1:=rootWord_eq_getElem? g r₁
  have h2:=rootWord_eq_getElem? g r₂
  have hlt2 : r₂.val * (rootFullList g).length / 8112 < (rootFullList g).length:=by
    have hpos : 0 < (rootFullList g).length:=by omega
    have hmul : r₂.val * (rootFullList g).length < 8112 * (rootFullList g).length :=
      Nat.mul_lt_mul_of_pos_right r₂.isLt hpos
    exact Nat.div_lt_of_lt_mul hmul
  have hlt1 : r₁.val * (rootFullList g).length / 8112 < (rootFullList g).length :=
    Nat.lt_trans hidx hlt2
  have hp:=List.pairwise_iff_getElem.mp (rootFullList_strictMono g)
    (r₁.val * (rootFullList g).length / 8112)
    (r₂.val * (rootFullList g).length / 8112) hlt1 hlt2 hidx
  have he1 : (rootFullList g)[r₁.val * (rootFullList g).length / 8112]=rootWord g r₁.val:=by
    rw [List.getElem?_eq_getElem hlt1] at h1
    exact Option.some.inj h1
  have he2 : (rootFullList g)[r₂.val * (rootFullList g).length / 8112]=rootWord g r₂.val:=by
    rw [List.getElem?_eq_getElem hlt2] at h2
    exact Option.some.inj h2
  rwa [he1,he2] at hp
theorem lexLt_irrefl (a : List Nat) : lexLt a a=false:=by
 induction a with
 | nil=>rfl
 | cons x xs ih=>simp [lexLt,ih]
theorem rootWord_injective (g : Nat) {r₁ r₂ : Fin 8112}
    (eq : rootWord g r₁.val=rootWord g r₂.val) : r₁ = r₂ := by
  rcases Nat.lt_trichotomy r₁.val r₂.val with h | h | h
  · have hlt:=rootWord_strictMono g h
    rw [eq,lexLt_irrefl] at hlt
    contradiction
  · exact Fin.ext h
  · have hlt:=rootWord_strictMono g h
    rw [eq,lexLt_irrefl] at hlt
    contradiction
def rootDigit (d : Draw) (k : Nat) : Nat:=(rootWord (guard d) d.root.val).getD k 0
def ordinaryTriple (d : Draw) (m : Nat) : List Nat :=
 c52List.getD (d.ordinary.val / 52 ^ m % 52) []
def terminalWord (d : Draw) : List Nat :=
 c178List.getD d.terminal.val []
def ringDigit (d : Draw) (i : Nat) : Nat :=
 if i < 36 then (ordinaryTriple d (i / 3)).getD (i % 3) 0
 else (terminalWord d).getD (i - 36) 0
def termDigit1 (d : Draw) : Nat:=(terminalWord d).getD 2 0
def termDigit2 (d : Draw) : Nat:=(terminalWord d).getD 3 0
theorem rootDigit_max (d : Draw) (k : Nat) : rootDigit d k ≤ rootMax k := by
 unfold rootDigit
 have hm := rootWord_mem (guard d) d.root
 have hx := mem_lexWords (List.mem_filter.mp hm).1
 by_cases hk : k < (rootWord (guard d) d.root.val).length
 · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
   exact hx.2.2 k hk
 · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
   exact Nat.zero_le _
theorem rootDigit_le (d : Draw) (k : Nat) : rootDigit d k ≤ 10:=by
 unfold rootDigit
 have hspec:=rootWord_spec (guard d) d.root
 by_cases hk : k < 6
 · exact hspec.2.2.2 k hk
 · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
   decide
private theorem c52_at_props (idx : Nat) (h : idx < 52) :
  let w:=c52List.getD idx []
  w.length=3∧w.getD 0 0 ≤ 8∧w.getD 1 0 ≤ 8∧w.getD 2 0 ≤ 8 ∧
  w.getD 0 0 + w.getD 1 0 + w.getD 2 0=9:=by
 have hall : (List.range 52).all (fun i =>
   let w:=c52List.getD i []
   w.length == 3 && w.getD 0 0 ≤ 8 && w.getD 1 0 ≤ 8 && w.getD 2 0 ≤ 8 &&
   w.getD 0 0 + w.getD 1 0 + w.getD 2 0 == 9)=true:=by
  decide +kernel
 have hmem:=List.all_eq_true.mp hall idx (List.mem_range.mpr h)
 simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hmem
 exact ⟨hmem.1.1.1.1,hmem.1.1.1.2,hmem.1.1.2,hmem.1.2,hmem.2⟩
private theorem c178_at_props (idx : Nat) (h : idx < 178) :
  let w:=c178List.getD idx []
  w.length=4∧w.getD 0 0 ≤ 8∧w.getD 1 0 ≤ 8∧w.getD 2 0 ≤ 5∧w.getD 3 0 ≤ 5 ∧
  w.getD 0 0 + w.getD 1 0 + w.getD 2 0 + w.getD 3 0=9:=by
 have hall : (List.range 178).all (fun i =>
   let w:=c178List.getD i []
   w.length == 4 && w.getD 0 0 ≤ 8 && w.getD 1 0 ≤ 8 && w.getD 2 0 ≤ 5 && w.getD 3 0 ≤ 5 &&
   w.getD 0 0 + w.getD 1 0 + w.getD 2 0 + w.getD 3 0 == 9)=true:=by
  decide +kernel
 have hmem:=List.all_eq_true.mp hall idx (List.mem_range.mpr h)
 simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hmem
 exact ⟨hmem.1.1.1.1.1,hmem.1.1.1.1.2,hmem.1.1.1.2,hmem.1.1.2,hmem.1.2,hmem.2⟩
theorem ringDigit_le (d : Draw) (i : Nat) (hi : i < 38) : ringDigit d i ≤ 8:=by
 unfold ringDigit
 split
 · have hp := c52_at_props (d.ordinary.val / 52 ^ (i / 3) % 52) (Nat.mod_lt _ (by decide))
   unfold ordinaryTriple
   match h : i % 3 with
   | 0=>exact hp.2.1
   | 1=>exact hp.2.2.1
   | 2=>exact hp.2.2.2.1
   | n + 3=>omega
 · have hp:=c178_at_props d.terminal.val d.terminal.isLt
   unfold terminalWord
   match h : i - 36 with
   | 0=>exact hp.2.1
   | 1=>exact hp.2.2.1
   | n + 2=>omega
theorem termDigit1_le (d : Draw) : termDigit1 d ≤ 5 :=
 (c178_at_props d.terminal.val d.terminal.isLt).2.2.2.1
theorem termDigit2_le (d : Draw) : termDigit2 d ≤ 5 :=
 (c178_at_props d.terminal.val d.terminal.isLt).2.2.2.2.1
theorem rootDigits_sum (d : Draw) : ((List.range 6).map (rootDigit d)).sum=17:=by
 have hspec:=rootWord_spec (guard d) d.root
 rcases hw : rootWord (guard d) d.root.val with
  _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨e,_ | ⟨f,_ | ⟨g,_ | _⟩⟩⟩⟩⟩⟩
 all_goals
  try (rw [hw] at hspec; simp at hspec)
 change rootDigit d 0 + (rootDigit d 1 + (rootDigit d 2 + (rootDigit d 3 +
  (rootDigit d 4 + (rootDigit d 5 + 0)))))=17
 simp only [rootDigit,hw,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
  List.getElem?_cons_succ,Option.getD_some]
 omega
theorem ordinaryTriple_sum (d : Draw) (m : Nat) :
   ringDigit d (3 * m) + ringDigit d (3 * m + 1) + ringDigit d (3 * m + 2) =
     if m < 12 then 9 else ringDigit d (3 * m) + ringDigit d (3 * m + 1) + ringDigit d (3 * m + 2):=by
 split
 · rename_i hm
   have h0 : 3 * m < 36:=by omega
   have h1 : 3 * m + 1 < 36:=by omega
   have h2 : 3 * m + 2 < 36:=by omega
   have hp:=c52_at_props (d.ordinary.val / 52 ^ m % 52) (Nat.mod_lt _ (by decide))
   simp only [ringDigit,if_pos h0,if_pos h1,if_pos h2,
     show 3 * m / 3=m by omega,show (3 * m + 1) / 3=m by omega,
     show (3 * m + 2) / 3=m by omega,show 3 * m % 3=0 by omega,
     show (3 * m + 1) % 3=1 by omega,show (3 * m + 2) % 3=2 by omega]
   exact hp.2.2.2.2
 · rfl
theorem terminal_sum (d : Draw) :
  ringDigit d 36 + ringDigit d 37 + termDigit1 d + termDigit2 d=9:=by
 have hp:=c178_at_props d.terminal.val d.terminal.isLt
 simp only [ringDigit,termDigit1,termDigit2,terminalWord]
 exact hp.2.2.2.2.2
theorem ringTermDigits_sum (d : Draw) :
  ((List.range 38).map (ringDigit d)).sum + termDigit1 d + termDigit2 d=117:=by
 have htri : ∀ m < 12,
   ringDigit d (3 * m) + ringDigit d (3 * m + 1) + ringDigit d (3 * m + 2)=9:=by
  intro m hm
  simpa [hm] using ordinaryTriple_sum d m
 have h0 : ringDigit d 0 + ringDigit d 1 + ringDigit d 2=9:=htri 0 (by decide)
 have h1 : ringDigit d 3 + ringDigit d 4 + ringDigit d 5=9:=htri 1 (by decide)
 have h2 : ringDigit d 6 + ringDigit d 7 + ringDigit d 8=9:=htri 2 (by decide)
 have h3 : ringDigit d 9 + ringDigit d 10 + ringDigit d 11=9:=htri 3 (by decide)
 have h4 : ringDigit d 12 + ringDigit d 13 + ringDigit d 14=9:=htri 4 (by decide)
 have h5 : ringDigit d 15 + ringDigit d 16 + ringDigit d 17=9:=htri 5 (by decide)
 have h6 : ringDigit d 18 + ringDigit d 19 + ringDigit d 20=9:=htri 6 (by decide)
 have h7 : ringDigit d 21 + ringDigit d 22 + ringDigit d 23=9:=htri 7 (by decide)
 have h8 : ringDigit d 24 + ringDigit d 25 + ringDigit d 26=9:=htri 8 (by decide)
 have h9 : ringDigit d 27 + ringDigit d 28 + ringDigit d 29=9:=htri 9 (by decide)
 have h10 : ringDigit d 30 + ringDigit d 31 + ringDigit d 32=9:=htri 10 (by decide)
 have h11 : ringDigit d 33 + ringDigit d 34 + ringDigit d 35=9:=htri 11 (by decide)
 have ht:=terminal_sum d
 have hsplit : ((List.range 38).map (ringDigit d)).sum =
   (ringDigit d 0 + ringDigit d 1 + ringDigit d 2) +
   (ringDigit d 3 + ringDigit d 4 + ringDigit d 5) +
   (ringDigit d 6 + ringDigit d 7 + ringDigit d 8) +
   (ringDigit d 9 + ringDigit d 10 + ringDigit d 11) +
   (ringDigit d 12 + ringDigit d 13 + ringDigit d 14) +
   (ringDigit d 15 + ringDigit d 16 + ringDigit d 17) +
   (ringDigit d 18 + ringDigit d 19 + ringDigit d 20) +
   (ringDigit d 21 + ringDigit d 22 + ringDigit d 23) +
   (ringDigit d 24 + ringDigit d 25 + ringDigit d 26) +
   (ringDigit d 27 + ringDigit d 28 + ringDigit d 29) +
   (ringDigit d 30 + ringDigit d 31 + ringDigit d 32) +
   (ringDigit d 33 + ringDigit d 34 + ringDigit d 35) +
   (ringDigit d 36 + ringDigit d 37):=by
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil]
  omega
 omega
theorem fts_sibling_steps_sum (d : Draw) :
  ((List.range 6).map (rootDigit d)).sum +
  ((List.range 38).map (ringDigit d)).sum +
  termDigit1 d + termDigit2 d=134:=by
 have hr:=rootDigits_sum d
 have hrt:=ringTermDigits_sum d
 omega
end A156.Fts
end
section
namespace A156.Sampling
open A156.Digest
abbrev Local (p : Position) :=
 Fin (owners p) × Fin (2^44) × Fin 8112 × Fin (52^12) × Fin 178
def atPos (p : Position) (l : Local p) : Draw :=
 ⟨p,l.1,l.2.1,l.2.2.1,l.2.2.2.1,l.2.2.2.2⟩
theorem atPos_inj {p : Position} (i j : Local p) (h : atPos p i=atPos p j) : i=j:=by
  rcases i with ⟨u,r,k,o,t⟩
  rcases j with ⟨v,s,l,a,b⟩
  simp [atPos] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h
  rfl
def localAnswer (target : Target) (p : Position) (w : Local p × Fin (count p)) : Answer :=
 nth target (atPos p w.1) w.2
theorem read_nth (target : Target) (d : Draw) (i : Fin (count d.pos)) :
  readDraw (nth target d i)=d:=by
 have h:=(exact_count (fun _=>True) target d).2 (nth target d i)
 exact (h.2 ⟨trivial,i,rfl⟩).2
theorem localAnswer_inj (target : Target) (p : Position) (i j : Local p × Fin (count p))
  (h : localAnswer target p i=localAnswer target p j) : i=j:=by
 rcases i with ⟨a,u⟩
 rcases j with ⟨b,v⟩
 change nth target (atPos p a) u=nth target (atPos p b) v at h
 have e : atPos p a=atPos p b:=by
  exact (read_nth target (atPos p a) u).symm.trans ((congrArg readDraw h).trans (read_nth target (atPos p b) v))
 have he:=atPos_inj a b e
 subst b
 have e' : u = v := (exact_count (fun _ => True) target (atPos p a)).1 u v h
 rw [e']
theorem at_position (keep : Mask) (target : Target) (p : Position) (z : Answer) :
   (Pass keep target z∧(readDraw z).pos=p) ↔
   keep p ∧ ∃ w : Local p × Fin (count p),localAnswer target p w=z:=by
 constructor
 · rintro ⟨h,rfl⟩
   let d:=readDraw z
   let l : Local d.pos:=(d.owner,d.route,d.root,d.ordinary,d.terminal)
   obtain ⟨m,u,e⟩:=((exact_count keep target d).2 z).1 ⟨h,rfl⟩
   exact ⟨m,(l,u),e⟩
 · rintro ⟨m,⟨l,u⟩,rfl⟩
   have h:=((exact_count keep target (atPos p l)).2 _).2 ⟨m,u,rfl⟩
   exact ⟨h.1,congrArg Draw.pos h.2⟩
def total (p : Position):=(owners p * (2^44 * (8112 * (52^12 * 178)))) * count p
theorem position_mass (p : Position) :
  total p=slots p * (16 * (K*J) * 2^44 * 8112 * 52^12 * 178):=by
 unfold total
 rw [Nat.mul_right_comm,count_balance]
 ac_rfl
end A156.Sampling
end
section
namespace A156.GuardedRoots
open A156.Fts
def pickSorted {α : Type} (n : Nat) : Nat→ Nat→ List α → List α
  | _,_,[]=>[]
  | r,idx,x :: xs =>
    if r < 8112 then
      if r * n / 8112 == idx then x :: pickSorted n (r + 1) (idx + 1) xs
      else pickSorted n r (idx + 1) xs
    else []
theorem pickSorted_eq {α : Type} (dflt : α) (n : Nat) (hn : 8112 ≤ n) :
    ∀ (xs : List α) (r idx : Nat),
      idx + xs.length=n→
      (r < 8112→ idx ≤ r * n / 8112)→
      pickSorted n r idx xs =
        (List.range (8112 - r)).map (fun t=>xs.getD ((r + t) * n / 8112 - idx) dflt)
  | [],r,idx,hlen,hle=>by
    simp only [List.length_nil,Nat.add_zero] at hlen
    by_cases hr : r < 8112
    · have h1:=hle hr
      have h2 : r * n < 8112 * n:=Nat.mul_lt_mul_of_pos_right hr (by omega)
      have h3 : r * n / 8112 < n:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm n 8112]; exact h2)
      omega
    · have h0 : 8112 - r = 0 := by omega
      simp [pickSorted,h0]
  | x :: xs,r,idx,hlen,hle=>by
    simp only [List.length_cons] at hlen
    rw [pickSorted]
    by_cases hr : r < 8112
    · rw [if_pos hr]
      have hle' := hle hr
      by_cases heq : r * n / 8112=idx
      · rw [if_pos (beq_iff_eq.mpr heq)]
        have hstep : r + 1 < 8112→ idx + 1 ≤ (r + 1) * n / 8112:=by
          intro _
          have hm : (r + 1) * n=r * n + n:=by rw [Nat.add_mul,Nat.one_mul]
          have hq : r * n / 8112 + 1 ≤ (r * n + n) / 8112:=by
            have h1 : r * n + 8112 ≤ r * n + n:=Nat.add_le_add_left hn _
            have h2:=Nat.div_le_div_right (c:=8112) h1
            rwa [Nat.add_div_right _ (by decide : 0 < 8112)] at h2
          omega
        have ih:=pickSorted_eq dflt n hn xs (r + 1) (idx + 1) (by omega) hstep
        rw [ih]
        have hrsub : 8112 - r=(8112 - (r + 1)) + 1:=by omega
        rw [hrsub,List.range_succ_eq_map,List.map_cons,List.map_map]
        congr 1
        · simp [heq]
        · apply List.map_congr_left
          intro t _
          simp only [Function.comp]
          have hpos : (r + (t + 1)) * n / 8112 > idx:=by
            have hlt : r + 1 ≤ r + (t + 1):=by omega
            have hm1 : (r + 1) * n ≤ (r + (t + 1)) * n:=Nat.mul_le_mul_right n hlt
            have hm2 : (r + 1) * n / 8112 ≤ (r + (t + 1)) * n / 8112:=Nat.div_le_div_right hm1
            have hm3 : idx + 1 ≤ (r + 1) * n / 8112:=by
              have h1 : r * n + 8112 ≤ r * n + n:=Nat.add_le_add_left hn _
              have h2:=Nat.div_le_div_right (c:=8112) h1
              rw [Nat.add_div_right _ (by decide : 0 < 8112)] at h2
              have hm : (r + 1) * n=r * n + n:=by rw [Nat.add_mul,Nat.one_mul]
              omega
            omega
          have hsub : (r + (t + 1)) * n / 8112 - idx=((r + 1 + t) * n / 8112 - (idx + 1)) + 1:=by
            have hadd : r + (t + 1)=r + 1 + t:=by omega
            rw [hadd] at hpos ⊢
            omega
          rw [hsub]
          rfl
      · rw [if_neg (by simpa [beq_iff_eq] using heq)]
        have ih:=pickSorted_eq dflt n hn xs r (idx + 1) (by omega) (fun _=>by omega)
        rw [ih]
        apply List.map_congr_left
        intro t _
        have hgt : idx < (r + t) * n / 8112:=by
          have hm1 : r * n ≤ (r + t) * n:=Nat.mul_le_mul_right n (by omega)
          have hm2 : r * n / 8112 ≤ (r + t) * n / 8112:=Nat.div_le_div_right hm1
          omega
        have hsub : (r + t) * n / 8112 - idx=((r + t) * n / 8112 - (idx + 1)) + 1:=by omega
        rw [hsub]
        rfl
    · rw [if_neg hr]
      have h0 : 8112 - r=0:=by omega
      simp [h0]
def bookList (g : Fin 2) : List (List Nat) :=
 pickSorted (if g.val=0 then 8126 else 8117) 0 0 (rootFullList g.val)
theorem rootFullList_len_fin (g : Fin 2) :
   (rootFullList g.val).length=if g.val=0 then 8126 else 8117:=by
 rw [rootFullList_length]
 rcases g with ⟨g,hg⟩
 have hc : g=0∨g=1:=by omega
 rcases hc with rfl | rfl
 · exact root_class_sizes.1
 · exact root_class_sizes.2
theorem bookList_eq (g : Fin 2) :
   bookList g=(List.finRange 8112).map (fun r=>rootWord g.val r.val):=by
 have hlen:=rootFullList_len_fin g
 have h8 : 8112 ≤ (if g.val=0 then 8126 else 8117):=by split <;> decide
 have hp:=pickSorted_eq ([] : List Nat) (if g.val=0 then 8126 else 8117) h8
   (rootFullList g.val) 0 0 (by simp [hlen]) (fun _=>Nat.zero_le _)
 unfold bookList
 rw [hp]
 simp only [Nat.sub_zero,Nat.zero_add]
 apply List.ext_getElem
 · simp
 · intro i h1 h2
   simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
   have hi : i < 8112:=by simpa using h1
   have hwd:=rootWord_eq_getD g.val ⟨i,hi⟩
   rw [hlen] at hwd
   exact hwd.symm
theorem bookList_length (g : Fin 2) : (bookList g).length=8112:=by
 rw [bookList_eq,List.length_map,List.length_finRange]
theorem bookList_mem_spec {g : Fin 2} {w : List Nat} (hw : w ∈ bookList g) :
    w.length=6∧w.sum=17 ∧ ∀ k < 6,w.getD k 0 ≤ 10:=by
  rw [bookList_eq,List.mem_map] at hw
  obtain ⟨r,_,rfl⟩:=hw
  obtain ⟨h1,h2,_,h4⟩:=rootWord_spec g.val r
  exact ⟨h1,h2,h4⟩
abbrev B : Nat:=16384
def powB : Nat→ Nat
 | 0=>1
 | 1=>16384
 | 2=>268435456
 | 3=>4398046511104
 | 4=>72057594037927936
 | 5=>0x400000000000000000
 | 6=>0x1000000000000000000000
 | 7=>0x4000000000000000000000000
 | 8=>0x10000000000000000000000000000
 | 9=>0x40000000000000000000000000000000
 | _=>0x100000000000000000000000000000000000
abbrev B11 : Nat:=0x400000000000000000000000000000000000000
abbrev ALL_ONES : Nat:=0x100040010004001000400100040010004001
abbrev PREF_MASK : Nat:=0x100040010004001000400100040010004000
def Pack (f : Nat→ Nat) : Nat :=
 f 0 * powB 0 + f 1 * powB 1 + f 2 * powB 2 + f 3 * powB 3 + f 4 * powB 4 +
 f 5 * powB 5 + f 6 * powB 6 + f 7 * powB 7 + f 8 * powB 8 + f 9 * powB 9 +
 f 10 * powB 10
def unpack (x d : Nat) : Nat:=(x / powB d) % B
def sumLeaf (x : Nat) : Nat:=(x * ALL_ONES / powB 10) % B
def prefixLeaf (x : Nat) : Nat:=(x * PREF_MASK) % B11
def suffixLeaf (x : Nat) : Nat:=sumLeaf x * ALL_ONES - prefixLeaf x
def sum11 (f : Nat→ Nat) : Nat :=
 f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
def pref11 (f : Nat→ Nat) : Nat→ Nat
 | 0=>0
 | 1=>f 0
 | 2=>f 0 + f 1
 | 3=>f 0 + f 1 + f 2
 | 4=>f 0 + f 1 + f 2 + f 3
 | 5=>f 0 + f 1 + f 2 + f 3 + f 4
 | 6=>f 0 + f 1 + f 2 + f 3 + f 4 + f 5
 | 7=>f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
 | 8=>f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
 | 9=>f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8
 | _=>f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9
def suff11 (f : Nat→ Nat) : Nat→ Nat
 | 0=>f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
 | 1=>f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
 | 2=>f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
 | 3=>f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
 | 4=>f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
 | 5=>f 5 + f 6 + f 7 + f 8 + f 9 + f 10
 | 6=>f 6 + f 7 + f 8 + f 9 + f 10
 | 7=>f 7 + f 8 + f 9 + f 10
 | 8=>f 8 + f 9 + f 10
 | 9=>f 9 + f 10
 | _=>f 10
theorem sum11_eq_range (f : Nat→ Nat) :
  sum11 f=((List.range 11).map f).sum:=by
 simp [sum11,List.range_succ,Nat.add_assoc]
theorem pref11_eq_sum (f : Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    pref11 f d=((List.range 11).map (fun j=>if j < d then f j else 0)).sum:=by
  have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [pref11,List.range_succ,Nat.add_assoc]
theorem suff11_eq_sum (f : Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    suff11 f d=((List.range 11).map (fun j=>if d ≤ j then f j else 0)).sum:=by
  have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [suff11,List.range_succ,Nat.add_assoc]
theorem pref11_le_sum11 (f : Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    pref11 f d ≤ sum11 f:=by
  have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [pref11,sum11]; omega)
theorem suff11_le_sum11 (f : Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    suff11 f d ≤ sum11 f:=by
  have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [suff11,sum11]; omega)
theorem pack_zero : Pack (fun _=>0)=0:=rfl
theorem pack_congr {f g : Nat→ Nat} (h : ∀ d ≤ 10,f d=g d) : Pack f=Pack g:=by
  dsimp only [Pack]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
      h 8 (by decide),h 9 (by decide),h 10 (by decide)]
theorem pack_add (f g : Nat→ Nat) :
  Pack f + Pack g=Pack (fun j=>f j + g j):=by
 simp only [Pack,powB]; omega
theorem pack_insert (f : Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    Pack f + powB d=Pack (fun j=>f j + if j=d then 1 else 0):=by
  have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Pack,powB]; simp; omega)
theorem pack_lt_B11 (f : Nat→ Nat) (hf : ∀ j ≤ 10,f j < B) : Pack f < B11:=by
 have h0:=hf 0 (by decide)
 have h1:=hf 1 (by decide)
 have h2:=hf 2 (by decide)
 have h3:=hf 3 (by decide)
 have h4:=hf 4 (by decide)
 have h5:=hf 5 (by decide)
 have h6:=hf 6 (by decide)
 have h7:=hf 7 (by decide)
 have h8:=hf 8 (by decide)
 have h9:=hf 9 (by decide)
 have h10:=hf 10 (by decide)
 simp only [Pack,powB,B,B11] at *; omega
theorem unpack_pack (f : Nat→ Nat) (hf : ∀ j ≤ 10,f j < B) {d : Nat} (hd : d ≤ 10) :
    unpack (Pack f) d=f d:=by
  have h0:=hf 0 (by decide)
  have h1:=hf 1 (by decide)
  have h2:=hf 2 (by decide)
  have h3:=hf 3 (by decide)
  have h4:=hf 4 (by decide)
  have h5:=hf 5 (by decide)
  have h6:=hf 6 (by decide)
  have h7:=hf 7 (by decide)
  have h8:=hf 8 (by decide)
  have h9:=hf 9 (by decide)
  have h10:=hf 10 (by decide)
  have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [unpack,Pack,powB,B] at *; omega)
theorem sumLeaf_pack (f : Nat→ Nat) (hs : sum11 f < B) :
   sumLeaf (Pack f)=sum11 f:=by
 let rem :=
   f 0 * powB 0 +
   (f 0 + f 1) * powB 1 +
   (f 0 + f 1 + f 2) * powB 2 +
   (f 0 + f 1 + f 2 + f 3) * powB 3 +
   (f 0 + f 1 + f 2 + f 3 + f 4) * powB 4 +
   (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) * powB 5 +
   (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6) * powB 6 +
   (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7) * powB 7 +
   (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) * powB 8 +
   (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9) * powB 9
 let q :=
   (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 0 +
   (f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 1 +
   (f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 2 +
   (f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 3 +
   (f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 4 +
   (f 6 + f 7 + f 8 + f 9 + f 10) * powB 5 +
   (f 7 + f 8 + f 9 + f 10) * powB 6 +
   (f 8 + f 9 + f 10) * powB 7 +
   (f 9 + f 10) * powB 8 +
   f 10 * powB 9
 have hrem : rem < powB 10:=by
   simp only [rem,sum11,powB,B] at *; omega
 have hdecomp : Pack f * ALL_ONES=rem + powB 10 * (sum11 f + B * q):=by
   simp only [rem,q,Pack,sum11,powB,ALL_ONES,B]; omega
 unfold sumLeaf
 rw [hdecomp, Nat.add_mul_div_left _ _ (by decide : 0 < powB 10),
     Nat.div_eq_of_lt hrem,Nat.zero_add,Nat.add_mul_mod_self_left,
     Nat.mod_eq_of_lt hs]
theorem prefixLeaf_pack (f : Nat→ Nat) (hs : sum11 f < B) :
   prefixLeaf (Pack f) = Pack (pref11 f) := by
 have hlow : Pack (pref11 f) < B11:=pack_lt_B11 (pref11 f) fun j hj =>
   Nat.lt_of_le_of_lt (pref11_le_sum11 f hj) hs
 let q :=
   (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 0 +
   (f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 1 +
   (f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 2 +
   (f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 3 +
   (f 5 + f 6 + f 7 + f 8 + f 9 + f 10) * powB 4 +
   (f 6 + f 7 + f 8 + f 9 + f 10) * powB 5 +
   (f 7 + f 8 + f 9 + f 10) * powB 6 +
   (f 8 + f 9 + f 10) * powB 7 +
   (f 9 + f 10) * powB 8 +
   f 10 * powB 9
 have hdecomp : Pack f * PREF_MASK=Pack (pref11 f) + B11 * q:=by
   simp only [q,Pack,pref11,powB,PREF_MASK,B11]
   omega
 unfold prefixLeaf
 rw [hdecomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlow]
theorem suffixLeaf_pack (f : Nat→ Nat) (hs : sum11 f < B) :
  suffixLeaf (Pack f)=Pack (suff11 f):=by
 unfold suffixLeaf
 rw [sumLeaf_pack f hs,prefixLeaf_pack f hs]
 simp only [sum11,Pack,pref11,suff11,powB,ALL_ONES]
 omega
structure Vec11 (α : Type) where
 v0 : α
 v1 : α
 v2 : α
 v3 : α
 v4 : α
 v5 : α
 v6 : α
 v7 : α
 v8 : α
 v9 : α
 v10 : α
namespace Vec11
def const {α : Type} (a : α) : Vec11 α :=
  ⟨a,a,a,a,a,a,a,a,a,a,a⟩
def get {α : Type} (t : Vec11 α) : Nat→ α
  | 0=>t.v0
  | 1=>t.v1
  | 2=>t.v2
  | 3=>t.v3
  | 4=>t.v4
  | 5=>t.v5
  | 6=>t.v6
  | 7=>t.v7
  | 8=>t.v8
  | 9=>t.v9
  | _=>t.v10
def modify {α : Type} (t : Vec11 α) (d : Nat) (f : α → α) : Vec11 α :=
  match d with
  | 0=>{ t with v0:=f t.v0 }
  | 1=>{ t with v1:=f t.v1 }
  | 2=>{ t with v2:=f t.v2 }
  | 3=>{ t with v3:=f t.v3 }
  | 4=>{ t with v4:=f t.v4 }
  | 5=>{ t with v5:=f t.v5 }
  | 6=>{ t with v6:=f t.v6 }
  | 7=>{ t with v7:=f t.v7 }
  | 8=>{ t with v8:=f t.v8 }
  | 9=>{ t with v9:=f t.v9 }
  | _=>{ t with v10:=f t.v10 }
theorem get_const {α : Type} (a : α) (d : Nat) : (const a).get d=a:=by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10=>rfl
theorem get_modify {α : Type} (t : Vec11 α) {d j : Nat} (hd : d ≤ 10) (hj : j ≤ 10) (f : α → α) :
    (t.modify d f).get j=if j=d then f (t.get j) else t.get j:=by
  have hc1 : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
      d=6∨d=7∨d=8∨d=9∨d=10:=by omega
  have hc2 : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 ∨
      j=6∨j=7∨j=8∨j=9∨j=10:=by omega
  rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
end Vec11
abbrev DTree : Nat→ Type
 | 0=>Nat
 | k + 1=>Option (Vec11 (DTree k))
def zeroTree : (k : Nat)→ DTree k
 | 0=>0
 | _ + 1=>none
def lookupTree : {k : Nat}→ DTree k→ List Nat→ Nat
  | 0,v,[d]=>unpack v d
  | 0,_,_=>0
  | _ + 1,none,_=>0
  | _ + 1,some cs,d :: ds=>lookupTree (cs.get d) ds
  | _ + 1,some _,[]=>0
def insertTree : {k : Nat}→ DTree k→ List Nat→ DTree k
  | 0,v,[d]=>v + powB d
  | 0,v,_=>v
  | k + 1,none,d :: ds =>
    some ((Vec11.const (zeroTree k)).modify d (fun t=>insertTree t ds))
  | _ + 1,none,[]=>none
  | _ + 1,some cs,d :: ds =>
    some (cs.modify d (fun t=>insertTree t ds))
  | _ + 1,some cs,[]=>some cs
def truncTree : (k : Nat)→ Nat→ DTree k→ DTree k
 | 0,_,t=>t
 | _ + 1,_,none=>none
 | k + 1,b,some cs =>
  let child (j : Nat):=if j ≤ b then truncTree k (b - j) (cs.get j) else zeroTree k
  some ⟨child 0,child 1,child 2,child 3,child 4,child 5,
     child 6,child 7,child 8,child 9,child 10⟩
def addTree : (k : Nat)→ Nat→ DTree k→ DTree k→ DTree k
 | 0,_,v1,v2=>v1 + v2
 | k + 1,b,none,t2=>truncTree (k + 1) b t2
 | k + 1,b,t1,none=>truncTree (k + 1) b t1
 | k + 1,b,some c1,some c2 =>
   let child (j : Nat) :=
     if j ≤ b then addTree k (b - j) (c1.get j) (c2.get j) else zeroTree k
   some ⟨child 0,child 1,child 2,child 3,child 4,child 5,
         child 6,child 7,child 8,child 9,child 10⟩
def suffixTree : (k : Nat)→ Nat→ DTree k→ DTree k
 | 0,_,v=>suffixLeaf v
 | _ + 1,_,none=>none
 | k + 1,b,some cs =>
   let z:=zeroTree k
   let step (j : Nat) (acc : DTree k) : DTree k :=
     if j ≤ b then addTree k (b - j) (suffixTree k (b - j) (cs.get j)) acc else z
   let s10:=step 10 z
   let s9:=step 9 s10
   let s8:=step 8 s9
   let s7:=step 7 s8
   let s6:=step 6 s7
   let s5:=step 5 s6
   let s4:=step 4 s5
   let s3:=step 3 s4
   let s2:=step 2 s3
   let s1:=step 1 s2
   let s0:=step 0 s1
   some ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10⟩
def ValidCoord (k : Nat) (u : List Nat) : Prop :=
 u.length=k + 1 ∧ ∀ x ∈ u,x ≤ 10
def box : Nat→ List (List Nat)
 | 0=>(List.range 11).map (fun d=>[d])
 | k + 1=>(List.range 11).flatMap (fun d=>(box k).map (fun ds=>d :: ds))
def boxSum (k : Nat) (f : List Nat→ Nat) : Nat :=
 ((box k).map f).sum
theorem validCoord_zero_iff (u : List Nat) :
   ValidCoord 0 u ↔ ∃ d,d ≤ 10∧u=[d]:=by
 constructor
 · rintro ⟨hlen,hb⟩
   cases u with
   | nil=>simp at hlen
   | cons d rest =>
     cases rest with
     | nil=>exact ⟨d,hb d List.mem_cons_self,rfl⟩
     | cons _ _=>simp at hlen
 · rintro ⟨d,hd,rfl⟩
   exact ⟨rfl,fun x hx=>by simp at hx; omega⟩
theorem validCoord_succ_iff (k : Nat) (u : List Nat) :
   ValidCoord (k + 1) u ↔ ∃ d ds,d ≤ 10∧ValidCoord k ds∧u=d :: ds:=by
 constructor
 · rintro ⟨hlen,hb⟩
   cases u with
   | nil=>simp at hlen
   | cons d ds =>
     refine ⟨d,ds,hb d List.mem_cons_self,?_,rfl⟩
     exact ⟨by simpa using hlen,fun x hx=>hb x (List.mem_cons_of_mem d hx)⟩
 · rintro ⟨d,ds,hd,⟨hlen,hb⟩,rfl⟩
   refine ⟨by simp [hlen],fun x hx => ?_⟩
   rcases List.mem_cons.mp hx with rfl | hmem
   · exact hd
   · exact hb x hmem
theorem mem_box_iff : ∀ (k : Nat) (u : List Nat),u ∈ box k ↔ ValidCoord k u
 | 0,u=>by
   rw [box,List.mem_map,validCoord_zero_iff]
   constructor
   · rintro ⟨d,hd,rfl⟩
     exact ⟨d,by rw [List.mem_range] at hd; omega,rfl⟩
   · rintro ⟨d,hd,rfl⟩
     exact ⟨d,List.mem_range.mpr (by omega),rfl⟩
 | k + 1,u=>by
   rw [box,List.mem_flatMap,validCoord_succ_iff]
   constructor
   · rintro ⟨d,hd,hu⟩
     rw [List.mem_map] at hu
     obtain ⟨ds,hds,rfl⟩:=hu
     exact ⟨d,ds,by rw [List.mem_range] at hd; omega,(mem_box_iff k ds).mp hds,rfl⟩
   · rintro ⟨d,ds,hd,hds,rfl⟩
     refine ⟨d,List.mem_range.mpr (by omega),?_⟩
     exact List.mem_map.mpr ⟨ds,(mem_box_iff k ds).mpr hds,rfl⟩
theorem list_sum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ((xs.flatMap g).map f).sum=(xs.map (fun x=>((g x).map f).sum)).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
theorem boxSum_zero (f : List Nat→ Nat) :
  boxSum 0 f=sum11 (fun d=>f [d]):=by
 rw [boxSum,box,List.map_map,sum11_eq_range]
 rfl
theorem boxSum_succ (k : Nat) (f : List Nat→ Nat) :
  boxSum (k + 1) f=((List.range 11).map (fun d=>boxSum k (fun ds=>f (d :: ds)))).sum:=by
 rw [boxSum,box,list_sum_flatMap]
 congr 1
 apply List.map_congr_left
 intro d _
 rw [boxSum,List.map_map]
 rfl
theorem boxSum_le_of_le (k : Nat) {f g : List Nat→ Nat}
    (h : ∀ u,ValidCoord k u→ f u ≤ g u) :
    boxSum k f ≤ boxSum k g:=by
  unfold boxSum
  have rec_le : ∀ (xs : List (List Nat)),(∀ u ∈ xs,f u ≤ g u)→
      (xs.map f).sum ≤ (xs.map g).sum:=by
    intro xs hxs
    induction xs with
    | nil=>exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (hxs x List.mem_cons_self)
        (ih fun y hy=>hxs y (List.mem_cons_of_mem x hy))
  exact rec_le (box k) fun u hu=>h u ((mem_box_iff k u).mp hu)
theorem boxSum_congr (k : Nat) {f g : List Nat→ Nat}
    (h : ∀ u,ValidCoord k u→ f u=g u) :
    boxSum k f=boxSum k g :=
  Nat.le_antisymm (boxSum_le_of_le k fun u hu=>Nat.le_of_eq (h u hu))
    (boxSum_le_of_le k fun u hu=>Nat.le_of_eq (h u hu).symm)
theorem boxSum_add (k : Nat) (f g : List Nat→ Nat) :
  boxSum k (fun u=>f u + g u)=boxSum k f + boxSum k g:=by
 unfold boxSum
 have rec_add : ∀ (xs : List (List Nat)),
   (xs.map (fun u=>f u + g u)).sum=(xs.map f).sum + (xs.map g).sum:=by
  intro xs
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
   simp only [List.map_cons,List.sum_cons,ih]; omega
 exact rec_add (box k)
theorem boxSum_slice_le (k : Nat) (f : List Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    boxSum k (fun ds=>f (d :: ds)) ≤ boxSum (k + 1) f:=by
  rw [boxSum_succ]
  have hmem : d ∈ List.range 11:=List.mem_range.mpr (by omega)
  have hle : ∀ (xs : List Nat) (a : Nat),a ∈ xs→
      boxSum k (fun ds=>f (a :: ds)) ≤
        (xs.map (fun j=>boxSum k (fun ds=>f (j :: ds)))).sum:=by
    intro xs a ha
    induction xs with
    | nil=>cases ha
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hrest
      · omega
      · have:=ih hrest; omega
  exact hle (List.range 11) d hmem
theorem boxSum_filter_eq (k : Nat) (ws : List (List Nat)) (hws : ∀ w ∈ ws,ValidCoord k w)
   (P : List Nat→ Bool) :
   boxSum k (fun u=>if P u then (ws.filter (fun w=>w == u)).length else 0) =
     (ws.filter P).length:=by
 induction ws with
 | nil =>
   have h0 : ∀ (xs : List (List Nat)),(xs.map (fun _=>(0 : Nat))).sum=0:=by
     intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
   unfold boxSum
   simpa using h0 (box k)
 | cons w ws ih =>
   have hw : ValidCoord k w:=hws w List.mem_cons_self
   have hrest : ∀ x ∈ ws,ValidCoord k x:=fun x hx=>hws x (List.mem_cons_of_mem w hx)
   have hstep : ∀ u,ValidCoord k u→
       (if P u then ((w :: ws).filter (fun x=>x == u)).length else 0) =
       (if P u then (ws.filter (fun x=>x == u)).length else 0) +
       (if P u∧w=u then 1 else 0):=by
     intro u _
     simp only [List.filter_cons]
     by_cases hp : P u=true <;> by_cases heq : w=u <;> simp [hp,heq]
   rw [boxSum_congr k hstep,boxSum_add,ih hrest]
   have hunit : boxSum k (fun u=>if P u∧w=u then 1 else 0)=if P w then 1 else 0:=by
     have hnd : (box k).Nodup:=by
       have nodup_map : ∀ {α β : Type} {f : α → β} {xs : List α},
           (∀ a b,f a=f b→ a=b)→ xs.Nodup→ (xs.map f).Nodup:=by
         intro α β f xs hinj hxs
         induction xs with
         | nil=>exact List.nodup_nil
         | cons a xs ih =>
           obtain ⟨hanot,hndxs⟩:=List.nodup_cons.mp hxs
           refine List.nodup_cons.mpr ⟨?_,ih hndxs⟩
           intro hmem
           rw [List.mem_map] at hmem
           obtain ⟨b,hb,hab⟩:=hmem
           exact hanot (hinj b a hab ▸ hb)
       have nodup_append : ∀ {α : Type} {xs ys : List α},
           xs.Nodup→ ys.Nodup→ (∀ a ∈ xs,a ∉ ys)→ (xs ++ ys).Nodup:=by
         intro α xs ys hxs hys hdisj
         induction xs with
         | nil=>simpa using hys
         | cons a xs ih =>
           obtain ⟨hanot,hndxs⟩:=List.nodup_cons.mp hxs
           refine List.nodup_cons.mpr ⟨?_,ih hndxs (fun b hb=>hdisj b (List.mem_cons_of_mem a hb))⟩
           intro hmem
           rcases List.mem_append.mp hmem with h1 | h2
           · exact hanot h1
           · exact hdisj a List.mem_cons_self h2
       have aux : ∀ n,(box n).Nodup:=by
         intro n
         induction n with
         | zero =>
           exact nodup_map (fun a b h=>by simpa using h) (List.nodup_range (n:=11))
         | succ n ihn =>
           have hfm : ∀ (ds : List Nat),ds.Nodup→
               (ds.flatMap (fun d=>(box n).map (fun rest=>d :: rest))).Nodup:=by
             intro ds hds
             induction ds with
             | nil=>exact List.nodup_nil
             | cons d ds ihd =>
               obtain ⟨hdnot,hndds⟩:=List.nodup_cons.mp hds
               rw [List.flatMap_cons]
               refine nodup_append (nodup_map (fun a b h=>by simpa using h) ihn) (ihd hndds) ?_
               intro u hu1 hu2
               rw [List.mem_map] at hu1
               rw [List.mem_flatMap] at hu2
               obtain ⟨_,_,rfl⟩:=hu1
               obtain ⟨d',hd',hu2'⟩:=hu2
               rw [List.mem_map] at hu2'
               obtain ⟨_,_,heq⟩:=hu2'
               exact hdnot ((List.cons.inj heq).1 ▸ hd')
           exact hfm (List.range 11) (List.nodup_range (n:=11))
       exact aux k
     have hmem : w ∈ box k:=(mem_box_iff k w).mpr hw
     have hgen : ∀ (xs : List (List Nat)),xs.Nodup→
         (xs.map (fun u=>if P u∧w=u then 1 else 0)).sum =
           if w ∈ xs∧P w then 1 else 0:=by
       intro xs hnd'
       induction xs with
       | nil=>simp
       | cons x xs ihx =>
         obtain ⟨hxnot,hndxs⟩:=List.nodup_cons.mp hnd'
         simp only [List.map_cons,List.sum_cons,ihx hndxs]
         by_cases hxw : w=x
         · subst hxw
           simp [hxnot]
         · simp [hxw]
     rw [boxSum,hgen (box k) hnd]
     simp [hmem]
   rw [hunit,List.filter_cons]
   cases P w <;> simp <;> omega
def Sem : {k : Nat}→ DTree k→ (List Nat→ Nat)→ Prop
  | 0,v,f =>
    (∀ d ≤ 10,f [d] < B)∧v=Pack (fun d=>f [d])
  | k + 1,none,f =>
    ∀ d ds,d ≤ 10→ ValidCoord k ds→ f (d :: ds)=0
  | _ + 1,some cs,f =>
    ∀ d ≤ 10,Sem (cs.get d) (fun ds=>f (d :: ds))
theorem sem_congr : ∀ {k : Nat} {t : DTree k} {f g : List Nat→ Nat},
    Sem t f→ (∀ u,ValidCoord k u→ f u=g u)→ Sem t g
  | 0,v,f,g,⟨hbd,hv⟩,hfg=>by
    refine ⟨fun d hd => ?_,?_⟩
    · rw [← hfg [d] ((validCoord_zero_iff _).mpr ⟨d,hd,rfl⟩)]
      exact hbd d hd
    · rw [hv]
      exact pack_congr fun d hd=>hfg [d] ((validCoord_zero_iff _).mpr ⟨d,hd,rfl⟩)
  | k + 1,none,f,g,h0,hfg=>by
    intro d ds hd hds
    rw [← hfg (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩)]
    exact h0 d ds hd hds
  | k + 1,some cs,f,g,hnode,hfg=>by
    intro d hd
    exact sem_congr (hnode d hd) fun ds hds =>
      hfg (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩)
theorem sem_zero : ∀ (k : Nat),Sem (zeroTree k) (fun _=>0)
 | 0=>⟨fun _ _=>Nat.zero_lt_succ _,rfl⟩
 | _ + 1=>fun _ _ _ _=>rfl
theorem sem_insert : ∀ {k : Nat} {t : DTree k} {f : List Nat→ Nat} {u : List Nat},
    Sem t f→ ValidCoord k u→ f u + 1 < B→
    Sem (insertTree t u) (fun x=>f x + if x=u then 1 else 0)
  | 0,v,f,u,⟨hbd,hv⟩,hu,hlt=>by
    obtain ⟨d,hd,rfl⟩:=(validCoord_zero_iff u).mp hu
    dsimp only [insertTree,Sem]
    refine ⟨fun j hj => ?_,?_⟩
    · by_cases hjd : j=d
      · subst hjd; simpa using hlt
      · simp [hjd,hbd j hj]
    · rw [hv,pack_insert (fun j=>f [j]) hd]
      exact pack_congr fun j _=>by simp
  | k + 1,none,f,u,h0,hu,hlt=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    dsimp only [insertTree,Sem]
    intro j hj
    rw [Vec11.get_modify _ hd hj,Vec11.get_const]
    by_cases hjd : j=d
    · subst hjd
      rw [if_pos rfl]
      have hbase : Sem (zeroTree k) (fun rest=>f (j :: rest)) :=
        sem_congr (sem_zero k) fun rest hrest=>(h0 j rest hj hrest).symm
      have hstep:=sem_insert hbase hds hlt
      exact sem_congr hstep fun rest _=>by simp
    · rw [if_neg hjd]
      exact sem_congr (sem_zero k) fun rest hrest=>by
        simp [hjd,h0 j rest hj hrest]
  | k + 1,some cs,f,u,hnode,hu,hlt=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    dsimp only [insertTree,Sem]
    intro j hj
    rw [Vec11.get_modify _ hd hj]
    by_cases hjd : j=d
    · subst hjd
      rw [if_pos rfl]
      have hstep:=sem_insert (hnode j hj) hds hlt
      exact sem_congr hstep fun rest _=>by simp
    · rw [if_neg hjd]
      exact sem_congr (hnode j hj) fun rest _=>by simp [hjd]
def buildHist (k : Nat) (ws : List (List Nat)) : DTree k :=
 ws.foldl (fun t w=>insertTree t w) (zeroTree k)
theorem sem_foldl_insert (k : Nat) (ws : List (List Nat))
   (hws : ∀ w ∈ ws,ValidCoord k w) :
   ∀ (t : DTree k) (f : List Nat→ Nat),
     Sem t f→ (∀ u,ValidCoord k u→ f u + ws.length < B)→
     Sem (ws.foldl (fun acc w=>insertTree acc w) t)
       (fun u=>f u + (ws.filter (fun w=>w == u)).length):=by
 induction ws with
 | nil =>
   intro t f ht _
   exact sem_congr ht fun u _=>by simp
 | cons w ws ih =>
   intro t f ht hlt
   have hw : ValidCoord k w:=hws w List.mem_cons_self
   have hrest : ∀ x ∈ ws,ValidCoord k x:=fun x hx=>hws x (List.mem_cons_of_mem w hx)
   have hltw : f w + 1 < B:=by
     have:=hlt w hw
     simp only [List.length_cons] at this
     omega
   have ht1:=sem_insert ht hw hltw
   have hlt1 : ∀ u,ValidCoord k u→ (f u + if u=w then 1 else 0) + ws.length < B:=by
     intro u hu
     have:=hlt u hu
     simp only [List.length_cons] at this
     split <;> omega
   have hrec:=ih hrest (insertTree t w) _ ht1 hlt1
   simp only [List.foldl_cons]
   refine sem_congr hrec fun u _ => ?_
   simp only [List.filter_cons]
   by_cases heq : w=u
   · subst heq; simp; omega
   · have hne : u ≠ w:=fun e=>heq e.symm
     simp [heq,hne]
theorem sem_buildHist (k : Nat) (ws : List (List Nat))
  (hws : ∀ w ∈ ws,ValidCoord k w) (hlen : ws.length < B) :
  Sem (buildHist k ws) (fun u=>(ws.filter (fun w=>w == u)).length):=by
 have h:=sem_foldl_insert k ws hws (zeroTree k) (fun _=>0) (sem_zero k)
  (fun _ _=>by simpa using hlen)
 exact sem_congr h fun u _=>by simp
def allLt : List Nat→ List Nat→ Bool
 | [],[]=>true
 | a :: as,b :: bs=>decide (a < b) && allLt as bs
 | _,_=>false
def allLe : List Nat→ List Nat→ Bool
 | [],[]=>true
 | a :: as,b :: bs=>decide (a ≤ b) && allLe as bs
 | _,_=>false
def prefSum (k : Nat) (f : List Nat→ Nat) (u : List Nat) : Nat :=
 boxSum k (fun v=>if allLt v u then f v else 0)
def suffSum (k : Nat) (f : List Nat→ Nat) (u : List Nat) : Nat :=
 boxSum k (fun v=>if allLe u v then f v else 0)
theorem prefSum_zero (f : List Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    prefSum 0 f [d]=pref11 (fun j=>f [j]) d:=by
  rw [prefSum,boxSum_zero,sum11_eq_range,pref11_eq_sum _ hd]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [allLt]
theorem suffSum_zero (f : List Nat→ Nat) {d : Nat} (hd : d ≤ 10) :
    suffSum 0 f [d]=suff11 (fun j=>f [j]) d:=by
  rw [suffSum,boxSum_zero,sum11_eq_range,suff11_eq_sum _ hd]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [allLe]
theorem prefSum_succ (k : Nat) (f : List Nat→ Nat) (d : Nat) (ds : List Nat) :
   prefSum (k + 1) f (d :: ds) =
     ((List.range 11).map (fun j =>
       if j < d then prefSum k (fun rest=>f (j :: rest)) ds else 0)).sum:=by
 rw [prefSum,boxSum_succ]
 congr 1
 apply List.map_congr_left
 intro j _
 by_cases hjd : j < d
 · rw [if_pos hjd]
   unfold prefSum
   apply boxSum_congr
   intro rest _
   simp [allLt,hjd]
 · rw [if_neg hjd]
   have h0 : boxSum k (fun _=>0)=0:=by
     unfold boxSum
     have aux : ∀ xs : List (List Nat),(xs.map (fun _=>(0 : Nat))).sum=0:=by
       intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
     exact aux (box k)
   exact (boxSum_congr k fun rest _=>by simp [allLt,hjd]).trans h0
theorem suffSum_succ (k : Nat) (f : List Nat→ Nat) (d : Nat) (ds : List Nat) :
   suffSum (k + 1) f (d :: ds) =
     ((List.range 11).map (fun j =>
       if d ≤ j then suffSum k (fun rest=>f (j :: rest)) ds else 0)).sum:=by
 rw [suffSum,boxSum_succ]
 congr 1
 apply List.map_congr_left
 intro j _
 by_cases hjd : d ≤ j
 · rw [if_pos hjd]
   unfold suffSum
   apply boxSum_congr
   intro rest _
   simp [allLe,hjd]
 · rw [if_neg hjd]
   have h0 : boxSum k (fun _=>0)=0:=by
     unfold boxSum
     have aux : ∀ xs : List (List Nat),(xs.map (fun _=>(0 : Nat))).sum=0:=by
       intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
     exact aux (box k)
   exact (boxSum_congr k fun rest _=>by simp [allLe,hjd]).trans h0
theorem sum_le_of_allLe : ∀ {u v : List Nat},allLe u v=true→ u.sum ≤ v.sum
  | [],[],_=>Nat.le_refl 0
  | a :: as,b :: bs,h=>by
    simp only [allLe,Bool.and_eq_true,decide_eq_true_eq] at h
    have ih:=sum_le_of_allLe h.2
    simp only [List.sum_cons]
    omega
  | [],_ :: _,h=>by simp [allLe] at h
  | _ :: _,[],h=>by simp [allLe] at h
theorem suffSum_eq_zero_of_gt (k b : Nat) {f : List Nat→ Nat}
    (hb : ∀ v,ValidCoord k v→ b < v.sum→ f v=0)
    {u : List Nat} (hgt : b < u.sum) : suffSum k f u=0:=by
  unfold suffSum
  have h0 : boxSum k (fun _=>0)=0:=by
    unfold boxSum
    have aux : ∀ xs : List (List Nat),(xs.map (fun _=>(0 : Nat))).sum=0:=by
      intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
    exact aux (box k)
  exact (boxSum_congr k fun v hv=>by
    cases hle : allLe u v with
    | false=>rfl
    | true =>
      have hsum:=sum_le_of_allLe hle
      simp [hb v hv (by omega)]).trans h0
theorem lookup_of_sem : ∀ {k : Nat} {t : DTree k} {f : List Nat→ Nat},
    Sem t f→ ∀ u,ValidCoord k u→ lookupTree t u=f u
  | 0,v,f,⟨hbd,hv⟩,u,hu=>by
    obtain ⟨d,hd,rfl⟩:=(validCoord_zero_iff u).mp hu
    rw [lookupTree,hv,unpack_pack (fun j=>f [j]) hbd hd]
  | k + 1,none,f,h0,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    exact (h0 d ds hd hds).symm
  | k + 1,some cs,f,hnode,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    exact lookup_of_sem (hnode d hd) ds hds
def ZeroAbove (b k : Nat) (f : List Nat→ Nat) : Prop :=
 ∀ u,ValidCoord k u→ b < u.sum→ f u=0
theorem zeroAbove_mono {b₁ b₂ k : Nat} {f : List Nat→ Nat}
    (hb : b₁ ≤ b₂) (h : ZeroAbove b₁ k f) : ZeroAbove b₂ k f :=
  fun u hu hgt=>h u hu (by omega)
theorem zeroAbove_slice {b k d : Nat} {f : List Nat→ Nat} (hd : d ≤ 10)
    (h : ZeroAbove b (k + 1) f) : ZeroAbove (b - d) k (fun ds=>f (d :: ds)):=by
  intro ds hds hgt
  have hu : ValidCoord (k + 1) (d :: ds):=(validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩
  have hsum : b < (d :: ds).sum:=by simp only [List.sum_cons]; omega
  exact h (d :: ds) hu hsum
theorem zeroAbove_add {b k : Nat} {f₁ f₂ : List Nat→ Nat}
    (h1 : ZeroAbove b k f₁) (h2 : ZeroAbove b k f₂) :
    ZeroAbove b k (fun u=>f₁ u + f₂ u):=by
  intro u hu hgt
  dsimp only
  rw [h1 u hu hgt,h2 u hu hgt]
theorem sem_truncTree : ∀ (k b : Nat) {t : DTree k} {f : List Nat→ Nat},
    Sem t f→ ZeroAbove b k f→ Sem (truncTree k b t) f
  | 0,_,_,_,ht,_=>ht
  | _ + 1,_,none,_,ht,_=>ht
  | k + 1,b,some cs,f,hnode,hz=>by
    rw [truncTree]
    intro d hd
    have hget : (Vec11.mk
      (if 0 ≤ b then truncTree k (b - 0) (cs.get 0) else zeroTree k)
      (if 1 ≤ b then truncTree k (b - 1) (cs.get 1) else zeroTree k)
      (if 2 ≤ b then truncTree k (b - 2) (cs.get 2) else zeroTree k)
      (if 3 ≤ b then truncTree k (b - 3) (cs.get 3) else zeroTree k)
      (if 4 ≤ b then truncTree k (b - 4) (cs.get 4) else zeroTree k)
      (if 5 ≤ b then truncTree k (b - 5) (cs.get 5) else zeroTree k)
      (if 6 ≤ b then truncTree k (b - 6) (cs.get 6) else zeroTree k)
      (if 7 ≤ b then truncTree k (b - 7) (cs.get 7) else zeroTree k)
      (if 8 ≤ b then truncTree k (b - 8) (cs.get 8) else zeroTree k)
      (if 9 ≤ b then truncTree k (b - 9) (cs.get 9) else zeroTree k)
      (if 10 ≤ b then truncTree k (b - 10) (cs.get 10) else zeroTree k)).get d =
      if d ≤ b then truncTree k (b - d) (cs.get d) else zeroTree k:=by
      have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
          d=6∨d=7∨d=8∨d=9∨d=10:=by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rfl
    rw [hget]
    by_cases hdb : d ≤ b
    · rw [if_pos hdb]
      exact sem_truncTree k (b - d) (hnode d hd) (zeroAbove_slice hd hz)
    · rw [if_neg hdb]
      exact sem_congr (sem_zero k) fun ds hds =>
        (hz (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩)
          (by simp only [List.sum_cons]; omega)).symm
theorem sem_addTree : ∀ (k b : Nat) {t1 t2 : DTree k} {f1 f2 : List Nat→ Nat},
    Sem t1 f1→ Sem t2 f2→ ZeroAbove b k f1→ ZeroAbove b k f2→
    (∀ u,ValidCoord k u→ f1 u + f2 u < B)→
    Sem (addTree k b t1 t2) (fun u=>f1 u + f2 u)
  | 0,_,v1,v2,f1,f2,⟨_,hv1⟩,⟨_,hv2⟩,_,_,hlt=>by
    dsimp only [addTree,Sem]
    refine ⟨fun d hd=>hlt [d] ((validCoord_zero_iff _).mpr ⟨d,hd,rfl⟩),?_⟩
    rw [hv1,hv2,pack_add]
  | k + 1,b,none,t2,f1,f2,h0,ht2,_,hz2,_=>by
    dsimp only [addTree]
    refine sem_congr (sem_truncTree (k + 1) b ht2 hz2) fun u hu => ?_
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds,Nat.zero_add]
  | k + 1,b,some c1,none,f1,f2,ht1,h0,hz1,_,_=>by
    dsimp only [addTree]
    refine sem_congr (sem_truncTree (k + 1) b ht1 hz1) fun u hu => ?_
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds,Nat.add_zero]
  | k + 1,b,some c1,some c2,f1,f2,hn1,hn2,hz1,hz2,hlt=>by
    dsimp only [addTree,Sem]
    intro d hd
    have hget : (Vec11.mk
      (if 0 ≤ b then addTree k (b - 0) (c1.get 0) (c2.get 0) else zeroTree k)
      (if 1 ≤ b then addTree k (b - 1) (c1.get 1) (c2.get 1) else zeroTree k)
      (if 2 ≤ b then addTree k (b - 2) (c1.get 2) (c2.get 2) else zeroTree k)
      (if 3 ≤ b then addTree k (b - 3) (c1.get 3) (c2.get 3) else zeroTree k)
      (if 4 ≤ b then addTree k (b - 4) (c1.get 4) (c2.get 4) else zeroTree k)
      (if 5 ≤ b then addTree k (b - 5) (c1.get 5) (c2.get 5) else zeroTree k)
      (if 6 ≤ b then addTree k (b - 6) (c1.get 6) (c2.get 6) else zeroTree k)
      (if 7 ≤ b then addTree k (b - 7) (c1.get 7) (c2.get 7) else zeroTree k)
      (if 8 ≤ b then addTree k (b - 8) (c1.get 8) (c2.get 8) else zeroTree k)
      (if 9 ≤ b then addTree k (b - 9) (c1.get 9) (c2.get 9) else zeroTree k)
      (if 10 ≤ b then addTree k (b - 10) (c1.get 10) (c2.get 10) else zeroTree k)).get d =
      if d ≤ b then addTree k (b - d) (c1.get d) (c2.get d) else zeroTree k:=by
      have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
          d=6∨d=7∨d=8∨d=9∨d=10:=by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rfl
    rw [hget]
    by_cases hdb : d ≤ b
    · rw [if_pos hdb]
      exact sem_addTree k (b - d) (hn1 d hd) (hn2 d hd)
        (zeroAbove_slice hd hz1) (zeroAbove_slice hd hz2)
        (fun ds hds=>hlt (d :: ds) ((validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩))
    · rw [if_neg hdb]
      refine sem_congr (sem_zero k) fun ds hds => ?_
      have hu : ValidCoord (k + 1) (d :: ds):=(validCoord_succ_iff k _).mpr ⟨d,ds,hd,hds,rfl⟩
      have hgt : b < (d :: ds).sum:=by simp only [List.sum_cons]; omega
      rw [hz1 (d :: ds) hu hgt,hz2 (d :: ds) hu hgt]
theorem suffSum_le_boxSum (k : Nat) (f : List Nat→ Nat) (u : List Nat) :
  suffSum k f u ≤ boxSum k f :=
 boxSum_le_of_le k fun v _=>by cases allLe u v <;> simp
theorem zeroAbove_suffSum (k b : Nat) {f : List Nat→ Nat} (hz : ZeroAbove b k f) :
    ZeroAbove b k (suffSum k f) :=
  fun _ _ hgt=>suffSum_eq_zero_of_gt k b hz hgt
theorem sem_suffixTree : ∀ (k b : Nat) {t : DTree k} {f : List Nat→ Nat},
    Sem t f→ ZeroAbove b k f→ boxSum k f < B→
    Sem (suffixTree k b t) (suffSum k f)
  | 0,_,v,f,⟨_,hv⟩,_,hmass=>by
    rw [boxSum_zero] at hmass
    rw [suffixTree]
    refine ⟨fun d hd => ?_,?_⟩
    · rw [suffSum_zero f hd]
      exact Nat.lt_of_le_of_lt (suff11_le_sum11 _ hd) hmass
    · rw [hv,suffixLeaf_pack (fun d=>f [d]) hmass]
      exact pack_congr fun d hd=>(suffSum_zero f hd).symm
  | k + 1,_,none,f,h0,_,_=>by
    dsimp only [suffixTree,Sem]
    intro d ds hd hds
    rw [suffSum_succ]
    have hzero : ∀ j ∈ List.range 11,
        (if d ≤ j then suffSum k (fun rest=>f (j :: rest)) ds else 0)=0:=by
      intro j hj
      rw [List.mem_range] at hj
      split
      · unfold suffSum
        have hbox0 : boxSum k (fun _=>0)=0:=by
          unfold boxSum
          have aux : ∀ xs : List (List Nat),(xs.map (fun _=>(0 : Nat))).sum=0:=by
            intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
          exact aux (box k)
        exact (boxSum_congr k fun rest hrest=>by simp [h0 j rest (by omega) hrest]).trans hbox0
      · rfl
    have aux : ∀ xs : List Nat,
        (∀ j ∈ xs,(if d ≤ j then suffSum k (fun rest=>f (j :: rest)) ds else 0)=0)→
        (xs.map (fun j=>if d ≤ j then suffSum k (fun rest=>f (j :: rest)) ds else 0)).sum=0:=by
      intro xs hxs
      induction xs with
      | nil=>rfl
      | cons x xs ih =>
        simp [hxs x List.mem_cons_self,ih fun y hy=>hxs y (List.mem_cons_of_mem x hy)]
    exact aux (List.range 11) hzero
  | k + 1,b,some cs,f,hnode,hz,hmass=>by
    let M (j : Nat):=boxSum k (fun ds=>f (j :: ds))
    have hMsum : M 0 + M 1 + M 2 + M 3 + M 4 + M 5 + M 6 + M 7 + M 8 + M 9 + M 10 =
        boxSum (k + 1) f:=by
      rw [boxSum_succ]
      simp [M,List.range_succ,Nat.add_assoc]
    have hMle : ∀ j ≤ 10,M j ≤ boxSum (k + 1) f:=fun j hj=>boxSum_slice_le k f hj
    let g (j : Nat) (ds : List Nat):=suffSum k (fun rest=>f (j :: rest)) ds
    have hg_zero_above : ∀ j ≤ 10,ZeroAbove (b - j) k (g j):=fun j hj =>
      zeroAbove_suffSum k (b - j) (zeroAbove_slice hj hz)
    have hg_zero_gt : ∀ j ≤ 10,b < j→ ∀ ds,ValidCoord k ds→ g j ds=0:=by
      intro j hj hgt ds _
      unfold g suffSum
      have hbox0 : boxSum k (fun _=>0)=0:=by
        unfold boxSum
        have aux : ∀ xs : List (List Nat),(xs.map (fun _=>(0 : Nat))).sum=0:=by
          intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
        exact aux (box k)
      refine (boxSum_congr k fun rest hrest => ?_).trans hbox0
      have hz0 : f (j :: rest)=0 :=
        hz (j :: rest) ((validCoord_succ_iff k _).mpr ⟨j,rest,hj,hrest,rfl⟩)
          (by simp only [List.sum_cons]; omega)
      simp [hz0]
    let z:=zeroTree k
    let step (j : Nat) (acc : DTree k) : DTree k :=
      if j ≤ b then addTree k (b - j) (suffixTree k (b - j) (cs.get j)) acc else z
    let s10:=step 10 z
    let s9:=step 9 s10
    let s8:=step 8 s9
    let s7:=step 7 s8
    let s6:=step 6 s7
    let s5:=step 5 s6
    let s4:=step 4 s5
    let s3:=step 3 s4
    let s2:=step 2 s3
    let s1:=step 1 s2
    let s0:=step 0 s1
    have hstep : ∀ (j m : Nat) (acc : DTree k) (fa : List Nat→ Nat),
        j ≤ 10→
        M j + m ≤ boxSum (k + 1) f→
        Sem acc fa→
        ZeroAbove (b - (j + 1)) k fa→
        (∀ ds,ValidCoord k ds→ fa ds ≤ m)→
        (b < j→ ∀ ds,ValidCoord k ds→ fa ds=0)→
        Sem (step j acc) (fun ds=>g j ds + fa ds) ∧
        ZeroAbove (b - j) k (fun ds=>g j ds + fa ds) ∧
        (∀ ds,ValidCoord k ds→ g j ds + fa ds ≤ M j + m) ∧
        (b < j→ ∀ ds,ValidCoord k ds→ g j ds + fa ds=0):=by
      intro j m acc fa hj hMm hacc hza hfa hfaz
      have hza' : ZeroAbove (b - j) k fa := zeroAbove_mono (by omega) hza
      have hgz:=hg_zero_above j hj
      have hga : ZeroAbove (b - j) k (fun ds=>g j ds + fa ds):=zeroAbove_add hgz hza'
      have hbd : ∀ ds,ValidCoord k ds→ g j ds + fa ds ≤ M j + m:=fun ds hds =>
        Nat.add_le_add (suffSum_le_boxSum k (fun rest=>f (j :: rest)) ds) (hfa ds hds)
      have hzgt : b < j→ ∀ ds,ValidCoord k ds→ g j ds + fa ds=0:=by
        intro hgt ds hds
        rw [hg_zero_gt j hj hgt ds hds,hfaz hgt ds hds]
      refine ⟨?_,hga,hbd,hzgt⟩
      dsimp only [step]
      by_cases hjb : j ≤ b
      · rw [if_pos hjb]
        have hMj : M j < B:=Nat.lt_of_le_of_lt (hMle j hj) hmass
        have hsub:=sem_suffixTree k (b - j) (hnode j hj) (zeroAbove_slice hj hz) hMj
        exact sem_addTree k (b - j) hsub hacc hgz hza' (fun ds hds => by
          have:=hbd ds hds; omega)
      · rw [if_neg hjb]
        exact sem_congr (sem_zero k) fun ds hds=>(hzgt (by omega) ds hds).symm
    have hbase : Sem z (fun _=>0)∧ZeroAbove (b - 11) k (fun _=>0) ∧
        (∀ ds,ValidCoord k ds→ (0 : Nat) ≤ 0) ∧
        (b < 10→ ∀ ds,ValidCoord k ds→ (0 : Nat)=0) :=
      ⟨sem_zero k,fun _ _ _=>rfl,fun _ _=>Nat.le_refl 0,fun _ _ _=>rfl⟩
    have hs10 := hstep 10 0 z (fun _ => 0) (by decide) (by omega)
      hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2
    have hs9 := hstep 9 (M 10 + 0) s10 _ (by decide) (by omega)
      hs10.1 hs10.2.1 hs10.2.2.1 (fun hgt=>hs10.2.2.2 (by omega))
    have hs8 := hstep 8 _ s9 _ (by decide) (by omega)
      hs9.1 hs9.2.1 hs9.2.2.1 (fun hgt=>hs9.2.2.2 (by omega))
    have hs7 := hstep 7 _ s8 _ (by decide) (by omega)
      hs8.1 hs8.2.1 hs8.2.2.1 (fun hgt=>hs8.2.2.2 (by omega))
    have hs6 := hstep 6 _ s7 _ (by decide) (by omega)
      hs7.1 hs7.2.1 hs7.2.2.1 (fun hgt=>hs7.2.2.2 (by omega))
    have hs5 := hstep 5 _ s6 _ (by decide) (by omega)
      hs6.1 hs6.2.1 hs6.2.2.1 (fun hgt=>hs6.2.2.2 (by omega))
    have hs4 := hstep 4 _ s5 _ (by decide) (by omega)
      hs5.1 hs5.2.1 hs5.2.2.1 (fun hgt=>hs5.2.2.2 (by omega))
    have hs3 := hstep 3 _ s4 _ (by decide) (by omega)
      hs4.1 hs4.2.1 hs4.2.2.1 (fun hgt=>hs4.2.2.2 (by omega))
    have hs2 := hstep 2 _ s3 _ (by decide) (by omega)
      hs3.1 hs3.2.1 hs3.2.2.1 (fun hgt=>hs3.2.2.2 (by omega))
    have hs1 := hstep 1 _ s2 _ (by decide) (by omega)
      hs2.1 hs2.2.1 hs2.2.2.1 (fun hgt=>hs2.2.2.2 (by omega))
    have hs0 := hstep 0 _ s1 _ (by decide) (by omega)
      hs1.1 hs1.2.1 hs1.2.2.1 (fun hgt=>hs1.2.2.2 (by omega))
    dsimp only [suffixTree,Sem]
    intro d hd
    have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
        d=6∨d=7∨d=8∨d=9∨d=10:=by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sem_congr hs0.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs1.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs2.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs3.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs4.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs5.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs6.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs7.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs8.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs9.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
    · exact sem_congr hs10.1 fun ds _=>by rw [suffSum_succ]; simp [g,List.range_succ]
def proj (idxs : List Nat) (w : List Nat) : List Nat :=
 idxs.map (fun i=>w.getD i 0)
theorem validCoord_proj (k : Nat) (idxs w : List Nat)
  (hlen : idxs.length=k + 1) (hidx : ∀ i ∈ idxs,i < 6)
  (hwbd : ∀ i < 6,w.getD i 0 ≤ 10) :
  ValidCoord k (proj idxs w):=by
 refine ⟨by simp [proj,hlen],fun x hx => ?_⟩
 rw [proj,List.mem_map] at hx
 obtain ⟨i,hi,rfl⟩:=hx
 exact hwbd i (hidx i hi)
theorem sum_proj_le_sum (idxs w : List Nat) (hnd : idxs.Nodup) (hidx : ∀ i ∈ idxs,i < w.length) :
   (proj idxs w).sum ≤ w.sum:=by
 have hgen : ∀ (js : List Nat),js.Nodup→ (∀ j ∈ js,j < w.length)→
     (js.map (fun j=>w.getD j 0)).sum ≤
       ((List.range w.length).map (fun j=>w.getD j 0)).sum:=by
   intro js hjs hjlt
   have aux : ∀ (us : List Nat),us.Nodup→ (∀ j ∈ js,j ∈ us)→
       (js.map (fun j=>w.getD j 0)).sum ≤ (us.map (fun j=>w.getD j 0)).sum:=by
     intro us hus hsub
     induction js generalizing us with
     | nil=>exact Nat.zero_le _
     | cons a js ih =>
       obtain ⟨hanot,hndjs⟩:=List.nodup_cons.mp hjs
       have ha_mem : a ∈ us:=hsub a List.mem_cons_self
       have herase_nd : (us.erase a).Nodup:=hus.erase a
       have hsub' : ∀ j ∈ js, j ∈ us.erase a := by
         intro j hj
         have hne : j ≠ a:=fun e=>hanot (e ▸ hj)
         exact (List.mem_erase_of_ne hne).mpr (hsub j (List.mem_cons_of_mem a hj))
       have hrec:=ih hndjs (fun j hj=>hjlt j (List.mem_cons_of_mem a hj))
         (us.erase a) herase_nd hsub'
       have hsum_erase : ∀ (xs : List Nat),a ∈ xs→
           w.getD a 0 + ((xs.erase a).map (fun j=>w.getD j 0)).sum =
             (xs.map (fun j=>w.getD j 0)).sum:=by
         intro xs hax
         induction xs with
         | nil=>cases hax
         | cons x xs ihx =>
           by_cases hxa : x=a
           · subst hxa
             simp [List.erase_cons_head]
           · have hax' : a ∈ xs := by
               rcases List.mem_cons.mp hax with rfl | h'
               · exact False.elim (hxa rfl)
               · exact h'
             have hb : (x == a)=false:=beq_false_of_ne hxa
             simp only [List.erase_cons,hb,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
             have:=ihx hax'
             omega
       simp only [List.map_cons,List.sum_cons]
       have heq:=hsum_erase us ha_mem
       omega
   exact aux (List.range w.length) (List.nodup_range) fun j hj=>List.mem_range.mpr (hjlt j hj)
 have hfull : ((List.range w.length).map (fun j=>w.getD j 0)).sum=w.sum:=by
   have hmap : (List.range w.length).map (fun j=>w.getD j 0)=w:=by
     apply List.ext_getElem
     · simp
     · intro i hi1 hi2
       simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi2]
   rw [hmap]
 rw [← hfull]
 exact hgen idxs hnd hidx
theorem allLt_proj_iff (idxs w₁ w₂ : List Nat) :
  allLt (proj idxs w₁) (proj idxs w₂)=true ↔ ∀ i ∈ idxs,w₁.getD i 0 < w₂.getD i 0:=by
 induction idxs with
 | nil=>simp [proj,allLt]
 | cons a rest ih =>
  simp only [proj,allLt,List.map_cons,Bool.and_eq_true,decide_eq_true_eq,
   List.mem_cons,forall_eq_or_imp]
  exact and_congr_right fun _=>ih
theorem foldl_add_eq {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x=>acc + f x) init=init + (xs.map f).sum:=by
  induction xs generalizing init with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]
    omega
end A156.GuardedRoots
end

