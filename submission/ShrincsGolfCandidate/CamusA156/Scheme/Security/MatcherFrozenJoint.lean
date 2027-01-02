-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopMgfFreshFail
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TiltTreeShort
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SupplyCursor
import ShrincsGolfCandidate.CamusA156.Scheme.Security.VirtualMatcher
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TiltLower
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TiltUpper
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopSepCost
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenTrust
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid
open A156.Frozen (Ctx CoreJob Tr VT St Half eval nextM fillM eval_bind eval_pure agree)
open A156.Virtual (Ask Represents shape orcT residue agree_eq)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon lt_tauH disc_prefix mem_disc Goodn lzy eqr vls)
open A156.Frozen (startCursor advance searchM)
variable (h : World) (c : Framed)
theorem wf_real : ∀ {t : Tr},(shape t).WF→ WFt t
  | .tip _,_=>trivial
  | .join _ _ l r,hw =>
      ⟨hw.1,by rw [← Virtual.cap]; exact hw.2.1,
        by rw [← Virtual.cap l,← Virtual.cap r]; exact hw.2.2.1,
        wf_real hw.2.2.2.1,wf_real hw.2.2.2.2⟩
theorem E_eq : ∀ (t : Tr) (k i : Nat),E h c t k i=vls (project 120) residue (shape t) (orcT h c.base c.ask t k i)
 | .tip r,k,i=>by
  rw [E,← List.map_coe_finRange_eq_range,List.map_map]; rfl
 | .join b n l r,k,i=>by
  rw [E,E_eq l,E_eq r,dl,agree_eq]; rfl
theorem Gd_iff : ∀ (t : Tr) (k i : Nat),Gd h c t k i ↔ Goodn (project 120) residue (shape t) (orcT h c.base c.ask t k i).1
 | .tip _,_,_=>Iff.rfl
 | .join b n l r,k,i=>by
  rw [Gd,D,Gd_iff l,Gd_iff r,E_eq h c l,E_eq h c r,agree_eq]; rfl
theorem sz_Lz : ∀ {t : Tr} {k i m : Nat} {s : St},Inv h c t k i m s→ (Lz h c t k i m).sz=m + lzy (project 120) residue (shape t) m (orcT h c.base c.ask t k i).1
  | .tip _,_,_,m,.tip _,_=>List.length_range
  | .join b n l r,k,i,m,.join ..,e=>by
    obtain ⟨_,e2,_,_,e⟩:=e
    have ht : ta h c b l r k i m=tauH (eqr (residue b)) (vls (project 120) residue (shape l) (orcT h c.base c.ask l (k - 1) (2 * i)))
        (vls (project 120) residue (shape r) (orcT h c.base c.ask r (k - 1) (2 * i + 1))) m:=by rw [ta,E_eq h c l,E_eq h c r,agree_eq]
    have hz : lzy (project 120) residue (shape (.join b n l r)) m (orcT h c.base c.ask (.join b n l r) k i).1=ta h c b l r k i m +
        lzy (project 120) residue (shape l) ((ta h c b l r k i m + 1) / 2) (orcT h c.base c.ask l (k - 1) (2 * i)).1 +
        lzy (project 120) residue (shape r) (ta h c b l r k i m / 2) (orcT h c.base c.ask r (k - 1) (2 * i + 1)).1:=by rw [ht]; rfl
    have a1:=sz_Lz e.l
    have a2:=sz_Lz e.r
    rw [hz,Lz,Lt.sz,a1,a2,List.length_take,min_eq_left e2]
    omega
  | .tip _,_,_,_,.join ..,e=>e.elim
  | .join ..,_,_,_,.tip _,e=>e.elim
def firstFill (b : Nat) (tl tr : Tr) (k : Nat) :=
 fillM b (nextM c.base tl (k-1) 0) (nextM c.base tr (k-1) 1) (tl.cap+tr.cap)
  ⟨St.init tl,St.init tr,[],[],[]⟩
theorem hit (b n : Nat) (tl tr : Tr) (k : Nat)
   (wf : (shape (.join b n tl tr)).WF)
   (hg : Goodn (project 120) residue (shape (.join b n tl tr))
      (orcT h c.base c.ask (.join b n tl tr) k 0).1) :
   (eval h (firstFill c b tl tr k)).2.q ≠ [] ∧
   (asked h (firstFill c b tl tr k)).length =
     lzy (project 120) residue (shape (.join b n tl tr)) 1
       (orcT h c.base c.ask (.join b n tl tr) k 0).1:=by
 have hw:=wf_real wf
 have g:=(Gd_iff h c (.join b n tl tr) k 0).2 hg
 unfold firstFill
 have i0:=inv_init h c (.join b n tl tr) k 0
 have e0 : ta h c b tl tr k 0 0=0:=tauH_eq _ _ _ (Nat.zero_le _) (fun _ h=>absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
 obtain ⟨_,_,_,_,i0⟩:=i0
 rw [e0] at i0
 obtain ⟨p1,p2⟩:=fill_spec h c (b:=b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) 0 (tl.cap + tr.cap)
   ⟨St.init tl,St.init tr,[],[],[]⟩ 0 i0 (fun _ h=>absurd h (Nat.not_lt_zero _)) (Nat.le_add_right _ _)
 have l0 : ∀ t k i,(lt (St.init t)).qs c k i=[]:=by
   intro t
   induction t with
   | tip r=>exact fun _ _=>rfl
   | join b n l r hl hr=>intro k i; simp [St.init,lt,Lt.qs,hl,hr]
 rw [l0,l0] at p1
 simp only [Nat.mul_zero,Nat.zero_add,List.append_nil] at p1 p2
 generalize eval h (fillM b (nextM c.base tl (k - 1) 0) (nextM c.base tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩)=y at p1 p2 ⊢
 obtain ⟨ok,⟨l',r',xs',ys',q'⟩⟩:=y
 rcases p2 with ⟨o1,o2,s,f1,f2⟩ | ⟨o1,o2,f1,f2,f3⟩
 · dsimp only at o1 o2 f1 p1 ⊢
   obtain ⟨t1,t2,t3⟩:=fl_ta h c (i:=0) f1 o2 f2
   simp only [Nat.zero_add] at t3
   obtain ⟨p,q',rfl⟩:=List.exists_cons_of_ne_nil o2
   refine ⟨by simp,?_⟩
   have a1 : lt l' = _ := Inv.lt h c f1.l
   have a2 : lt r' = _ := Inv.lt h c f1.r
   have i1:=f1.l
   have i2:=f1.r
   have ht : ta h c b tl tr k 0 1=tauH (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c.base c.ask tl (k - 1) (2 * 0)))
       (vls (project 120) residue (shape tr) (orcT h c.base c.ask tr (k - 1) (2 * 0 + 1))) 1:=by
     rw [ta,E_eq h c tl,E_eq h c tr,agree_eq]
   have hz : lzy (project 120) residue (shape (.join b n tl tr)) 1 (orcT h c.base c.ask (.join b n tl tr) k 0).1=ta h c b tl tr k 0 1 +
       lzy (project 120) residue (shape tl) ((ta h c b tl tr k 0 1 + 1) / 2) (orcT h c.base c.ask tl (k - 1) 0).1 +
       lzy (project 120) residue (shape tr) (ta h c b tl tr k 0 1 / 2) (orcT h c.base c.ask tr (k - 1) 1).1:=by rw [ht]; rfl
   rw [p1.length_eq,List.length_append,a1,a2,Lt.length_qs,Lt.length_qs,sz_Lz h c i1,sz_Lz h c i2,hz,t3]
   simp only [Nat.mul_zero,Nat.zero_add]
   omega
 · have empty:=f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 g.1.1 g.1.2 g.2.1 g.2.2.1
   exact False.elim (Nat.not_le_of_gt hw.1 (g.2.2.2.trans empty))
theorem by_cursor (b n : Nat) (tl tr : Tr) (k : Nat)
   (wf : (shape (.join b n tl tr)).WF)
   (hg : Goodn (project 120) residue (shape (.join b n tl tr))
      (orcT h c.base c.ask (.join b n tl tr) k 0).1) :
   let job:=advance (startCursor c.base k (.join b n tl tr))
   (eval h job).isSome=true ∧
   asked h job=asked h (firstFill c b tl tr k) ∧
   (asked h job).length=lzy (project 120) residue (shape (.join b n tl tr)) 1
     (orcT h c.base c.ask (.join b n tl tr) k 0).1:=by
 obtain ⟨ok,price⟩:=hit h c b n tl tr k wf hg
 dsimp only
 rw [startCursor,advance]
 simp only [asked_bind,eval_bind]
 unfold firstFill at *
 generalize eval h (fillM b (nextM c.base tl (k-1) 0) (nextM c.base tr (k-1) 1)
   (tl.cap+tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩)=y at ok ⊢
 rcases y with ⟨flag,⟨l,r,xs,ys,q⟩⟩
 dsimp only at ok ⊢
 obtain ⟨p,q,rfl⟩:=List.exists_cons_of_ne_nil ok
 simp only [eval_pure,asked_pure,List.append_nil,Option.isSome_some,price,and_self]
theorem by_search (b n : Nat) (tl tr : Tr) (k : Nat)
   (wf : (shape (.join b n tl tr)).WF)
   (hg : Goodn (project 120) residue (shape (.join b n tl tr))
      (orcT h c.base c.ask (.join b n tl tr) k 0).1) :
   let job:=searchM c.base (.join b n tl tr) k
   (eval h job).isSome=true ∧
   asked h job=asked h (firstFill c b tl tr k) ∧
   (asked h job).length=lzy (project 120) residue (shape (.join b n tl tr)) 1
     (orcT h c.base c.ask (.join b n tl tr) k 0).1:=by
 obtain ⟨ok,price⟩:=hit h c b n tl tr k wf hg
 dsimp only
 rw [searchM]
 simp only [asked_bind,eval_bind]
 unfold firstFill at *
 generalize eval h (fillM b (nextM c.base tl (k-1) 0) (nextM c.base tr (k-1) 1)
   (tl.cap+tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩)=y at ok ⊢
 rcases y with ⟨flag,⟨l,r,xs,ys,q⟩⟩
 dsimp only at ok ⊢
 obtain ⟨p,q,rfl⟩:=List.exists_cons_of_ne_nil ok
 simp only [eval_pure,asked_pure,List.append_nil,Option.isSome_some,price,and_self]
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Supply A156.Detach
open A156.Frozen (Ctx CoreJob Tr eval startCursor advance searchM)
open A156.Virtual (Ask Represents shape orcT residue agree_eq Healthy Oracle Law)
open A156.P2.Hard (advance_pot_le startCursor_inv startCursor_pot)
open ShrincsGolfCandidate.Match (Goodn lzy)
open scoped Classical
def One (c : Framed) := ∀ k i n x y,(c.ask k i n x y).1=0
theorem one_reads {c : Framed} (ok : One c) :
    CtxReads (fun q=>q.1=0) c.base:=by
  intro k i n x y h q e
  rw [c.rep] at e
  simp only [List.map_cons,List.map_nil,List.mem_singleton] at e
  rw [e]
  exact ok k i n x y
theorem one_ask {c : Framed} (ok : One c) (h : World) (k i n : Nat) (x y : Node) :
    blocks (play h (c.base.ask k i n x y).run).1=1:=by
  rw [c.rep]
  simp only [blocks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ok k i n x y,Nat.zero_add,Nat.add_zero]
theorem one_log (xs : Log) (one : ∀ q ∈ xs.map Prod.fst,q.1=0) :
  blocks xs=xs.length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  have fst:=one x.1 (List.mem_cons_self ..)
  have rest:=ih fun q hq=>one q (List.mem_cons_of_mem _ hq)
  unfold blocks at *
  rw [List.map_cons,List.sum_cons,fst,rest,List.length_cons]
  omega
theorem one_cost {α : Type} (h : World) (p : CoreJob α)
    (one : Reads (fun q=>q.1=0) p.run) :
    blocks (play h p.run).1=(asked h p).length:=by
  rw [one_log _ (one h),asked,List.length_map]
def table (c : Framed) (t : Tr) (k : Nat) (h : World) : Oracle t :=
 (orcT h c.base c.ask t k 0).1
def initial (c : Framed) (t : Tr) (k : Nat) :=
 advance (startCursor c.base k t)
def firstCost (c : Framed) (t : Tr) (k : Nat) (h : World) :=
 blocks (play h (initial c t k).run).1
def ideal (t : Tr) (o : Oracle t) :=
 lzy (project 120) residue (shape t) 1 o
def charge (t : Tr) (o : Oracle t) :=
 if Healthy t o then min (ideal t o) t.hard else t.hard
def Joined (t : Tr) := ∀ r,t ≠ .tip r
variable {c : Framed} {t : Tr} {k : Nat}
theorem first_hard (one : One c) (h : World) :
  firstCost c t k h ≤ t.hard:=by
 have inv:=startCursor_inv h c.base (fun a b n x y=>(one_ask one h a b n x y).le) k t
 exact (advance_pot_le _ _ inv).1.trans_eq (startCursor_pot ..)
theorem first_exact (one : One c) (joint : Joined t) (wf : (shape t).WF)
   (h : World) (good : Healthy t (table c t k h)) :
   (eval h (initial c t k)).isSome=true ∧
   (eval h (searchM c.base t k)).isSome=true ∧
   asked h (initial c t k)=asked h (searchM c.base t k) ∧
   firstCost c t k h=ideal t (table c t k h) ∧
   blocks (play h (searchM c.base t k).run).1=firstCost c t k h:=by
 cases t with
 | tip r=>exact False.elim (joint r rfl)
 | join b n l r =>
   obtain ⟨ok,log1,nc⟩:=by_cursor h c b n l r k wf good
   obtain ⟨ok2,log2,_⟩:=by_search h c b n l r k wf good
   refine ⟨ok,ok2,log1.trans log2.symm,?_,?_⟩
   · exact (one_cost h _ (advance_reads (startCursor_reads (one_reads one) _ _))).trans nc
   · rw [one_cost h _ (searchM_reads (one_reads one) _ _),firstCost,initial,
         one_cost h _ (advance_reads (startCursor_reads (one_reads one) _ _)),log1,log2]
theorem first_le (one : One c) (joint : Joined t) (wf : (shape t).WF)
   (h : World) : firstCost c t k h ≤ charge t (table c t k h):=by
 unfold charge
 have hard:=first_hard (t:=t) (k:=k) one h
 split
 · rename_i good
   exact le_min (first_exact one joint wf h good).2.2.2.1.le hard
 · exact hard
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Frequency A156.P2
open A156.Frozen (Tr)
open A156.Virtual (shape residue Oracle Law Healthy)
open ShrincsGolfCandidate.Match (Mo total_moment pr pr_card)
open Finset BigOperators
open scoped Classical
theorem split_sum {X Y : Type} [Fintype Y] (xs : List X) (d : X→ Y) (f : Y→ ℝ) :
    (xs.map fun x=>f (d x)).sum = ∑ y : Y,(mass xs (fun x=>d x=y) : ℝ) * f y:=by
  induction xs with
  | nil=>simp [mass]
  | cons x xs ih =>
    have step (y : Y) : (mass (x::xs) (fun w=>d w=y) : ℝ) * f y =
        (if d x=y then f y else 0) + (mass xs (fun w=>d w=y) : ℝ) * f y:=by
      by_cases h : d x=y <;> simp [mass,h]
      ring
    rw [List.map_cons,List.sum_cons,ih]
    simp only [step,Finset.sum_add_distrib]
    simp
theorem push {t : Tr} {xs : List World} {d : World→ Oracle t}
    (law : Law xs t d) (f : Oracle t→ ℝ) :
    (xs.map fun x=>f (d x)).sum=xs.length * (𝔼 y,f y):=by
  rw [split_sum xs d f,Fintype.expect_eq_sum_div_card]
  have one (y : Oracle t) :
      (mass xs (fun w=>d w=y) : ℝ)=xs.length * (1 / Fintype.card (Oracle t) : ℝ):=by
    rw [law (fun u=>u=y),pr_card]
    have eq : (univ.filter (fun u=>u=y))={y}:=by ext; simp
    rw [eq,card_singleton,Nat.cast_one]
  simp only [one,← Finset.mul_sum]
  ring
def rate (z : ℝ) (t : Tr) :=
 Mo (project 120) residue z (shape t) 1 + Virtual.fail t * z ^ t.hard
theorem cutoff (t : Tr) (z : ℝ) (hz : 1 ≤ z) :
   (𝔼 o,z ^ charge t o) ≤ rate z t:=by
 refine total_moment (project 120) residue z hz (shape t) t.hard (charge t) ?_ ?_
 · intro o hot
   exact (if_pos (show Healthy t o from hot)).trans_le (min_le_left _ _)
 · intro o
   unfold charge
   split
   · exact min_le_right _ _
   · exact le_rfl
theorem bound {c : Framed} {t : Tr} {k : Nat} {xs : List World}
    (one : One c) (joint : Joined t) (wf : (shape t).WF)
    (law : Law xs t (table c t k)) (z : ℝ) (hz : 1 ≤ z) :
    (xs.map (fun h=>z ^ firstCost c t k h)).sum ≤ xs.length * rate z t:=by
  calc
    _ ≤ (xs.map fun h=>z ^ charge t (table c t k h)).sum:=by
      clear law
      induction xs with
      | nil=>exact le_rfl
      | cons x xs ih =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
        exact add_le_add (pow_le_pow_right₀ hz (first_le one joint wf x)) ih
    _=_:=push law (fun o=>z ^ charge t o)
    _ ≤ _:=mul_le_mul_of_nonneg_left (cutoff t z hz) (by positivity)
theorem rat_cast {α : Type} (z : Rat) (job : Job α) (xs : List World) :
    (mgfSum z job xs : ℝ)=(xs.map fun h=>(z : ℝ)^blocks (play h job).1).sum:=by
  unfold mgfSum
  induction xs with
  | nil=>simp [ratSum_nil]
  | cons x xs ih =>
    rw [ratSum_cons,List.map_cons,List.sum_cons,← ih]
    push_cast
    rfl
theorem mgf {c : Framed} {t : Tr} {k : Nat} {xs : List World}
    (one : One c) (joint : Joined t) (wf : (shape t).WF)
    (law : Law xs t (table c t k)) {z B : Rat} (hz : 1 ≤ z)
    (budget : rate (z : ℝ) t ≤ (B : ℝ)) :
    mgfLe z (initial c t k).run xs B:=by
  unfold mgfLe
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [rat_cast,Rat.cast_mul,Rat.cast_natCast,mul_comm]
  exact (bound one joint wf law (z : ℝ) (by exact_mod_cast hz)).trans
    (mul_le_mul_of_nonneg_left budget (by positivity))
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Supply A156.Frequency
open A156.Frozen (Tr ownerCtx treeCtx ownerShape ownerLog htShape lower ht advance ownerCursor
 treeCursor Forest ownerPairs Row)
open A156.Virtual (shape residue Oracle Law Healthy)
open A156.P2 A156.P2.Hard A156.P2.CursorBridge
attribute [local irreducible] ownerShape htShape
structure Frame where
 c : Framed
 t : Tr
 k : Nat
 one : One c
 joined : Joined t
 wf : (shape t).WF
 chart : ∃ f,Virtual.Chart f c.ask k 0 k (Virtual.cq c.base c.ask t k 0)
theorem Frame.law (a : Frame) (xs : List World)
  (bal : ∀ j i n x y,Balanced xs (a.c.ask j i n x y)) :
  Law xs a.t (table a.c a.t a.k):=by
 obtain ⟨floor,ch⟩:=a.chart
 intro P
 simp only [table,Virtual.orcT_eq]
 refine Virtual.balanced_pushforward xs _ ch.inj ?_ (Virtual.ce _) P
 intro z
 obtain ⟨j,i,n,x,y,_,_,_,eq⟩:=ch.below z
 rw [eq]
 exact bal j i n x y
def owner (p : Position) (tops : List Pair) : Frame where
 c:=⟨ownerCtx (positionWord p) tops,Virtual.ownerAsk (positionWord p),
   Virtual.owner_rep _ _⟩
 t:=ownerShape (ownerLog p)
 k:=ownerLog p
 one:=fun k i n x y=>((mem_privQueries_iff ..).mp (Virtual.owner_private p k i n x y)).1
 joined:=ownerShape_not_tip p
 wf:=by
   rcases Virtual.owner_depth p with a|a|a
   · rw [a]; exact Virtual.price_4.1
   · rw [a]; exact Virtual.price_5.1
   · rw [a]; exact Virtual.price_6.1
 chart:=⟨0,Virtual.chart _ (Virtual.owner_faithful _) (Virtual.owner_fit _ (by
   have:=Virtual.owner_depth p; omega))⟩
def tree (p : Position) (l : Layer) (nz : l ≠ 0) (rs : List Node) : Frame where
 c:=⟨treeCtx (lower l).val (treeAt p (lower l)) rs,
   Virtual.treeAsk (lower l).val (treeAt p (lower l)),Virtual.tree_rep _ _ _⟩
 t:=htShape (lower l).val
 k:=ht (lower l).val
 one:=fun k i n x y=>((mem_privQueries_iff ..).mp (Virtual.tree_private p l nz k i n x y)).1
 joined:=htShape_lower_not_tip l nz
 wf:=by
   fin_cases l
   · contradiction
   · exact Virtual.price_0.1
   · exact Virtual.price_1.1
   · exact Virtual.price_2.1
 chart:=⟨1,Virtual.chart _ (Virtual.tree_faithful _ _) (Virtual.tree_fit (lower l))⟩
def upper (v : Fin 3) : Layer:=⟨v.val+1,by omega⟩
theorem up_ne (v : Fin 3) : upper v ≠ 0:=by
 intro h
 exact Nat.succ_ne_zero _ (congrArg Fin.val h)
def lowerTree (p : Position) (v : Fin 3) (rs : List Node) :=
 tree p (upper v) (up_ne v) rs
variable (sk : Secret) (msg : Message) (p : Position)
theorem Frame.mgfLe (a : Frame) {xs : List World} (law : Law xs a.t (table a.c a.t a.k))
    {z B : Rat} (hz : 1 ≤ z) (budget : rate (z : ℝ) a.t ≤ (B : ℝ)) :
    P2.mgfLe z (initial a.c a.t a.k).run xs B :=
  mgf a.one a.joined a.wf law hz budget
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Supply
open A156.Frozen (Ctx CoreJob Tr VT St Half Pick Cursor eval nextM fillM eval_bind eval_pure
 agree advance startCursor nodes)
open A156.Virtual (shape orcT residue agree_eq)
open ShrincsGolfCandidate.Match (disc tauH lt_tauH lzy eqr vls)
def stored (H : Half):=(lt H.l).sz + (lt H.r).sz
variable (h : World) (c : Framed) {b N : Nat} {tl tr : Tr} {k m : Nat} {H : Half}
def Synced (b : Nat) (tl tr : Tr) (k m : Nat) (H : Half) :=
 Flt h c b tl tr k 0 m (ta h c b tl tr k 0 m) H
theorem stored_exact (e : Synced h c b tl tr k m H) (n : Nat) :
  stored H=lzy (project 120) residue (shape (.join b n tl tr)) m
   (table c (.join b n tl tr) k h):=by
 unfold Synced at e
 have ht : ta h c b tl tr k 0 m=tauH (eqr (residue b))
   (vls (project 120) residue (shape tl) (orcT h c.base c.ask tl (k - 1) (2 * 0)))
   (vls (project 120) residue (shape tr) (orcT h c.base c.ask tr (k - 1) (2 * 0 + 1))) m :=
  by rw [ta,E_eq h c tl,E_eq h c tr,agree_eq]
 have hz : lzy (project 120) residue (shape (.join b n tl tr)) m
   (table c (.join b n tl tr) k h)=ta h c b tl tr k 0 m +
   lzy (project 120) residue (shape tl) ((ta h c b tl tr k 0 m + 1) / 2)
    (orcT h c.base c.ask tl (k - 1) (2*0)).1 +
   lzy (project 120) residue (shape tr) (ta h c b tl tr k 0 m / 2)
    (orcT h c.base c.ask tr (k - 1) (2*0+1)).1:=by rw [ht]; rfl
 rw [stored,e.l.lt,e.r.lt,sz_Lz h c e.l,sz_Lz h c e.r,hz]
 omega
theorem increment (one : One c) (hw : WFt (.join b N tl tr))
   (hg : Gd h c (.join b N tl tr) k 0) (e : Synced h c b tl tr k m H)
   (hm : m < (D h c b tl tr k 0).length) :
   ∃ (pk : Pick) (H' : Half),
     eval h (advance (.lazy c.base b N tl tr k H))=some (.lazy c.base b N tl tr k H',pk) ∧
     (D h c b tl tr k 0)[m]? = some (nodes pk) ∧
     Synced h c b tl tr k (m+1) H' ∧
     blocks (play h (advance (.lazy c.base b N tl tr k H)).run).1 + stored H = stored H' := by
 unfold Synced at e
 obtain ⟨p1,p2⟩:=fill_spec h c (b:=b) (next_spec h c tl (k-1) (2*0))
   (next_spec h c tr (k-1) (2*0+1)) m (tl.cap+tr.cap) H _ e
   (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
 have p3:=p1.length_eq
 simp only [List.length_append,Lt.length_qs,Nat.mul_zero,Nat.zero_add] at p3 p2
 have reads : CursorReads (fun q=>q.1=0) (.lazy c.base b N tl tr k H):=one_reads one
 rw [one_cost h _ (advance_reads reads),advance]
 simp only [asked_bind,eval_bind]
 generalize eval h (fillM b (nextM c.base tl (k-1) 0) (nextM c.base tr (k-1) 1)
   (tl.cap+tr.cap) H)=y at p2 p3 ⊢
 obtain ⟨_,⟨l',r',xs',ys',q'⟩⟩:=y
 rcases p2 with ⟨_,o2,s,f1,f2⟩ | ⟨_,_,_,_,f3⟩
 swap
 · exact False.elim (hm.not_ge (f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1))
 dsimp only at o2 f1 p3
 obtain ⟨t1,t2,t3⟩:=fl_ta h c f1 o2 f2
 obtain ⟨p,q',rfl⟩:=List.exists_cons_of_ne_nil o2
 have hq:=f1.q
 rw [List.drop_eq_getElem_cons (by omega),List.map_cons] at hq
 obtain ⟨hp,hq'⟩:=List.cons.inj hq
 have hD : (D h c b tl tr k 0)[m]? = some (p.1.val,p.2.val):=by
   have a : ((D h c b tl tr k 0).take (m+1))[m]? = (D h c b tl tr k 0)[m]? :=
     List.getElem?_take_of_lt (Nat.lt_succ_self m)
   have tk : (D h c b tl tr k 0).take (m+1) =
       (disc (agree b) (E h c tl (k-1) (2*0)) (E h c tr (k-1) (2*0+1)) s).take (m+1) :=
     take_disc _ _ _ t1 t2
   rw [← a,tk,List.getElem?_take_of_lt (Nat.lt_succ_self m),List.getElem?_eq_getElem (by omega),← hp]
   rfl
 refine ⟨p,⟨l',r',xs',ys',q'⟩,?_,hD,?_,?_⟩
 · rfl
 · unfold Synced
   rw [t3]
   exact ⟨f1.l,f1.r,f1.xs,f1.ys,hq',f1.gx,f1.gy,
     fun p hp=>f1.gq p (List.mem_cons_of_mem _ hp),f1.lx,f1.ly,t2⟩
 · simpa only [asked_pure,List.append_nil,stored] using p3
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Supply
open A156.Frozen (Tr VT St Half Pick Cursor eval agree advance startCursor nodes
 Material Basis pull pause)
open A156.Virtual (shape orcT residue agree_eq)
open ShrincsGolfCandidate.Match (Goodn lzy lst lzyU tries)
def paused (seed : Key) (p : Position) (l : Layer) (nd : Node)
  (n j : Nat) (x : Material) (basis : Basis) (cur : Cursor) :=
 search (fun u=>(pull seed p l u).run) p l nd n j {x with paused:=some (basis,cur)}
def spent (h : World) (seed : Key) (p : Position) (l : Layer) (nd : Node)
  (n j : Nat) (x : Material) (basis : Basis) (cur : Cursor) :=
 blocks (play h (paused seed p l nd n j x basis cur)).1
private theorem done_blocks {A : Type} (a : A) (h : World) :
    blocks (play h (.done a)).1=0:=rfl
private theorem ask_blocks {A : Type} (q : Query) (k : Answer→ Job A) (h : World) :
    blocks (play h (.ask q k)).1=(q.1+1) + blocks (play h (k (h q))).1:=by
  simp [play,blocks]
variable (h : World) (seed : Key) (p : Position) (l : Layer) (nd : Node) (basis : Basis)
theorem spent_step (n j : Nat) (x : Material) (cur cur' : Cursor) (pk : Pick)
   (ha : eval h (advance cur)=some (cur',pk)) :
   spent h seed p l nd (n+1) j x basis cur ≤
     blocks (play h (advance cur).run).1 + 1 +
       if accept l nd (h (wotsKey p l (nodes pk))) then 0 else
         spent h seed p l nd n ((transition j (judge l nd (h (wotsKey p l (nodes pk))))).getD 0)
           {x with pick := pk} basis cur' := by
 unfold spent paused accept
 rw [search]
 have hpull : (pull seed p l {x with paused:=some (basis,cur)}).run =
     link (advance cur).run fun found =>
       .done (found.map fun y=>(pause {x with paused:=some (basis,cur)} basis y.1 y.2,nodes y.2)):=rfl
 have eq : (play h (advance cur).run).2=some (cur',pk):=ha
 rw [link_blocks,hpull,link_blocks,play_link]
 dsimp only
 rw [eq,done_blocks,Nat.add_zero]
 simp only [done_result,Option.map_some]
 rw [ask_blocks,P2.Wire.wotsKey_block]
 simp only [decide_eq_true_eq,Nat.zero_add]
 split
 · rw [done_blocks]
 · cases transition j (judge l nd (h (wotsKey p l (nodes pk)))) with
   | none=>rw [done_blocks]; omega
   | some j' => rw [Nat.add_assoc]; exact le_rfl
def answers (h : World) (p : Position) (l : Layer) : Pair→ Answer :=
 fun pair=>h (wotsKey p l pair)
def attempts (h : World) (p : Position) (l : Layer) (nd : Node) (pairs : List Pair) :=
 tries (accept l nd) (answers h p l) pairs
variable (c : Framed) {b N : Nat} {tl tr : Tr} {k : Nat}
def lazyPrice (h : World) (c : Framed) (b N : Nat) (tl tr : Tr) (k j : Nat) :=
 lzy (project 120) residue (shape (.join b N tl tr)) j
  (table c (.join b N tl tr) k h)
theorem selected_prefix (one : One c) (hw : WFt (.join b N tl tr))
   (hg : Gd h c (.join b N tl tr) k 0) :
   ∀ (n j m : Nat) (H : Half) (x : Material),Synced h c b tl tr k m H→
   m+n ≤ (D h c b tl tr k 0).length→
   let T:=attempts h p l nd (((D h c b tl tr k 0).drop m).take n)
   spent h seed p l nd n j x basis (.lazy c.base b N tl tr k H) + stored H ≤
     T + lazyPrice h c b N tl tr k (m+T):=by
 intro n
 induction n with
 | zero =>
   intro j m H x st _
   simp only [spent,paused,search,done_blocks,List.take_zero,attempts,tries,Nat.zero_add,Nat.add_zero]
   exact (stored_exact h c st N).le
 | succ n ih =>
   intro j m H x st hm
   obtain ⟨pk,H',ha,hD,st',inc⟩:=increment h c one hw hg st (by omega)
   obtain ⟨hm',eD⟩:=List.getElem?_eq_some_iff.mp hD
   rw [List.drop_eq_getElem_cons hm',eD,List.take_succ_cons]
   have step:=spent_step h seed p l nd basis n j x _ _ _ ha
   rw [attempts,tries]
   by_cases take : accept l nd (h (wotsKey p l (nodes pk)))=true
   · simp only [answers,take,if_true] at step ⊢
     have now : stored H' = lazyPrice h c b N tl tr k (m+1) := stored_exact h c st' N
     omega
   · simp only [answers,take,if_false,Bool.false_eq_true] at step ⊢
     have more:=ih ((transition j (judge l nd (h (wotsKey p l (nodes pk))))).getD 0)
       (m+1) H' {x with pick := pk} st' (by omega)
     simp only [attempts] at more
     rw [show ∀ T,m + 1 + T=m + (T+1) from fun T=>by omega] at more
     omega
def cover (p : Position) (l : Layer) : ∀ t : Tr,ShrincsGolfCandidate.Match.Shp.Inp Node (shape t)→ Query
 | .tip _=>fun _=>wotsKey p l (0,0)
 | .join .. => wotsKey p l
abbrev Joint (t : Tr):=Virtual.Oracle t × (ShrincsGolfCandidate.Match.Shp.Inp Node (shape t)→ Answer)
def observation (c : Framed) (t : Tr) (k : Nat) (p : Position) (l : Layer) (h : World) : Joint t :=
 (table c t k h,fun pair=>h (cover p l t pair))
theorem selected_good {t : Tr} (one : One c) (joint : Joined t) (wf : (shape t).WF)
    (fuel : limit l=t.cap) (good : Virtual.Healthy t (table c t k h))
    (j : Nat) (x : Material) :
    spent h seed p l nd (limit l) j x basis (startCursor c.base k t) ≤
      lzyU (project 120) residue (accept l nd) (shape t) (observation c t k p l h):=by
  cases t with
  | tip r=>exact False.elim (joint r rfl)
  | join b n tl tr =>
    have hg:=(Gd_iff h c (.join b n tl tr) k 0).2 good
    have hw:=wf_real wf
    obtain ⟨_,_,_,_,init⟩:=inv_init h c (.join b n tl tr) k 0
    have hs : Synced h c b tl tr k 0 ⟨St.init tl,St.init tr,[],[],[]⟩:=init
    have lim : limit l=n:=fuel
    have hcap : limit l ≤ (D h c b tl tr k 0).length:=lim.le.trans hg.2.2.2
    have key:=selected_prefix h seed p l nd basis c one hw hg (limit l) j 0 _ x hs
      (by rw [Nat.zero_add]; exact hcap)
    have z2 : ∀ t : Tr,(lt (St.init t)).sz=0:=by
      intro t
      induction t with
      | tip _=>rfl
      | join b n l r hl hr=>simp [St.init,lt,Lt.sz,hl,hr]
    have eL : lst (project 120) residue (shape (.join b n tl tr))
        (table c (.join b n tl tr) k h)=(D h c b tl tr k 0).take n:=by
      rw [D,E_eq h c tl,E_eq h c tr,agree_eq]; rfl
    simp only [stored,z2,List.drop_zero,Nat.zero_add,Nat.add_zero] at key
    rw [lzyU]
    simp only [observation,eL]
    subst n
    exact key
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Frequency
open A156.Frozen (Tr)
open A156.Virtual (shape orcT residue Cel cq ce)
open ShrincsGolfCandidate.Match (pr pr_card)
open ShrincsGolfCandidate.Match.Shp (Inp)
open Finset BigOperators
open scoped Classical
def joinedCells (t : Tr):=Cel (shape t) ⊕ Inp Node (shape t)
instance joinedFin (t : Tr) : Fintype (joinedCells t) :=
 inferInstanceAs (Fintype (Cel (shape t) ⊕ Inp Node (shape t)))
def jointMap (c : Framed) (t : Tr) (k : Nat) (p : Position) (l : Layer) :
  joinedCells t→ Query:=Sum.elim (cq c.base c.ask t k 0) (cover p l t)
def jointEquiv (t : Tr) : (joinedCells t→ Answer) ≃ Joint t :=
 (Equiv.sumArrowEquivProdArrow _ _ _).trans ((ce (shape t)).prodCongr (Equiv.refl _))
theorem joint_point (c : Framed) (t : Tr) (k : Nat) (p : Position) (l : Layer) (h : World) :
  observation c t k p l h=jointEquiv t (fun i=>h (jointMap c t k p l i)):=by
 rw [observation,table,Virtual.orcT_eq]
 rfl
theorem wots_not_core (p : Position) (l : Layer) (z : Pair) : ¬ Detach.Core (wotsKey p l z) :=
 Offer.not_core (w:=Leaves.lookup p l) ⟨p,z,rfl,rfl⟩
theorem cover_inj (p : Position) (l : Layer) {t : Tr} (jt : Joined t) :
    Function.Injective (cover p l t):=by
  cases t with
  | tip r=>exact False.elim (jt r rfl)
  | join b n u v=>exact fun _ _ eq=>(Offer.key_injective eq).2
theorem cover_cases (p : Position) (l : Layer) (t : Tr) (x : Inp Node (shape t)) :
  ∃ z,cover p l t x=wotsKey p l z:=by
 cases t with
 | tip _=>exact ⟨(0,0),rfl⟩
 | join b n u v=>exact ⟨x,rfl⟩
theorem ask_core (c : Framed) (k i n : Nat) (x y : Node) :
  Detach.Core (c.ask k i n x y) :=
 Virtual.ingress c.rep (fun _ _ _ _ _=>(c.base.ask ..).safe) k i n x y
theorem Frame.injective (a : Frame) (p : Position) (l : Layer) :
  Function.Injective (jointMap a.c a.t a.k p l):=by
 obtain ⟨floor,ch⟩:=a.chart
 refine Function.Injective.sumElim ch.inj (cover_inj p l a.joined) ?_
 intro x y eq
 obtain ⟨j,i,n,u,v,_,_,_,hit⟩:=ch.below x
 obtain ⟨s,cov⟩:=cover_cases p l a.t y
 apply wots_not_core p l s
 rw [← cov,← eq,hit]
 exact ask_core a.c j i n u v
def JointLaw (xs : List World) (t : Tr) (d : World→ Joint t) :=
 ∀ P : Joint t→ Prop,(mass xs (fun g=>P (d g)) : ℝ)=xs.length * pr P
theorem Frame.joint (a : Frame) (p : Position) (l : Layer) {xs : List World}
    (low : ∀ j i n x y,Balanced xs (a.c.ask j i n x y))
    (root : ∀ z,Balanced xs (wotsKey p l z)) :
    JointLaw xs a.t (observation a.c a.t a.k p l):=by
  obtain ⟨floor,ch⟩:=a.chart
  intro P
  simp only [joint_point]
  refine Virtual.balanced_pushforward xs _ (a.injective p l) ?_ (jointEquiv _) P
  intro cell
  rcases cell with x|y
  · obtain ⟨j,i,n,u,v,_,_,_,hit⟩:=ch.below x
    change Balanced xs (cq a.c.base a.c.ask a.t a.k 0 x)
    rw [hit]
    exact low j i n u v
  · obtain ⟨s,cov⟩:=cover_cases p l a.t y
    change Balanced xs (cover p l a.t y)
    rw [cov]
    exact root s
theorem joint_push {t : Tr} {xs : List World} {d : World→ Joint t}
    (law : JointLaw xs t d) (f : Joint t→ ℝ) :
    (xs.map fun x=>f (d x)).sum=xs.length * (𝔼 y,f y):=by
  rw [split_sum xs d f,Fintype.expect_eq_sum_div_card]
  have one (y : Joint t) :
      (mass xs (fun w=>d w=y) : ℝ)=xs.length * (1 / Fintype.card (Joint t) : ℝ):=by
    rw [law (fun u=>u=y),pr_card]
    have eq : (univ.filter (fun u=>u=y))={y}:=by ext; simp
    rw [eq,card_singleton,Nat.cast_one]
  simp only [one,← Finset.mul_sum]
  ring
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Frequency A156.P2
open A156.Frozen (Tr Material Basis startCursor)
open A156.Virtual (shape residue Healthy)
open ShrincsGolfCandidate.Match (pr pr_fst MoU lzyU Goodn)
open Finset BigOperators
open scoped Classical
def selectedCharge (l : Layer) (nd : Node) (t : Tr) (o : Joint t) :=
 if Healthy t o.1 then lzyU (project 120) residue (accept l nd) (shape t) o
 else t.hard + limit l
theorem joint_rate (l : Layer) (nd : Node) (t : Tr) (z : ℝ) :
   (𝔼 o,z ^ selectedCharge l nd t o)=selectedRate l nd z t:=by
 unfold selectedRate MoU Virtual.fail
 rw [← pr_fst (Ω' := ShrincsGolfCandidate.Match.Shp.Inp Node (shape t) → Answer)]
 unfold pr
 rw [expect_mul,← expect_add_distrib]
 refine Finset.expect_congr rfl fun o _ => ?_
 by_cases yes : Goodn (project 120) residue (shape t) o.1
 · simp [selectedCharge,Healthy,yes]
 · simp [selectedCharge,Healthy,yes]
def program (a : Frame) (seed : Key) (p : Position) (l : Layer) (nd : Node)
  (j : Nat) (x : Material) (basis : Basis) :=
 paused seed p l nd (limit l) j x basis (startCursor a.c.base a.k a.t)
def actual (a : Frame) (seed : Key) (p : Position) (l : Layer) (nd : Node)
  (j : Nat) (x : Material) (basis : Basis) (h : World) :=
 blocks (play h (program a seed p l nd j x basis)).1
variable (a : Frame) (seed : Key) (p : Position) (l : Layer) (nd : Node) (j : Nat)
 (x : Material) (basis : Basis)
theorem hard (h : World) : actual a seed p l nd j x basis h ≤ a.t.hard + limit l:=by
 have inv:=Hard.startCursor_inv h a.c.base
  (fun u v n x y=>(one_ask a.one h u v n x y).le) a.k a.t
 have v:=Hard.paused_search_blocks_le seed p l nd (limit l) j x basis _ h inv
 rw [Hard.startCursor_pot] at v
 exact v
theorem selected_le (fuel : limit l=a.t.cap) (h : World) :
   actual a seed p l nd j x basis h ≤
       selectedCharge l nd a.t (observation a.c a.t a.k p l h):=by
 unfold selectedCharge
 split
 · rename_i good
   exact selected_good h seed p l nd basis a.c a.one a.joined a.wf fuel good j x
 · exact hard a seed p l nd j x basis h
theorem selected_sum (fuel : limit l=a.t.cap) (z : ℝ) (hz : 1 ≤ z) (xs : List World) :
  (xs.map fun h=>z ^ actual a seed p l nd j x basis h).sum ≤
  (xs.map fun h=>z ^ selectedCharge l nd a.t (observation a.c a.t a.k p l h)).sum:=by
 induction xs with
 | nil=>exact le_rfl
 | cons h xs ih =>
  rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
  exact add_le_add (pow_le_pow_right₀ hz (selected_le a seed p l nd j x basis fuel h)) ih
theorem selected_bound (fuel : limit l=a.t.cap) {xs : List World}
    (law : JointLaw xs a.t (observation a.c a.t a.k p l)) (z : ℝ) (hz : 1 ≤ z) :
    (xs.map fun h=>z ^ actual a seed p l nd j x basis h).sum ≤
    xs.length * selectedRate l nd z a.t:=by
  refine (selected_sum a seed p l nd j x basis fuel z hz xs).trans_eq ?_
  exact (joint_push law (fun o=>z ^ selectedCharge l nd a.t o)).trans
    (congrArg ((xs.length : ℝ) * ·) (joint_rate l nd a.t z))
theorem selected_real (fuel : limit l=a.t.cap) {xs : List World}
    (law : JointLaw xs a.t (observation a.c a.t a.k p l)) {z : Rat} (hz : 1 ≤ z) :
    (mgfSum z (program a seed p l nd j x basis) xs : ℝ) ≤
    xs.length * selectedRate l nd (z : ℝ) a.t:=by
  rw [rat_cast]
  exact selected_bound a seed p l nd j x basis fuel law _ (by exact_mod_cast hz)
theorem selected_mgf (fuel : limit l=a.t.cap) {xs : List World}
    (law : JointLaw xs a.t (observation a.c a.t a.k p l)) {z B : Rat} (hz : 1 ≤ z)
    (budget : selectedRate l nd (z : ℝ) a.t ≤ (B : ℝ)) :
    mgfLe z (program a seed p l nd j x basis) xs B:=by
  unfold mgfLe
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Rat.cast_mul,Rat.cast_natCast,mul_comm]
  exact (selected_real a seed p l nd j x basis fuel law hz).trans
    (mul_le_mul_of_nonneg_left budget (by positivity))
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Frequency
open A156.Frozen (Tr Material Forest Row Basis ownerPairs ownerShape ownerLog htShape)
open A156.P2 A156.P2.Wire A156.P2.Hard A156.P2.CursorBridge
attribute [local irreducible] ownerShape htShape zSignHi
def OwnerNumber (p : Position) (nd : Node) : Prop :=
 selectedRate 0 nd (zSignHi : ℝ) (ownerShape (ownerLog p)) ≤
  ((a156Sr 0 * zSignHi ^ a156FtsSearchExp (shClass p) : Rat) : ℝ)
def TreeNumber (v : Fin 3) (nd : Node) : Prop :=
 selectedRate (upper v) nd (zSignHi : ℝ) (htShape v.val) ≤
  ((a156Sr (upper v) * zSignHi ^ a156TreeSearchExp v : Rat) : ℝ)
variable (sk : Secret) (msg : Message) (p : Position)
def ownerSymm (xs : List World) :=
 ∀ q,(flowQueryLayout1 sk msg).isCov 0 p q∨(flowQueryLayout1 sk msg).isFQ p q→ Balanced xs q
def treeSymm (v : Fin 3) (xs : List World) :=
 ∀ q,(flowQueryLayout1 sk msg).isCov (upper v) p q ∨
  (flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q
theorem owner_joint (tops : List Pair) {xs : List World} (bal : ownerSymm sk msg p xs) :
    let a:=owner p tops
    JointLaw xs a.t (observation a.c a.t a.k p 0) :=
  (owner p tops).joint p 0 (fun j i n x y=>bal _ (.inr
    (Virtual.ingress (Virtual.owner_rep _ _) (ownerCtx_reads1 sk msg p tops) j i n x y)))
    (fun z=>bal _ (.inl (wotsKey_isCov1 sk msg p 0 z)))
theorem tree_joint (v : Fin 3) (rs : List Node) {xs : List World} (bal : treeSymm sk msg p v xs) :
    let a:=lowerTree p v rs
    JointLaw xs a.t (observation a.c a.t a.k p (upper v)) :=
  (lowerTree p v rs).joint p (upper v) (fun j i n x y=>bal _ (.inr
    (Virtual.ingress (Virtual.tree_rep _ _ _) (treeCtx_lower_reads1 sk msg v p rs) j i n x y)))
    (fun z=>bal _ (.inl (wotsKey_isCov1 sk msg p (upper v) z)))
theorem fts_fresh_mgf (nd : Node) (f : Forest) (x : Material) (xs : List World)
  (bal : ∀ q,(flowQueryLayout1 sk msg).isCov 0 p q ∨
   (flowQueryLayout1 sk msg).isFQ p q→ Balanced xs q) (price : OwnerNumber p nd) :
  mgfLe zSignHi (pausedFtsSearch (seedOf sk) p nd f x) xs
   (a156Sr 0 * zSignHi ^ a156FtsSearchExp (shClass p)) :=
 selected_mgf (owner p (ownerPairs f)) (seedOf sk) p 0 nd 13 x (.fts f)
  (ownerShape_cap p).symm (owner_joint sk msg p (ownerPairs f) bal) zSignHi_ge_one price
theorem tree_fresh_mgf (v : Fin 3) (nd : Node) (rs : List Row) (x : Material) (xs : List World)
   (bal : ∀ q, (flowQueryLayout1 sk msg).isCov ⟨v.val + 1, by omega⟩ p q ∨
     (flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q) (price : TreeNumber v nd) :
   mgfLe zSignHi (pausedTreeSearch (seedOf sk) p v nd rs x) xs
     (a156Sr ⟨v.val + 1,by omega⟩ * zSignHi ^ a156TreeSearchExp v) :=
 selected_mgf (lowerTree p v (rs.map Row.node)) (seedOf sk) p (upper v) nd 13 x (.lower rs)
   (htShape_lower_cap (upper v) (up_ne v)).symm
   (tree_joint sk msg p v (rs.map Row.node) bal) zSignHi_ge_one price
end A156.Matcher
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Frequency
open A156.Frozen (ownerShape ownerLog topMatch)
open A156.P2 A156.P2.Wire A156.P2.Hard
attribute [local irreducible] ownerShape zSignHi
theorem compose (sk : Secret) (msg : Message)
  (fts : ∀ p nd,OwnerNumber p nd)
  (trees : ∀ v nd,TreeNumber v nd)
  (top : ∀ rows xs,(∀ q,(flowQueryLayout1 sk msg).isTopQ q→ Balanced xs q)→
   mgfLe zSignHi (topMatch rows).run xs (zSignHi ^ (a156RowBlocks 0 - 390679)))
  (failedOwner : ∀ p nd f x xs,ownerSymm sk msg p xs→
   failLe (pausedFtsSearch (seedOf sk) p nd f x) xs (a156pL 0))
  (failedTree : ∀ (v : Fin 3) p nd rs x xs,treeSymm sk msg p v xs→
   failLe (pausedTreeSearch (seedOf sk) p v nd rs x) xs (a156pL (upper v))) :
  FrozenSignerStochasticPremises sk msg where
 topMatch_mgf:=top
 fts_fresh_mgf:=fun p nd f x xs bal=>fts_fresh_mgf sk msg p nd f x xs bal (fts p nd)
 fts_fresh_fail:=failedOwner
 tree_fresh_mgf:=fun v p nd rs x xs bal=>tree_fresh_mgf sk msg p v nd rs x xs bal (trees v nd)
 tree_fresh_fail:=failedTree
end A156.Matcher
end
end
section
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open A156.Flow A156.Sampling A156.Usable A156.P2 A156.Matcher
open Finset BigOperators
theorem accept_card (l : Layer) (nd : Node) :
  (Finset.univ.filter (fun a=>accept l nd a=true)).card =
   2 ^ 112 * 98689 * nUsable l:=by
 have e : Finset.univ.filter (fun a=>accept l nd a=true) =
   ((hitList l nd).filter (accept l nd)).toFinset:=by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset,
   List.mem_filter,hit_member,accept,decide_eq_true_eq]
  exact ⟨fun k=>⟨⟨(take_good l nd a k).1,(take_good l nd a k).2.1⟩,k⟩,And.right⟩
 rw [e,List.toFinset_card_of_nodup ((hit_nodup l nd).filter _)]
 exact take_count l nd
theorem accept_mean (l : Layer) (nd : Node) :
  (𝔼 a : Answer,if accept l nd a then (1 : ℝ) else 0) =
   ((98689 * nUsable l : ℕ) : ℝ) / Tt:=by
 rw [Finset.expect_eq_sum_div_card,Finset.sum_boole,Finset.card_univ,
   Virtual.answer_card,accept_card]
 norm_num [Tt]
 ring
theorem sign_one : (1 : ℝ) ≤ (zSignHi : ℝ):=by
 exact_mod_cast zSignHi_ge_one
theorem sign_lo : ((0x1000031af0c2a227b : ℕ) : ℝ) ≤ (zSignHi : ℝ) * S:=by
 norm_num [zSignHi,zSignHiNum,BASE_SCALE,S]
theorem sign_hi : (zSignHi : ℝ) * S ≤ ((0x1000031af0c2a2293 : ℕ) : ℝ):=by
 norm_num [zSignHi,zSignHiNum,BASE_SCALE,S]
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def F : ℕ → List ℕ
 | 0=>t0
 | 1=>full 200 v1
 | 2=>full 200 v2
 | 3=>full 200 v3
 | 4=>full 200 v4
 | 5=>full 200 v5
 | 6=>full 200 v6
 | 7=>full 200 v7
 | 8=>full 200 v8
 | 9=>full 200 v9
 | 10=>full 200 v10
 | 11=>full 200 v11
 | 12=>full 200 v12
 | 13=>full 200 v13
 | 14=>full 200 v14
 | 15=>full 200 v15
 | 16=>full 200 v16
 | 17=>full 200 v17
 | 18=>full 200 v18
 | 19=>full 200 v19
 | 20=>full 200 v20
 | 21=>full 200 v21
 | 22=>full 200 v22
 | 23=>full 200 v23
 | 24=>full 200 v24
 | 25=>full 200 v25
 | 26=>full 200 v26
 | 27=>full 200 v27
 | 43=>full 200 v43
 | 44=>full 200 v44
 | 45=>full 200 v45
 | 46=>full 200 v46
 | 47=>full 200 v47
 | 48=>full 200 v48
 | 49=>full 200 v49
 | 50=>full 200 v50
 | 51=>full 200 v51
 | 52=>full 200 v52
 | _=>[]
def L : List Rl:=[(0,0,0,7,48,27),(0,0,0,8,64,1),(0,0,0,22,479,43),(3,27,27,44,48,8),(3,43,43,45,81,49),(3,8,8,48,70,9),(3,27,27,48,70,15),(3,43,43,81,479,46),(3,49,49,81,479,50),(4,1,1,59,68,2),(4,1,1,64,73,21),(4,2,2,68,112,3),(4,9,9,70,115,10),(4,15,15,70,115,16),(4,21,21,73,118,22),(5,3,3,112,204,4),(5,10,10,115,209,11),(5,16,16,115,209,17),(5,22,22,118,214,23),(6,4,4,204,428,5),(6,11,11,209,435,12),(6,11,17,209,435,18),(6,23,23,214,450,24),(7,5,5,428,1111,6),(7,12,12,435,1129,13),(7,12,18,435,1129,19),(7,24,24,450,1204,25),(7,43,43,479,1460,44),(7,46,46,479,1460,47),(7,50,50,479,1460,51),(8,6,6,1111,4241,7),(8,13,13,1129,4357,14),(8,13,19,1129,4357,20),(8,25,25,1204,4959,26),(9,44,44,1460,3676,45),(9,47,47,1460,3676,48),(9,51,51,1460,3676,52)]
section
variable {z : ℝ} (hz : 1 ≤ z) (hzn : z * S ≤ (0x1000031af0c2a2293 : ℕ))
include hz hzn
theorem q43 : Tb (F 43)∧Ok z F (0,0,0,22,479,43):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c43
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q44 : Tb (F 44)∧Ok z F (7,43,43,479,1460,44):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q43 hz hzn).1.1 (q43 hz hzn).1.1 (q43 hz hzn).1.2 (q43 hz hzn).1.2 c44
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q45 : Tb (F 45)∧Ok z F (9,44,44,1460,3676,45):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q44 hz hzn).1.1 (q44 hz hzn).1.1 (q44 hz hzn).1.2 (q44 hz hzn).1.2 c45
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q1 : Tb (F 1)∧Ok z F (0,0,0,8,64,1):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c1
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q27 : Tb (F 27)∧Ok z F (0,0,0,7,48,27):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn t0_tb.1 t0_tb.1 t0_tb.2 t0_tb.2 c27
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q2 : Tb (F 2)∧Ok z F (4,1,1,59,68,2):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q1 hz hzn).1.1 (q1 hz hzn).1.1 (q1 hz hzn).1.2 (q1 hz hzn).1.2 c2
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q3 : Tb (F 3)∧Ok z F (4,2,2,68,112,3):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q2 hz hzn).1.1 (q2 hz hzn).1.1 (q2 hz hzn).1.2 (q2 hz hzn).1.2 c3
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q4 : Tb (F 4)∧Ok z F (5,3,3,112,204,4):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q3 hz hzn).1.1 (q3 hz hzn).1.1 (q3 hz hzn).1.2 (q3 hz hzn).1.2 c4
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q5 : Tb (F 5)∧Ok z F (6,4,4,204,428,5):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q4 hz hzn).1.1 (q4 hz hzn).1.1 (q4 hz hzn).1.2 (q4 hz hzn).1.2 c5
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q6 : Tb (F 6)∧Ok z F (7,5,5,428,1111,6):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q5 hz hzn).1.1 (q5 hz hzn).1.1 (q5 hz hzn).1.2 (q5 hz hzn).1.2 c6
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q7 : Tb (F 7)∧Ok z F (8,6,6,1111,4241,7):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q6 hz hzn).1.1 (q6 hz hzn).1.1 (q6 hz hzn).1.2 (q6 hz hzn).1.2 c7
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q8 : Tb (F 8)∧Ok z F (3,27,27,44,48,8):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q27 hz hzn).1.1 (q27 hz hzn).1.1 (q27 hz hzn).1.2 (q27 hz hzn).1.2 c8
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q9 : Tb (F 9)∧Ok z F (3,8,8,48,70,9):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q8 hz hzn).1.1 (q8 hz hzn).1.1 (q8 hz hzn).1.2 (q8 hz hzn).1.2 c9
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q10 : Tb (F 10)∧Ok z F (4,9,9,70,115,10):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q9 hz hzn).1.1 (q9 hz hzn).1.1 (q9 hz hzn).1.2 (q9 hz hzn).1.2 c10
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q11 : Tb (F 11)∧Ok z F (5,10,10,115,209,11):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q10 hz hzn).1.1 (q10 hz hzn).1.1 (q10 hz hzn).1.2 (q10 hz hzn).1.2 c11
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q12 : Tb (F 12)∧Ok z F (6,11,11,209,435,12):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q11 hz hzn).1.1 (q11 hz hzn).1.1 (q11 hz hzn).1.2 (q11 hz hzn).1.2 c12
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q13 : Tb (F 13)∧Ok z F (7,12,12,435,1129,13):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q12 hz hzn).1.1 (q12 hz hzn).1.1 (q12 hz hzn).1.2 (q12 hz hzn).1.2 c13
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q14 : Tb (F 14)∧Ok z F (8,13,13,1129,4357,14):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q13 hz hzn).1.1 (q13 hz hzn).1.1 (q13 hz hzn).1.2 (q13 hz hzn).1.2 c14
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q15 : Tb (F 15)∧Ok z F (3,27,27,48,70,15):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q27 hz hzn).1.1 (q27 hz hzn).1.1 (q27 hz hzn).1.2 (q27 hz hzn).1.2 c15
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q16 : Tb (F 16)∧Ok z F (4,15,15,70,115,16):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q15 hz hzn).1.1 (q15 hz hzn).1.1 (q15 hz hzn).1.2 (q15 hz hzn).1.2 c16
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q17 : Tb (F 17)∧Ok z F (5,16,16,115,209,17):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q16 hz hzn).1.1 (q16 hz hzn).1.1 (q16 hz hzn).1.2 (q16 hz hzn).1.2 c17
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q18 : Tb (F 18)∧Ok z F (6,11,17,209,435,18):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q11 hz hzn).1.1 (q17 hz hzn).1.1 (q11 hz hzn).1.2 (q17 hz hzn).1.2 c18
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q19 : Tb (F 19)∧Ok z F (7,12,18,435,1129,19):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q12 hz hzn).1.1 (q18 hz hzn).1.1 (q12 hz hzn).1.2 (q18 hz hzn).1.2 c19
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q20 : Tb (F 20)∧Ok z F (8,13,19,1129,4357,20):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q13 hz hzn).1.1 (q19 hz hzn).1.1 (q13 hz hzn).1.2 (q19 hz hzn).1.2 c20
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q21 : Tb (F 21)∧Ok z F (4,1,1,64,73,21):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q1 hz hzn).1.1 (q1 hz hzn).1.1 (q1 hz hzn).1.2 (q1 hz hzn).1.2 c21
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q22 : Tb (F 22)∧Ok z F (4,21,21,73,118,22):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q21 hz hzn).1.1 (q21 hz hzn).1.1 (q21 hz hzn).1.2 (q21 hz hzn).1.2 c22
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q23 : Tb (F 23)∧Ok z F (5,22,22,118,214,23):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q22 hz hzn).1.1 (q22 hz hzn).1.1 (q22 hz hzn).1.2 (q22 hz hzn).1.2 c23
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q24 : Tb (F 24)∧Ok z F (6,23,23,214,450,24):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q23 hz hzn).1.1 (q23 hz hzn).1.1 (q23 hz hzn).1.2 (q23 hz hzn).1.2 c24
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q25 : Tb (F 25)∧Ok z F (7,24,24,450,1204,25):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q24 hz hzn).1.1 (q24 hz hzn).1.1 (q24 hz hzn).1.2 (q24 hz hzn).1.2 c25
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q26 : Tb (F 26)∧Ok z F (8,25,25,1204,4959,26):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q25 hz hzn).1.1 (q25 hz hzn).1.1 (q25 hz hzn).1.2 (q25 hz hzn).1.2 c26
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q46 : Tb (F 46)∧Ok z F (3,43,43,81,479,46):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q43 hz hzn).1.1 (q43 hz hzn).1.1 (q43 hz hzn).1.2 (q43 hz hzn).1.2 c46
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q47 : Tb (F 47)∧Ok z F (7,46,46,479,1460,47):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q46 hz hzn).1.1 (q46 hz hzn).1.1 (q46 hz hzn).1.2 (q46 hz hzn).1.2 c47
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q48 : Tb (F 48)∧Ok z F (9,47,47,1460,3676,48):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q47 hz hzn).1.1 (q47 hz hzn).1.1 (q47 hz hzn).1.2 (q47 hz hzn).1.2 c48
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q49 : Tb (F 49)∧Ok z F (3,43,43,45,81,49):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q43 hz hzn).1.1 (q43 hz hzn).1.1 (q43 hz hzn).1.2 (q43 hz hzn).1.2 c49
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q50 : Tb (F 50)∧Ok z F (3,49,49,81,479,50):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q49 hz hzn).1.1 (q49 hz hzn).1.1 (q49 hz hzn).1.2 (q49 hz hzn).1.2 c50
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q51 : Tb (F 51)∧Ok z F (7,50,50,479,1460,51):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q50 hz hzn).1.1 (q50 hz hzn).1.1 (q50 hz hzn).1.2 (q50 hz hzn).1.2 c51
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem q52 : Tb (F 52)∧Ok z F (9,51,51,1460,3676,52):=by
 obtain ⟨h1,h2,h3,h4⟩:=full_ok hz hzn (q51 hz hzn).1.1 (q51 hz hzn).1.1 (q51 hz hzn).1.2 (q51 hz hzn).1.2 c52
 exact ⟨⟨h2,h3⟩,h1,Nat.le_of_ble_eq_true (by decide +kernel),h4⟩
theorem F_tb (k : ℕ) : Tb (F k)∨F k=[]:=by
 by_cases h : k ≤ 52
 · interval_cases k
   · exact .inl t0_tb
   · exact .inl (q1 hz hzn).1
   · exact .inl (q2 hz hzn).1
   · exact .inl (q3 hz hzn).1
   · exact .inl (q4 hz hzn).1
   · exact .inl (q5 hz hzn).1
   · exact .inl (q6 hz hzn).1
   · exact .inl (q7 hz hzn).1
   · exact .inl (q8 hz hzn).1
   · exact .inl (q9 hz hzn).1
   · exact .inl (q10 hz hzn).1
   · exact .inl (q11 hz hzn).1
   · exact .inl (q12 hz hzn).1
   · exact .inl (q13 hz hzn).1
   · exact .inl (q14 hz hzn).1
   · exact .inl (q15 hz hzn).1
   · exact .inl (q16 hz hzn).1
   · exact .inl (q17 hz hzn).1
   · exact .inl (q18 hz hzn).1
   · exact .inl (q19 hz hzn).1
   · exact .inl (q20 hz hzn).1
   · exact .inl (q21 hz hzn).1
   · exact .inl (q22 hz hzn).1
   · exact .inl (q23 hz hzn).1
   · exact .inl (q24 hz hzn).1
   · exact .inl (q25 hz hzn).1
   · exact .inl (q26 hz hzn).1
   · exact .inl (q27 hz hzn).1
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inr rfl
   · exact .inl (q43 hz hzn).1
   · exact .inl (q44 hz hzn).1
   · exact .inl (q45 hz hzn).1
   · exact .inl (q46 hz hzn).1
   · exact .inl (q47 hz hzn).1
   · exact .inl (q48 hz hzn).1
   · exact .inl (q49 hz hzn).1
   · exact .inl (q50 hz hzn).1
   · exact .inl (q51 hz hzn).1
   · exact .inl (q52 hz hzn).1
 · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_lt (not_le.1 h)
   right
   rw [show 52 + m + 1=m + 53 by omega]; rfl
theorem L_ok : ∀ e ∈ L,Ok z F e:=by
 simp only [L,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
 exact ⟨(q27 hz hzn).2,(q1 hz hzn).2,(q43 hz hzn).2,(q8 hz hzn).2,(q49 hz hzn).2,(q9 hz hzn).2,(q15 hz hzn).2,(q46 hz hzn).2,(q50 hz hzn).2,(q2 hz hzn).2,(q21 hz hzn).2,(q3 hz hzn).2,(q10 hz hzn).2,(q16 hz hzn).2,(q22 hz hzn).2,(q4 hz hzn).2,(q11 hz hzn).2,(q17 hz hzn).2,(q23 hz hzn).2,(q5 hz hzn).2,(q12 hz hzn).2,(q18 hz hzn).2,(q24 hz hzn).2,(q6 hz hzn).2,(q13 hz hzn).2,(q19 hz hzn).2,(q25 hz hzn).2,(q44 hz hzn).2,(q47 hz hzn).2,(q51 hz hzn).2,(q7 hz hzn).2,(q14 hz hzn).2,(q20 hz hzn).2,(q26 hz hzn).2,(q45 hz hzn).2,(q48 hz hzn).2,(q52 hz hzn).2⟩
end
theorem F_mon (k : ℕ) : Mon (F k):=by
 rcases F_tb sign_one sign_hi k with h | h
 · exact h.1
 · rw [h]; intro i hi; simp at hi
def fits (L : List Rl) (b i j C : ℕ) : Shp→ Bool
 | .tip _=>false
 | .join b' _ l r => b' == b && kind L l == some i && kind L r == some j && l.cap == r.cap && Nat.ble l.cap C
theorem fits_ok {L : List Rl} {b i j C : ℕ} {s : Shp} (h : fits L b i j C s=true) : ∃ n l r,s = .join b n l r∧kind L l=some i∧kind L r=some j∧l.cap=r.cap∧l.cap ≤ C:=by
  cases s with
  | tip r=>cases h
  | join b' n l r =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl,h1⟩,h2⟩,h3⟩,h4⟩:=h
    exact ⟨n,l,r,rfl,h1,h2,h3,Nat.le_of_ble_eq_true h4⟩
theorem fit0 : fits L (J 0).b 7 7 (J 0).C (Virtual.shape (Frozen.htShape 0))=true:=by
 rw [Virtual.exact_0]
 decide +kernel
theorem fit1 : fits L (J 1).b 14 20 (J 1).C (Virtual.shape (Frozen.htShape 1))=true:=by
 rw [Virtual.exact_1]
 decide +kernel
theorem fit2 : fits L (J 2).b 26 26 (J 2).C (Virtual.shape (Frozen.htShape 2))=true:=by
 rw [Virtual.exact_2]
 decide +kernel
theorem fit4 : fits L (J 4).b 45 45 (J 4).C (Virtual.shape (Frozen.ownerShape 4))=true:=by
 rw [Virtual.exact_4]
 decide +kernel
theorem fit5 : fits L (J 5).b 48 48 (J 5).C (Virtual.shape (Frozen.ownerShape 5))=true:=by
 rw [Virtual.exact_5]
 decide +kernel
theorem fit6 : fits L (J 6).b 52 52 (J 6).C (Virtual.shape (Frozen.ownerShape 6))=true:=by
 rw [Virtual.exact_6]
 decide +kernel
end A156.Tilt
end
section
namespace A156.Tilt
open A156.Flow A156.Sampling A156.P2 A156.Matcher
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
def priceCheck (r b h n d e : ℕ) : Prop :=
 (r * 2^b + pwU 0x1000031af0c2a2293 22 h) * d ≤
  n * pwL 0x1000031af0c2a227b 16 e * 2^b
noncomputable instance (r b h n d e : ℕ) : Decidable (priceCheck r b h n d e):=by
 unfold priceCheck
 infer_instance
theorem two_parts {v risk z : ℝ} {r b h n d e m : ℕ}
    (hz : 1 ≤ z)
    (hla : ((0x1000031af0c2a227b : ℕ) : ℝ) ≤ z * S)
    (hhi : z * S ≤ ((0x1000031af0c2a2293 : ℕ) : ℝ))
    (vle : v ≤ (r : ℝ) / S) (rle : risk ≤ 1/(2:ℝ)^b)
    (le : m ≤ h) (off : h < 2^22) (ep : e < 2^16)
    (dp : 0 < d) (ok : priceCheck r b h n d e) :
    v + risk * z^m ≤ ((n:ℝ) / d) * z^e:=by
  have s0 : (0:ℝ) < S:=by norm_num [S]
  have h0 : (0:ℝ) ≤ z:=zero_le_one.trans hz
  let U:=pwU 0x1000031af0c2a2293 22 h
  let L:=pwL 0x1000031af0c2a227b 16 e
  have hi : z^m ≤ (U:ℝ) / S :=
    (pow_le_pow_right₀ hz le).trans ((le_div_iff₀ s0).mpr (pwU_ge h0 hhi 22 h off))
  have lo : (L:ℝ) / S ≤ z^e:=(div_le_iff₀ s0).mpr (pwL_le h0 hla 16 e ep)
  have g : ((r:ℝ) * 2^b + U) * d ≤ (n:ℝ) * L * 2^b:=by
    unfold priceCheck at ok
    exact_mod_cast ok
  calc
    _ ≤ (r:ℝ) / S + (1 / (2:ℝ)^b) * (U / (S:ℝ)) :=
      add_le_add vle (mul_le_mul rle hi (pow_nonneg h0 _) (by positivity))
    _=((r:ℝ) * 2^b + U) / (2^b * S):=by field_simp
    _ ≤ ((n:ℝ) * L) / (d * S):=by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right g s0.le
    _=((n:ℝ)/d) * (L/(S:ℝ)):=(div_mul_div_comm _ _ _ _).symm
    _ ≤ _:=mul_le_mul_of_nonneg_left lo (by positivity)
theorem rate_of_check {l : Layer} {t : A156.Frozen.Tr} {nd : Node}
    {j : Jn} {b h n d e : ℕ}
    (good : MoU (project 120) Virtual.residue (accept l nd) (zSignHi : ℝ)
      (Virtual.shape t) ≤ (j.R : ℝ) / S)
    (rare : Virtual.fail t ≤ 1/2^b) (cap : t.hard + limit l ≤ h)
    (off : h < 2^22) (ep : e < 2^16) (dp : 0 < d)
    (sheet : a156Sr l=(n:ℚ)/d) (ok : priceCheck j.R b h n d e) :
    selectedRate l nd (zSignHi : ℝ) t ≤ ((a156Sr l * zSignHi ^ e : ℚ) : ℝ):=by
  rw [sheet,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Rat.cast_pow]
  exact two_parts sign_one sign_lo sign_hi good rare cap off ep dp ok
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
open A156.Flow A156.Sampling A156.Usable A156.P2 A156.Matcher
open A156.Frozen (ownerShape htShape ownerLog shorten)
open Finset BigOperators
attribute [local irreducible] ownerShape htShape zSignHi
theorem good_match {i a d : ℕ} {s : Shp} {l : Layer} (nd : Node)
    (mean : (J i).B=98689 * nUsable l)
    (hb : BalAt (project 120) Virtual.residue s)
    (hf : fits L (J i).b a d (J i).C s=true)
    (h : rtU 0x1000031af0c2a227b 0x1000031af0c2a2293 (J i) (F a) (F d)=true) :
    MoU (project 120) Virtual.residue (accept l nd) (zSignHi : ℝ) s ≤ (J i).R / S:=by
  have hA : (𝔼 v : Answer,if accept l nd v then (1 : ℝ) else 0) =
      ((J i).B : ℝ) / Tt:=by rw [mean,accept_mean]
  obtain ⟨n,left,right,hj,h1,h2,h3,h4⟩:=fits_ok hf
  rw [hj] at hb ⊢
  have k:=fun s k=>kind_ok (π := project 120) (res:=Virtual.residue) sign_one F rfl
    F_mon L (L_ok sign_one sign_hi) s k
  exact MoU_rt h sign_one sign_lo sign_hi hA hb.1 h3 h4 (F_mon a) (F_mon d)
    (k _ _ hb.2.1 h1) (k _ _ hb.2.2 h2)
theorem rate_0 (nd : Node) :
  selectedRate 1 nd (zSignHi : ℝ) (Frozen.htShape 0) ≤
   ((a156Sr 1 * zSignHi ^ (25001 : Nat) : ℚ) : ℝ):=by
 have hc : (Frozen.htShape 0).hard + limit 1 ≤ 1181624:=by
  rw [Wire.frozen_hard_shapes.1]
  decide +kernel
 have good:=good_match (i:=0) (a:=7) (d:=7) (l:=1) nd
  (by decide +kernel) Virtual.price_0.2.1 fit0 j0
 exact rate_of_check (j:=J 0) (b:=30) (h:=1181624) (n:=23624468861) (d:=20000000000)
  good Virtual.ideal_0 hc (by decide) (by decide) (by decide) (by decide +kernel)
  (by decide +kernel)
theorem rate_1 (nd : Node) :
  selectedRate 2 nd (zSignHi : ℝ) (Frozen.htShape 1) ≤
   ((a156Sr 2 * zSignHi ^ (25001 : Nat) : ℚ) : ℝ):=by
 have hc : (Frozen.htShape 1).hard + limit 2 ≤ 1263739:=by
  rw [Wire.frozen_hard_shapes.2.1]
  decide +kernel
 have good:=good_match (i:=1) (a:=14) (d:=20) (l:=2) nd
  (by decide +kernel) Virtual.price_1.2.1 fit1 j1
 exact rate_of_check (j:=J 1) (b:=34) (h:=1263739) (n:=29232920189) (d:=25000000000)
  good Virtual.ideal_1 hc (by decide) (by decide) (by decide) (by decide +kernel)
  (by decide +kernel)
theorem rate_2 (nd : Node) :
  selectedRate 3 nd (zSignHi : ℝ) (Frozen.htShape 2) ≤
   ((a156Sr 3 * zSignHi ^ (25001 : Nat) : ℚ) : ℝ):=by
 have hc : (Frozen.htShape 2).hard + limit 3 ≤ 1596184:=by
  rw [Wire.frozen_hard_shapes.2.2.1]
  decide +kernel
 have good:=good_match (i:=2) (a:=26) (d:=26) (l:=3) nd
  (by decide +kernel) Virtual.price_2.2.1 fit2 j2
 exact rate_of_check (j:=J 2) (b:=40) (h:=1596184) (n:=59061177889) (d:=50000000000)
  good Virtual.ideal_2 hc (by decide) (by decide) (by decide) (by decide +kernel)
  (by decide +kernel)
theorem rate_4 (nd : Node) :
  selectedRate 0 nd (zSignHi : ℝ) (Frozen.ownerShape 4) ≤
   ((a156Sr 0 * zSignHi ^ (23521 : Nat) : ℚ) : ℝ):=by
 have hc : (Frozen.ownerShape 4).hard + limit 0 ≤ 873655:=by
  rw [Wire.frozen_hard_shapes.2.2.2.2.1]
  decide +kernel
 have good:=good_match (i:=4) (a:=45) (d:=45) (l:=0) nd
  (by decide +kernel) Virtual.price_4.2.1 fit4 j4
 exact rate_of_check (j:=J 4) (b:=27) (h:=873655) (n:=113451292537) (d:=100000000000)
  good Virtual.ideal_4 hc (by decide) (by decide) (by decide) (by decide +kernel)
  (by decide +kernel)
theorem rate_5 (nd : Node) :
  selectedRate 0 nd (zSignHi : ℝ) (Frozen.ownerShape 5) ≤
   ((a156Sr 0 * zSignHi ^ (24284 : Nat) : ℚ) : ℝ):=by
 have hc : (Frozen.ownerShape 5).hard + limit 0 ≤ 873655:=by
  rw [Wire.frozen_hard_shapes.2.2.2.2.2.1]
  decide +kernel
 have good:=good_match (i:=5) (a:=48) (d:=48) (l:=0) nd
  (by decide +kernel) Virtual.price_5.2.1 fit5 j5
 exact rate_of_check (j:=J 5) (b:=26) (h:=873655) (n:=113451292537) (d:=100000000000)
  good Virtual.ideal_5 hc (by decide) (by decide) (by decide) (by decide +kernel)
  (by decide +kernel)
theorem rate_6 (nd : Node) :
  selectedRate 0 nd (zSignHi : ℝ) (Frozen.ownerShape 6) ≤
   ((a156Sr 0 * zSignHi ^ (25001 : Nat) : ℚ) : ℝ):=by
 have hc : (Frozen.ownerShape 6).hard + limit 0 ≤ 873655:=by
  rw [Wire.frozen_hard_shapes.2.2.2.2.2.2]
  decide +kernel
 have good:=good_match (i:=6) (a:=52) (d:=52) (l:=0) nd
  (by decide +kernel) Virtual.price_6.2.1 fit6 j6
 exact rate_of_check (j:=J 6) (b:=25) (h:=873655) (n:=113451292537) (d:=100000000000)
  good Virtual.ideal_6 hc (by decide) (by decide) (by decide) (by decide +kernel)
  (by decide +kernel)
theorem owner_rate (p : Position) (nd : Node) :
   selectedRate 0 nd (zSignHi : ℝ) (ownerShape (ownerLog p)) ≤
     ((a156Sr 0 * zSignHi ^ a156FtsSearchExp (shClass p) : ℚ) : ℝ):=by
 have cases : (ownerLog p=4∧shClass p=0)∨(ownerLog p=5∧shClass p=1) ∨
     (ownerLog p=6∧shClass p=2):=by
   unfold ownerLog shorten shClass
   simp only [Frozen.deep]
   split_ifs <;> omega
 rcases cases with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
 · rw [h,k]; exact rate_4 nd
 · rw [h,k]; exact rate_5 nd
 · rw [h,k]; exact rate_6 nd
theorem tree_rate (v : Fin 3) (nd : Node) :
   selectedRate ⟨v.val+1,by omega⟩ nd (zSignHi : ℝ) (htShape v.val) ≤
     ((a156Sr ⟨v.val+1,by omega⟩ * zSignHi ^ a156TreeSearchExp v : ℚ) : ℝ):=by
 fin_cases v
 · exact rate_0 nd
 · exact rate_1 nd
 · exact rate_2 nd
end A156.Tilt
end
section
noncomputable section
namespace A156.OracleCost
open A156.Flow A156.Sampling A156.Paid A156.Frequency
open A156.Frozen (topMatch)
open A156.P2 A156.P2.Hard
open A156.P2.FreshFail (frozen_fts_fresh_fail frozen_tree_fresh_fail)
open A156.Matcher (OwnerNumber TreeNumber)
attribute [local irreducible] topMatch zSignHi
theorem owner_checked (p : Position) (nd : Node) : OwnerNumber p nd :=
 Tilt.owner_rate p nd
theorem tree_checked (v : Fin 3) (nd : Node) : TreeNumber v nd :=
 Tilt.tree_rate v nd
theorem signer_of_top (sk : Secret) (m : Message)
  (top : ∀ rows xs,(∀ q,(flowQueryLayout1 sk m).isTopQ q→ Balanced xs q)→
   mgfLe zSignHi (topMatch rows).run xs (zSignHi ^ (a156RowBlocks 0 - 390679))) :
  FrozenSignerStochasticPremises sk m :=
 Matcher.compose sk m owner_checked tree_checked top
  (frozen_fts_fresh_fail sk m) (frozen_tree_fresh_fail sk m)
end A156.OracleCost
end
end
section
noncomputable section
namespace A156.TopMgf
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling
open A156.Support A156.Supply A156.Frozen A156.Detach A156.Paid
open A156.P2 A156.P2.Wire A156.P2.Hard A156.TopSep A156.Virtual
open ShrincsGolfCandidate.Match
open scoped Classical
attribute [local irreducible] Frozen.choose topMatch
theorem treeAsk_top_mem_privTop (j r n : Nat) (x y : Node) :
  treeAsk 3 0 j r n x y ∈ privTop:=by
 rw [mem_privTop_iff]
 unfold treeAsk
 refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
 simp [circuit_kind,circuit_layer,circuit_tree]
theorem htShape3_is_join :
   ∃ tl tr,Frozen.htShape 3 = .join 16 1 tl tr :=
 ⟨Frozen.shape 3 (Frozen.deep 3 / 2) 7 1 0,
  Frozen.shape 3 (Frozen.deep 3 / 2) 7 1 1,rfl⟩
theorem topMatch_lazy_of_goodn (rows : List Node) (h : World)
  (hG : Goodn (project 120) residue (shape (Frozen.htShape 3))
   (orcT h (treeCtx 3 0 rows) (treeAsk 3 0) (Frozen.htShape 3) (Frozen.ht 3) 0).1) :
  (Frozen.eval h (topMatch rows)).isSome=true ∧
  blocks (play h (topMatch rows).run).1 ≤
   lzy (project 120) residue (shape (Frozen.htShape 3)) 1
    (orcT h (treeCtx 3 0 rows) (treeAsk 3 0) (Frozen.htShape 3) (Frozen.ht 3) 0).1:=by
 obtain ⟨tl,tr,heq⟩:=htShape3_is_join
 have hwf:=price_3.1
 rw [topMatch]
 rw [heq] at hwf hG ⊢
 exact searchM_lazy_of_goodn h (treeCtx 3 0 rows) (treeAsk 3 0)
  (tree_rep 3 0 rows) (treeCtx_ask_blocks 3 0 rows h) hwf hG
theorem topMgfSignCanonical_unconditional (z₀ : World) :
  TopMgfSignCanonical z₀ :=
 allTables_orcT_mgf_le_total_moment privTop z₀ (treeCtx 3 0 [])
  (tree_faithful 3 0) (tree_fit 3) treeAsk_top_mem_privTop
  zSignHi zSignHi_ge_one (topMatch []).run 120000
  0x7c3cc70066000000000000067 (zSignHi ^ (a156RowBlocks 0 - 390679))
  price_3
  (fun g _ hG=>(topMatch_lazy_of_goodn [] g hG).2)
  (fun g _=>topMatch_blocks_le_hard [] g)
  top_sign_numeric
theorem topMgfKeyCanonical_unconditional (z₀ : World) :
  TopMgfKeyCanonical z₀ :=
 allTables_orcT_mgf_le_total_moment privTop z₀ (treeCtx 3 0 [])
  (tree_faithful 3 0) (tree_fit 3) treeAsk_top_mem_privTop
  zKeyHi zKeyHi_ge_one (topMatch []).run 120000
  0x7c3cc70066000000000000067 (zKeyHi ^ (KEYGEN_TOP_BLOCKS - 390679))
  price_3
  (fun g _ hG=>(topMatch_lazy_of_goodn [] g hG).2)
  (fun g _=>topMatch_blocks_le_hard [] g)
  top_key_numeric
theorem topMatch_mgf_unconditional (sk : Secret) (msg : Message)
  (rows : List Node) (xs : List World)
  (hbal : ∀ q,(flowQueryLayout1 sk msg).isTopQ q→ Balanced xs q) :
  mgfLe zSignHi (topMatch rows).run xs (zSignHi ^ (a156RowBlocks 0 - 390679)) :=
 topMatch_mgf_of_canonical sk msg (topMgfSignCanonical_unconditional (fun _=>0)) rows xs hbal
theorem frozenKeygenPremises1_unconditional (sk : Secret) :
  FrozenKeygenPremises1 sk :=
 frozenKeygenPremises1_of_canonical sk (topMgfKeyCanonical_unconditional (fun _=>0))
end A156.TopMgf
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Frequency A156.Supply
open ShrincsGolfCandidate.Match (pr)
open ShrincsGolfCandidate.Match.Shp (Orc)
def TopDomain (S : List Query) : Prop :=
 ∀ q,q ∈ S ↔ q.1=0∧Detach.tag q=0∧kindOf q=3∧layerOf q=3∧treeOf q=0
open scoped Classical in
def topCells : List Query :=
 oneBlocks.filter fun q=>decide
  (q.1=0∧Detach.tag q=0∧kindOf q=3∧layerOf q=3∧treeOf q=0)
theorem top_private {S : List Query} (scope : TopDomain S)
    (k i n : Nat) (x y : Node) : treeAsk 3 0 k i n x y ∈ S:=by
  apply (scope _).mpr
  unfold treeAsk
  refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
  simp only [circuit_kind,circuit_layer,circuit_tree]
  exact ⟨by decide,by decide,trivial⟩
theorem top_mass (z : World) (rs : List Node) {S : List Query}
    (scope : TopDomain S)
    (P : Orc Node Answer (shape (Frozen.htShape 3))→ Prop) :
    let xs:=Support.allTables z S
    (mass xs (fun h=>P (orcT h (Frozen.treeCtx 3 0 rs)
      (treeAsk 3 0) (Frozen.htShape 3) (Frozen.ht 3) 0).1) : ℝ) =
      xs.length * pr P :=
  top_mass_of z rs (top_private scope) P
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Frequency A156.Support
open A156.Frozen (eval topMatch htShape)
open ShrincsGolfCandidate.Match (Fulln scan)
theorem top_physical_law (z : World) (rows : List Node)
  {S : List Query} (scope : TopDomain S) :
  Law (allTables z S) (htShape 3) (topPhysical rows) :=
 top_mass z rows scope
theorem miss_bound {α β : Type} (xs : List α) (f : α → Option β)
    (good : α → Prop) (ok : ∀ x,good x→ (f x).isSome=true)
    (rare : 2^133 * mass xs (fun x => ¬ good x) ≤ xs.length) :
    2^133 * mass xs (fun x=>f x=none) ≤ xs.length:=by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) rare
  apply List.countP_mono_left
  intro x _
  simp only [decide_eq_true_eq]
  intro missing valid
  have hit:=ok x valid
  rw [missing] at hit
  contradiction
theorem top_bound (z : World) (rows : List Node) {S : List Query} (scope : TopDomain S) :
    2^133 * mass (allTables z S) (fun g=>eval g (topMatch rows)=none) ≤
      (allTables z S).length :=
  miss_bound (allTables z S) (fun g=>eval g (topMatch rows))
    (fun g=>Fulln (scan (project 120) residue) (shape (htShape 3)) (topPhysical rows g))
    (fun g=>top_success g rows)
    (rare_top (top_physical_law z rows scope) (scan (project 120) residue))
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Frequency A156.Support A156.Supply
open A156.TopSep A156.Frozen
theorem top_balanced (pack : Packer) (sk : Secret) {xs : List World}
    (bal : ∀ q ∈ privTop,Balanced xs q) :
    2^133 * mass xs (Shared.topError pack sk) ≤ xs.length:=by
  simpa only [Nat.one_mul] using
    mass_le_of_balanced bal (Shared.topError pack sk) (2^133) 1 (fun g₀ _=>by
      rw [Nat.one_mul]
      let rows₀ := (play g₀ (topRows (seedOf sk))).2
      have same : ∀ g ∈ allTables g₀ privTop,Shared.topError pack sk g ↔
          eval g (topMatch rows₀)=none:=by
        intro g hg
        have eq : AgreeOutside privTop g₀ g:=(complete g₀ privTop g).mp hg
        rw [shared_topError_iff_topMatch_none pack sk g,topRows_eq_outside_top eq (seedOf sk)]
      rw [mass_congr_mem _ same]
      exact top_bound g₀ rows₀ mem_privTop_iff)
theorem shared_top (pack : Packer) (sk : Secret) (u : Verifier) (z : World) :
  2^133 * mass (Shared.worlds pack sk u z) (Shared.topError pack sk) ≤
   (Shared.worlds pack sk u z).length :=
 top_balanced pack sk (fun _ hq=>Support.balanced z (privTop_subset_cells pack sk u hq))
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Frequency A156.Supply A156.Support
open A156.Frozen (verifier generate signFull)
open A156.Shared (worlds works topError)
attribute [local irreducible] Frozen.Wire.pack verifier signFull generate inspectBytes play
 worlds works topError
theorem combine_counts {f t m r j n : Nat} (hs : f ≤ t + m + (r + j))
    (ht : 2^133 * t ≤ n) (hm : 2^148 * m ≤ n) (hr : 2^300 * r ≤ n)
    (hj : 2^146 * j ≤ n) :
    2^300 * f ≤ (2^167 + 2^152 + (1 + 2^154)) * n:=by
  have t' := Nat.mul_le_mul_left (2^167) ht
  have m' := Nat.mul_le_mul_left (2^152) hm
  have j' := Nat.mul_le_mul_left (2^154) hj
  rw [← Nat.mul_assoc, ← Nat.pow_add] at t' m' j'
  have s:=Nat.mul_le_mul_left (2^300) hs
  simp only [Nat.mul_add] at s
  simp only [Nat.add_mul,Nat.one_mul]
  exact s.trans (Nat.add_le_add (Nat.add_le_add t' m') (Nat.add_le_add hr j'))
theorem frozen_joint (sk : Secret) (z : World) :
  let xs:=worlds Frozen.Wire.pack sk verifier z
  0 < xs.length ∧
  2^300 * mass xs (fun g => ¬ works Frozen.Wire.pack sk verifier g) ≤
   (2^167 + 2^152 + (1 + 2^154)) * xs.length:=by
 obtain ⟨a⟩:=Census.exists_atlas
 have layer:=concrete_sameLayer Frozen.Wire.pack sk verifier z a
 obtain ⟨s,m,r,j⟩:=shared_pieces_of_sameLayer Frozen.Wire.pack sk verifier z a layer
  (fun g _ _=>Shared.frozen_honest sk g)
 exact ⟨Shared.nonempty _ _ _ _,combine_counts s (shared_top _ _ _ _) m r j⟩
theorem frozen_strong (sk : Secret) (z : World) :
  let xs:=worlds Frozen.Wire.pack sk verifier z
  2^132 * mass xs (fun g => ¬ works Frozen.Wire.pack sk verifier g) ≤ xs.length:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 168)
 rw [← Nat.mul_assoc,← Nat.pow_add]
 exact (frozen_joint sk z).2.trans (Nat.mul_le_mul_right _ (by decide +kernel))
end A156.Virtual
end
end

