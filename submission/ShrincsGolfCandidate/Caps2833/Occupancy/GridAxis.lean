import ShrincsGolfCandidate.Caps2833.Occupancy.GridSweep

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open F5Caps2833.Occupancy.Prefix
set_option autoImplicit false
set_option maxHeartbeats 1200000

def index (b D z c rem:Nat) := b*D*z + (b*c+rem)
def lineValue (b D span:Nat) (f:Nat→Nat) (i:Nat) :=
 window (fun k=>f (index b D (i/(b*D)) k (i%b))) span (i/b%D)

private theorem inner_lt (b D c rem:Nat) (hc:c<D) (hr:rem<b) : b*c+rem<b*D := by
   calc _<b*c+b:=Nat.add_lt_add_left hr _
        _=b*(c+1):=by ring
        _≤b*D:=Nat.mul_le_mul_left b hc

private theorem index_fields (b D z c rem:Nat) (hb:0<b) (hD:0<D) (hc:c<D) (hr:rem<b) :
 let i:=index b D z c rem
 i/(b*D)=z ∧ i%(b*D)=b*c+rem ∧ i/b%D=c ∧ i%b=rem := by
   dsimp only
   have hh:=inner_lt b D c rem hc hr
   have eq:index b D z c rem=b*(D*z+c)+rem:=by unfold index;ring
   have rest:index b D z c rem/(b*D)=z := by
      unfold index;rw [Nat.mul_add_div (Nat.mul_pos hb hD),Nat.div_eq_of_lt hh,Nat.add_zero]
   have lane:index b D z c rem%(b*D)=b*c+rem:=by
      unfold index;rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hh]
   rw [eq,Nat.mul_add_div hb,Nat.div_eq_of_lt hr,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hc,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]
   exact ⟨eq ▸ rest,eq ▸ lane,rfl,rfl⟩

private theorem index_rebuild (b D i:Nat) : index b D (i/(b*D)) (i/b%D) (i%b)=i := by
   have e:=Nat.mod_add_div (i/b) D
   have f:=Nat.mod_add_div i b
   rw [←Nat.div_div_eq_div_mul]
   unfold index
   calc _=i%b+b*(i/b%D+D*(i/b/D)):=by ring
        _=_:=by rw [e,f]

theorem line_at (b D span z c t:Nat) (f:Nat→Nat) (hb:0<b) (hD:0<D) (hc:c<D) (ht:t<b) :
 lineValue b D span f (index b D z c t)=window (fun k=>f (index b D z k t)) span c := by
   obtain ⟨z',_,c',t'⟩:=index_fields b D z c t hb hD hc ht
   unfold lineValue;rw [z',c',t']

theorem line_one (b D i:Nat) (f:Nat→Nat) : lineValue b D 1 f i=f i := by
  simp [lineValue,window,index_rebuild]

theorem stage_double (b D h n:Nat) (hb:0<b) (hD:0<D) (hh:h≤D) (f:Nat→Nat)
 (small:∀i<b*D*n,lineValue b D h f i<2^17) :
 stage (b*D*n) (enc (2^17) (b*D*n) (lineValue b D h f)) (b,D,h) =
 enc (2^17) (b*D*n) (lineValue b D (2*h) f) := by
   rw [stage_flat b D h n hb hD hh _ small]
   apply enc_congr;intro i _
   let z:=i/(b*D)
   let c:=i/b%D
   let t:=i%b
   have hc:c<D:=Nat.mod_lt _ hD
   have ht:t<b:=Nat.mod_lt _ hb
   have rep:i=index b D z c t:=(index_rebuild ..).symm
   rw [rep,line_at b D h _ _ _ _ hb hD hc ht,line_at b D (2*h) _ _ _ _ hb hD hc ht,doubled]
   apply congrArg (fun x:Nat=>window (fun k=>f (index b D z k t)) h c+x)
   have lane: index b D z c t%(b*D)=b*c+t:=(index_fields b D z c t hb hD hc ht).2.1
   rw [lane]
   by_cases e:h≤c
   · have le:b*h≤b*c+t:=(Nat.mul_le_mul_left _ e).trans (Nat.le_add_right _ _)
     have remain:index b D z c t-b*h=index b D z (c-h) t := by
        have u:b*c=b*(c-h)+b*h:= by rw [←Nat.mul_add,Nat.sub_add_cancel e]
        unfold index;rw [u];omega
     rw [if_pos le,if_pos e,remain,line_at b D h _ _ _ _ hb hD (lt_of_le_of_lt (Nat.sub_le _ _) hc) ht]
   · have le:¬b*h≤b*c+t:=Nat.not_le_of_lt (inner_lt b h c t (Nat.lt_of_not_ge e) ht)
     rw [if_neg le,if_neg e]
#print axioms stage_double
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open F5Caps2833.Occupancy.Prefix
set_option autoImplicit false
set_option maxHeartbeats 1300000
def passes (b D k:Nat):List (Nat×Nat×Nat) :=
 (List.range k).filterMap (fun j=>if 2^j<D then some (b,D,2^j) else none)
private theorem passed (b D h i:Nat) (f:Nat→Nat) (hd:0<D) (hD:D≤h) :
 lineValue b D (2*h) f i=lineValue b D h f i := by
   unfold lineValue
   rw [doubled,if_neg (by have := Nat.mod_lt (i/b) hd;omega),Nat.add_zero]

theorem complete_axis (b D n k:Nat) (f:Nat→Nat) (hb:0<b) (hD:0<D)
 (small:∀t<k,∀i<b*D*n,lineValue b D (2^t) f i<2^17) :
 (passes b D k).foldl (stage (b*D*n)) (enc (2^17) (b*D*n) f)=
 enc (2^17) (b*D*n) (lineValue b D (2^k) f) := by
   induction k with
   | zero=>
     change enc _ _ f=enc _ _ (lineValue b D 1 f)
     apply enc_congr;intro i _;exact (line_one b D i f).symm
   | succ k ih=>
     have old:=ih (fun t ht=>small t (by omega))
     have more:passes b D (k+1)=passes b D k ++ (if 2^k<D then [(b,D,2^k)] else []) := by
       by_cases e:2^k<D <;> simp [passes,List.range_succ,e]
     rw [more,List.foldl_append,old,show 2^(k+1)=2*2^k by rw [pow_succ']]
     by_cases act:2^k<D
     · rw [if_pos act]
       exact stage_double b D _ n hb hD act.le f (small k (by omega))
     · rw [if_neg act];change enc _ _ _=enc _ _ _
       apply enc_congr;intro i _;exact (passed b D (2^k) i f hD (Nat.le_of_not_gt act)).symm

/-- Prefix summation along all coordinates in axis order, before packing into 17-bit lanes. -/
def prefixAxes (b:Nat) (f:Nat→Nat) : List Nat→Nat→Nat
 | []=>f
 | d::ds=>prefixAxes (b*d) (lineValue b d 64 f) ds

def axisBounds (b:Nat) (f:Nat→Nat) : List Nat→Prop
 | []=>True
 | d::ds=>0<d ∧ (∀t<6,∀i<b*d*ds.prod,lineValue b d (2^t) f i<2^17) ∧
              axisBounds (b*d) (lineValue b d 64 f) ds

theorem packed_axes (b:Nat) (dims:List Nat) (f:Nat→Nat) (hb:0<b) (small:axisBounds b f dims) :
 (geometry b 6 dims).foldl (stage (b*dims.prod)) (enc (2^17) (b*dims.prod) f)=
 enc (2^17) (b*dims.prod) (prefixAxes b f dims) := by
   induction dims generalizing b f with
   | nil=>rfl
   | cons D ds ih=>
     obtain ⟨hd,hk,ht⟩:=small
     simp only [geometry,List.foldl_append,List.prod_cons,←Nat.mul_assoc,prefixAxes]
     change (geometry (b*D) 6 ds).foldl _ ((passes b D 6).foldl _ _)=_
     rw [complete_axis b D ds.prod 6 f hb hd hk]
     exact ih (b*D) (lineValue b D 64 f) (Nat.mul_pos hb hd) ht
#print axioms complete_axis
#print axioms packed_axes
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
open scoped BigOperators
open F5Caps2833.Occupancy.Prefix
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

private theorem point_window (D z c span x v:Nat) (hd:0<D) (hc:c<D) :
 window (fun k=>if x=D*z+k then v else 0) span c =
 if x/D=z ∧ x%D≤c ∧ c-x%D<span then v else 0 := by
   have scatter (k:Nat) (hk:k≤c) (e:x=D*z+(c-k)) :
    x/D=z ∧ x%D=c-k := by
      have sm:c-k<D:=lt_of_le_of_lt (Nat.sub_le _ _) hc
      rw [e,Nat.mul_add_div hd,Nat.div_eq_of_lt sm,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt sm]
      exact ⟨rfl,rfl⟩
   unfold window
   by_cases e:x/D=z ∧ x%D≤c ∧ c-x%D<span
   · rw [if_pos e,Finset.sum_eq_single (c-x%D)]
     · have xeq:x=D*z+x%D:=by rw [←e.1,Nat.add_comm,Nat.mod_add_div]
       rw [if_pos (Nat.sub_le _ _)]
       change (if x=D*z+(c-(c-x%D)) then v else 0)=v
       rw [Nat.sub_sub_self e.2.1,if_pos xeq]
     · intro k hk ne;by_cases small:k≤c
       · rw [if_pos small];apply if_neg;intro q
         have v':=scatter k small q;exact ne (by omega)
       · exact if_neg small
     · intro bad;exact False.elim (bad (Finset.mem_range.mpr e.2.2))
   · rw [if_neg e];apply Finset.sum_eq_zero;intro k hk
     by_cases small:k≤c
     · rw [if_pos small];apply if_neg;intro q
       obtain ⟨hx,hy⟩:=scatter k small q
       exact e ⟨hx,hy ▸ Nat.sub_le _ _,by have := Finset.mem_range.mp hk;omega⟩
     · exact if_neg small

def atomHist {W:Type} [Fintype W] (b:Nat) (weight key:W→Nat) (P:W→Nat→Prop) (i:Nat):Nat :=
 ∑w,if key w/b=i/b ∧ P w (i%b) then weight w else 0
private theorem atom_at {W:Type} [Fintype W] (b D z k t:Nat) (hb:0<b) (ht:t<b)
 (wt key:W→Nat) (P:W→Nat→Prop) :
 atomHist b wt key P (index b D z k t) =
 ∑w,if key w/b=D*z+k then (if P w t then wt w else 0) else 0 := by
   have eq:index b D z k t=b*(D*z+k)+t:=by unfold index;ring
   unfold atomHist;rw [eq,Nat.mul_add_div hb,Nat.div_eq_of_lt ht,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
   apply Finset.sum_congr rfl;intro w _
   by_cases h:key w/b=D*z+k <;> simp only [h,true_and,false_and,↓reduceIte]

theorem line_atoms {W:Type} [Fintype W] (b D z c t h:Nat) (hb:0<b) (hd:0<D) (ht:t<b) (hc:c<D)
 (wt key:W→Nat) (P:W→Nat→Prop) :
 lineValue b D h (atomHist b wt key P) (index b D z c t)=
 ∑w,if key w/(b*D)=z ∧ P w t ∧ (key w/b)%D≤c ∧ c-(key w/b)%D<h then wt w else 0 := by
   rw [line_at b D h _ _ _ _ hb hd hc ht]
   calc _=∑w,window (fun k=>if key w/b=D*z+k then (if P w t then wt w else 0) else 0) h c := by
             unfold window
             rw [Finset.sum_comm]
             apply Finset.sum_congr rfl;intro k _
             by_cases sm:k≤c
             · simp only [if_pos sm];exact atom_at b D z (c-k) t hb ht wt key P
             · simp only [if_neg sm,Finset.sum_const_zero]
        _=_:=by
          apply Finset.sum_congr rfl;intro w _
          rw [point_window D z c h _ _ hd hc,Nat.div_div_eq_div_mul]
          by_cases q:key w/(b*D)=z ∧ (key w/b)%D≤c ∧ c-(key w/b)%D<h <;> by_cases e:P w t <;>
            simp_all only [true_and,false_and,and_false,↓reduceIte]

#print axioms line_atoms
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
def nextPred {W:Type} (b D:Nat) (key:W→Nat) (P:W→Nat→Prop) (w:W) (x:Nat) :=
 P w (x%b) ∧ (key w/b)%D≤x/b
private theorem every_index (b D i:Nat) :
 index b D (i/(b*D)) (i/b%D) (i%b)=i := by
   unfold index;rw [←Nat.div_div_eq_div_mul]
   calc _=i%b+b*(i/b%D+D*(i/b/D)):=by ring
        _=_:=by rw [Nat.mod_add_div,Nat.mod_add_div]

private theorem clip_bound {W:Type} [Fintype W] (b D h:Nat) (hb:0<b) (hd:0<D)
 (wt key:W→Nat) (P:W→Nat→Prop) (i:Nat) :
 lineValue b D h (atomHist b wt key P) i ≤∑w,wt w := by
   rw [←every_index b D i,line_atoms b D _ _ _ h hb hd (Nat.mod_lt _ hb) (Nat.mod_lt _ hd)]
   apply Finset.sum_le_sum;intro w _
   split <;> omega
theorem axis_measures {W:Type} [Fintype W] (b D:Nat) (hb:0<b) (hd:0<D) (hD:D≤64)
 (wt key:W→Nat) (P:W→Nat→Prop) :
 lineValue b D 64 (atomHist b wt key P)=atomHist (b*D) wt key (nextPred b D key P) := by
   funext i
   let z:=i/(b*D)
   let c:=i/b%D
   let t:=i%b
   have ht:t<b:=Nat.mod_lt _ hb
   have hc:c<D:=Nat.mod_lt _ hd
   rw [show i=index b D z c t from (every_index b D i).symm,line_atoms b D _ _ _ 64 hb hd ht hc]
   have hh:b*c+t<b*D:=by
     calc _<b*c+b:=Nat.add_lt_add_left ht _
          _=b*(c+1):=by ring
          _≤b*D:=Nat.mul_le_mul_left b hc
   unfold atomHist nextPred index
   rw [Nat.mul_add_div (Nat.mul_pos hb hd),Nat.div_eq_of_lt hh,Nat.add_zero,
     Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hh,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht,
     Nat.mul_add_div hb,Nat.div_eq_of_lt ht,Nat.add_zero]
   apply Finset.sum_congr rfl;intro w _
   have ok:c-key w/b%D<64:=lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le hc hD)
   simp only [ok,and_true]
   by_cases e:key w/(b*D)=z ∧ P w t ∧ key w/b%D≤c <;> simp only [e,↓reduceIte]

def finalPred {W:Type} (key:W→Nat) : Nat→List Nat→(W→Nat→Prop)→W→Nat→Prop
| _,[],P=>P
| b,D::ds,P=>finalPred key (b*D) ds (nextPred b D key P)

theorem weighted_grid {W:Type} [Fintype W] (b:Nat) (dims:List Nat) (hb:0<b)
 (valid:∀D∈dims,0<D ∧ D≤64) (wt key:W→Nat) (P:W→Nat→Prop) (mass:(∑w,wt w)<2^17) :
 (geometry b 6 dims).foldl (stage (b*dims.prod)) (enc (2^17) (b*dims.prod) (atomHist b wt key P))=
 enc (2^17) (b*dims.prod) (atomHist (b*dims.prod) wt key (finalPred key b dims P)) := by
   induction dims generalizing b P with
   | nil=>simp [geometry,finalPred]
   | cons D ds ih=>
     have hd:=valid D List.mem_cons_self
     have tail:=fun k (hk:k∈ds)=>valid k (List.mem_cons_of_mem _ hk)
     simp only [geometry,List.foldl_append,List.prod_cons,←Nat.mul_assoc,finalPred]
     change (geometry (b*D) 6 ds).foldl _ ((passes b D 6).foldl _ _)=_
     rw [complete_axis b D ds.prod 6 _ hb hd.1 (fun t _ i _=>(clip_bound b D (2^t) hb hd.1 wt key P i).trans_lt mass)]
     rw [show 2^6=64 from rfl,axis_measures b D hb hd.1 hd.2]
     exact ih (b*D) (Nat.mul_pos hb hd.1) tail (nextPred b D key P)
#print axioms axis_measures
#print axioms weighted_grid
end
end F5Caps2833.Occupancy.Grid
end
