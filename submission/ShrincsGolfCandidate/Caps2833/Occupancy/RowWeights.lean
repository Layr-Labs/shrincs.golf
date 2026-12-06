import ShrincsGolfCandidate.F5_2871.OccLocal
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds
import ShrincsGolfCandidate.Caps2833.Occupancy.GridAxis
import ShrincsGolfCandidate.Caps2833.Occupancy.Kronecker
import ShrincsGolfCandidate.Caps2833.Forest.DigitFacts
import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J7

set_option Elab.async false

section

namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccLocal
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

variable {N W K : Type*} [Fintype N] [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
def frequency (word : N→W) (w : W) := (Finset.univ.filter fun i => word i=w).card

/-- All unranked outcomes, including absent words and repetitions, with their actual weights. -/
theorem by_frequency (word : N→W) (f : W→ℤ) :
    (∑ r, f (word r)) = ∑ w, (frequency word w : ℤ)*f w := by
  rw [←Finset.sum_fiberwise_of_maps_to (g:=word) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)]
  apply Finset.sum_congr rfl;intro w _
  rw [Finset.sum_congr rfl (fun i hi=>by rw [(Finset.mem_filter.mp hi).2]),Finset.sum_const,nsmul_eq_mul]
  rfl

/-- A mask's miss count with the donor rank drawn uniformly from its actual raw band. -/
theorem miss_frequency (word : N→W) (a : W→K→Prop) (s : Finset K) :
    ((allMiss (fun i => a (word i)) s).card : ℤ) =
     ∑ w, (frequency word w : ℤ) * (if ∀j∈s, ¬a w j then 1 else 0) := by
  rw [←by_frequency word (fun w => if ∀j∈s, ¬a w j then 1 else 0),Finset.sum_boole]
  rfl

/-- Exact ordinary-row coverage counts. The target and all same/other-word donors are sampled
independently from the actual raw-rank band. The external group only contributes candidate
children. Its coverage test can depend jointly on every such child. -/
theorem ordinary_count (H O U E : Type*) [Fintype H] [Fintype O] [Fintype U] [Fintype E]
    (word : N→W) (hit : W→W→K→Prop) (other : W→E×W→K→Prop) (cross : (U→E)→K→Prop) :
    (∑ r : N, ((jointGames3 H O U N (E×N) E (fun n=>hit (word r) (word n))
      (fun p=>other (word r) (p.1,word p.2)) cross).card:ℤ)) =
    ∑ w, (frequency word w:ℤ) * ∑ s ∈ (Finset.univ:Finset K).powerset,
       (-1:ℤ)^s.card * ((∑ v, (frequency word v:ℤ)*(if ∀j∈s, ¬hit w v j then 1 else 0))^Fintype.card H *
       ((allMiss (fun p : E×N => other w (p.1,word p.2)) s).card:ℤ)^Fintype.card O *
       ((Finset.univ.filter (fun f:U→E => ∀j∈s, ¬cross f j)).card:ℤ)) := by
  rw [by_frequency word (fun w => ((jointGames3 H O U N (E×N) E (fun n=>hit w (word n))
      (fun p=>other w (p.1,word p.2)) cross).card:ℤ))]
  simp only [jointGames3_card,miss_frequency]

/-- Guarded rounds have no external-child case. The guard can be hit only on the same leaf. -/
theorem guarded_count (H O E : Type*) [Fintype H] [Fintype O] [Fintype E]
    (word : N→W) (hit : W→W→K→Prop) (other : W→E×W→K→Prop) :
    (∑ r : N, ((jointGames H O N (E×N) (fun n=>hit (word r) (word n))
      (fun p=>other (word r) (p.1,word p.2))).card:ℤ)) =
    ∑ w, (frequency word w:ℤ) * ∑ s ∈ (Finset.univ:Finset K).powerset,
       (-1:ℤ)^s.card * ((∑ v, (frequency word v:ℤ)*(if ∀j∈s, ¬hit w v j then 1 else 0))^Fintype.card H *
       ((allMiss (fun p : E×N => other w (p.1,word p.2)) s).card:ℤ)^Fintype.card O) := by
  rw [by_frequency word (fun w => ((jointGames H O N (E×N) (fun n=>hit w (word n))
      (fun p=>other w (p.1,word p.2))).card:ℤ))]
  simp only [jointGames_card,miss_frequency]

#print axioms ordinary_count
#print axioms guarded_count
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccLocal
open scoped BigOperators
set_option autoImplicit false
noncomputable section
open Classical

theorem other_miss_frequency {N W K E : Type*} [Fintype N] [Fintype W] [DecidableEq W]
    [Fintype E] [Fintype K] [DecidableEq K] (word : N→W) (other : E×W→K→Prop) (s : Finset K) :
    ((allMiss (fun p:E×N => other (p.1,word p.2)) s).card : ℤ) =
     ∑ e:E, ∑ w, (frequency word w:ℤ)*(if ∀j∈s, ¬other (e,w) j then 1 else 0) := by
  let good (p:E×N) := ∀ j∈s, ¬other (p.1,word p.2) j
  change (((Finset.univ.filter good).card:Nat):ℤ)=_
  rw [←Finset.sum_boole]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro e _
  exact by_frequency word (fun w => if ∀j∈s, ¬other (e,w) j then 1 else 0)

def sameDigit {K W : Type*} (digit : W→K→Nat) (w v : W) (j : K) := digit w j≤digit v j

/-- Strengthening coordinate bounds changes only the rectangular donor count.
This works for all raw-rank distributions and arbitrary subsets of coordinates. -/
theorem rectangular_miss {N W K : Type*} [Fintype N] [Fintype W] [DecidableEq W]
    [Fintype K] [DecidableEq K] (word:N→W) (digit:W→K→Nat) (t:W) (s:Finset K) :
    ((allMiss (fun n => sameDigit digit t (word n)) s).card:ℤ) =
    ∑ w, (frequency word w:ℤ)*(if ∀j∈s, digit w j < digit t j then 1 else 0) := by
  rw [miss_frequency word (sameDigit digit t) s]
  simp only [sameDigit,not_le]

#print axioms other_miss_frequency
#print axioms rectangular_miss
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccLocal
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N W K E : Type} [Fintype N] [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K] [Fintype E]
def mass {K W:Type} [Fintype W] [Fintype K] [DecidableEq K] (wt:W→Nat) (a:W→K→Prop) (s:Finset K) : ℤ :=
 ∑ w,(wt w:ℤ)*(if ∀i∈s,¬a w i then 1 else 0)
def weighted3 {I E W:Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W] (wt:W→Nat)
 (hit:W→W→I→Prop) (other:W→E×W→I→Prop) (c:Finset I→Nat) (v o:Nat) : ℤ :=
 ∑ t:W,(wt t:ℤ)*∑ s ∈ (Finset.univ:Finset I).powerset,
  (-1:ℤ)^s.card*(mass wt (hit t) s ^v * (∑ e:E,mass wt (fun w=>other t (e,w)) s)^o * (c s:ℤ))
def weighted2 {I E W:Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W] (wt:W→Nat)
 (hit:W→W→I→Prop) (other:W→E×W→I→Prop) (v o:Nat) : ℤ :=
 ∑ t:W,(wt t:ℤ)*∑ s ∈ (Finset.univ:Finset I).powerset,
  (-1:ℤ)^s.card*(mass wt (hit t) s ^v * (∑ e:E,mass wt (fun w=>other t (e,w)) s)^o)

theorem weighted3_eq (H O U:Type) [Fintype H] [Fintype O] [Fintype U]
 (word:N→W) (wt:W→Nat) (hw:∀w,frequency word w=wt w)
 (hit:W→W→K→Prop) (other:W→E×W→K→Prop) (cross:(U→E)→K→Prop)
 (c:Finset K→Nat) (hc:∀s:Finset K,(Finset.univ.filter (fun f:U→E=>∀d∈s,¬cross f d)).card=c s) :
 (∑ k:N,((jointGames3 H O U N (E×N) E (fun d=>hit (word k) (word d))
     (fun d=>other (word k) (d.1,word d.2)) cross).card:ℤ)) =
     weighted3 wt hit other c (Fintype.card H) (Fintype.card O) := by
 rw [ordinary_count H O U E word hit other cross]
 simp only [weighted3,mass,other_miss_frequency,hw,hc ]
 all_goals
   apply Finset.sum_congr rfl; intro x _
   apply congrArg (fun z:ℤ=>(wt x:ℤ)*z)
   apply Finset.sum_congr rfl;intro s _
   apply congrArg (fun z:ℤ=>(-1:ℤ)^s.card*z)
   congr! 7 <;> first | apply Subsingleton.elim | split <;> simp_all

theorem weighted2_eq (H O:Type) [Fintype H] [Fintype O]
 (word:N→W) (wt:W→Nat) (hw:∀w,frequency word w=wt w)
 (hit:W→W→K→Prop) (other:W→E×W→K→Prop) :
 (∑ k:N,((jointGames H O N (E×N) (fun d=>hit (word k) (word d))
     (fun d=>other (word k) (d.1,word d.2))).card:ℤ)) =
     weighted2 wt hit other (Fintype.card H) (Fintype.card O) := by
 rw [guarded_count H O E word hit other]
 simp only [weighted2,mass,other_miss_frequency,hw ]
 all_goals
   apply Finset.sum_congr rfl; intro x _
   apply congrArg (fun z:ℤ=>(wt x:ℤ)*z)
   apply Finset.sum_congr rfl;intro s _
   apply congrArg (fun z:ℤ=>(-1:ℤ)^s.card*z)
   congr! 7 <;> first | apply Subsingleton.elim | split <;> simp_all
#print axioms weighted3_eq
#print axioms weighted2_eq
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.Caps2833.Forest.Rows
open ShrincsGolfCandidate.F5_2871.OccLocal
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def actualBin [TableCorrect] (r:Bool) (j:Fin 12) (k:Rank j) : Bin r j := ⟨_,active_bound r j k⟩
theorem bin_word [TableCorrect] (r:Bool) (j:Fin 12) (k:Rank j) :
  packedWord (rowCells r j) (actualBin r j k).val=word r j.val k.val := by
   apply ((word_hit r j k (actualBin r j k)).2 ((active_iff r j k _).1 rfl)).symm

theorem bin_frequency [TableCorrect] (r:Bool) (j:Fin 12) (i:Bin r j) :
    frequency (actualBin r j) i=expected r j.val i.val := by
  let e : {k:Rank j // actualBin r j k=i} ≃ {k:Rank j // word r j.val k.val=packedWord (rowCells r j) i.val} :=
    Equiv.subtypeEquivRight fun k=>by
       rw [←bin_word];exact ⟨fun h=>by rw[h],fun h=>bin_injective r j h⟩
  calc _ = Fintype.card {k:Rank j // actualBin r j k=i} := by
         unfold frequency;rw [Fintype.card_subtype]
       _ = _ := (Fintype.card_congr e).trans (word_fiber r j i)

def ordinaryNumerator {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (r:Bool) (j:Fin 12)
   (hit:Bin r j→Bin r j→I→Prop) (other:Bin r j→E×Bin r j→I→Prop)
   (crossCount : Finset I→Nat) (v o:Nat) : ℤ :=
 weighted3 (fun b:Bin r j=>expected r j.val b.val) hit other crossCount v o

/-- The guarded ordinary-child subgame and the cross-child case both use the same physical
word decoder. The tensor entries below require only finite sums over its stored endpoint spans. -/
theorem actual_ordinary_count [TableCorrect] {I : Type} [Fintype I] [DecidableEq I]
   (H O U E:Type) [Fintype H] [Fintype O] [Fintype U] [Fintype E]
   (r:Bool) (j:Fin 12) (hit:Bin r j→Bin r j→I→Prop) (other:Bin r j→E×Bin r j→I→Prop)
   (cross:(U→E)→I→Prop) (c:Finset I→Nat)
   (ce : ∀s:Finset I,(Finset.univ.filter (fun f:U→E=>∀d∈s,¬cross f d)).card=c s) :
   let word:=actualBin r j
   (∑ k:Rank j,((jointGames3 H O U (Rank j) (E×Rank j) E (fun d=>hit (word k) (word d))
     (fun d=>other (word k) (d.1,word d.2)) cross).card:ℤ)) =
     ordinaryNumerator r j hit other c (Fintype.card H) (Fintype.card O) := by
  exact weighted3_eq H O U (actualBin r j) _ (bin_frequency r j) hit other cross c ce
#print axioms bin_frequency
#print axioms actual_ordinary_count
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem row_frequency_sum [TableCorrect] (r:Bool) (j:Fin 12) :
    (∑b:Bin r j,expected r j.val b.val)=rankCount j.val := by
   have h:=by_frequency (actualBin r j) (fun _=>(1:ℤ))
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
     mul_one,bin_frequency] at h
   exact_mod_cast h.symm

private theorem maxRank (j:Fin 12) : rankCount j.val≤65536 := by
   revert j;decide +kernel

private theorem row_weight_bound [TableCorrect] (r:Bool) (j:Fin 12) (i:Bin r j) :
 expected r j.val i.val < 2^17 := by
   have h: expected r j.val i.val ≤ ∑b:Bin r j,expected r j.val b.val :=
      Finset.single_le_sum (f:=fun b:Bin r j=>expected r j.val b.val) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
   rw [row_frequency_sum] at h
   have := maxRank j
   omega

def weightCell (r:Bool) (j:Fin 12) (i:Bin r j) : Mask.Cell := BitVec.ofNat 17 (expected r j.val i.val)
private theorem weight_roundtrip [TableCorrect] (r:Bool) (j:Fin 12) (i:Bin r j) :
 (weightCell r j i).toNat=expected r j.val i.val := by
   simp only [weightCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (row_weight_bound r j i)]

def filtered {D:Type} [DecidableEq D] (r:Bool) (j:Fin 12) (digit:Bin r j→D→Nat)
  (s:Finset D) (t:Bin r j) : List (Bin r j→Bool) :=
   s.toList.map (fun k i=>decide (digit i k<digit t k))

/-- The arithmetic mask scan for one strict rectangle is exactly its count over all physical
raw ranks. A zero-frequency cell has the same packed representation as a zero coefficient. -/
theorem physical_rectangle [TableCorrect] {D:Type} [DecidableEq D] (r:Bool) (j:Fin 12)
 (digit:Bin r j→D→Nat) (s:Finset D) (t:Bin r j) :
 ((Mask.pack _ (weightCell r j) &&& Mask.meet _ (filtered r j digit s t)).toNat)%131071 =
 ∑ b:Bin r j, if ∀k∈s,digit b k<digit t k then expected r j.val b.val else 0 := by
  have B:(∑ b:Bin r j,(weightCell r j b).toNat)<131071 := by
     simp_rw [weight_roundtrip]
     rw [row_frequency_sum]
     have:=maxRank j
     omega
  rw [Mask.rectangular_sum _ _ _ B]
  apply Finset.sum_congr rfl;intro b _
  have ok : ((filtered r j digit s t).all fun p=>p b)=true ↔ ∀k∈s,digit b k<digit t k := by
      simp [filtered,List.all_eq_true]
  exact if_congr ok (weight_roundtrip r j b) rfl
#print axioms row_frequency_sum
#print axioms physical_rectangle
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open ShrincsGolfCandidate.Caps2833.Forest.Rows
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def dominates (b:Nat) : List Nat→Nat→Nat→Prop
| [],_,_=>True
| d::ds,x,y=> x/b%d≤y/b%d ∧ dominates (b*d) ds x y
private theorem final_observes {W:Type} (key:W→Nat) (b:Nat) (dims:List Nat) (P:W→Nat→Prop)
 (w:W) (i:Nat) (hb:0<b) (hd:∀d∈dims,0<d) :
 finalPred key b dims P w (i%(b*dims.prod)) ↔ P w (i%b) ∧ dominates b dims (key w) i := by
   induction dims generalizing b P with
   | nil=>simp [finalPred,dominates]
   | cons D ds ih=>
     have Dp:=hd D List.mem_cons_self
     have tail:=fun k (hk:k∈ds)=>hd k (List.mem_cons_of_mem _ hk)
     simp only [List.prod_cons,←Nat.mul_assoc,finalPred]
     rw [ih (b*D) _ (Nat.mul_pos hb Dp) tail]
     have residue:(i%(b*D))%b=i%b:=Nat.mod_mod_of_dvd _ (dvd_mul_right b D)
     have quotient:(i%(b*D))/b=i/b%D:=by
       have e:=Nat.mod_add_div (i/b) D
       have f:=Nat.mod_add_div i b
       have h: i=b*D*(i/b/D)+(b*(i/b%D)+i%b) := by
         calc _=i%b+b*(i/b):=f.symm
              _=i%b+b*(i/b%D+D*(i/b/D)):=by rw [e]
              _=_:=by ring
       have bound:b*(i/b%D)+i%b<b*D:=
          by calc _<b*(i/b%D)+b:=Nat.add_lt_add_left (Nat.mod_lt _ hb) _
                  _=b*(i/b%D+1):=by ring
                  _≤b*D:=Nat.mul_le_mul_left b (Nat.mod_lt _ Dp)
       calc _=(b*(i/b%D)+i%b)/b := by
                  apply congrArg (· /b)
                  calc _=(b*D*(i/b/D)+(b*(i/b%D)+i%b))%(b*D):=congrArg (·%(b*D)) h
                       _=_:=by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bound]
            _=_:=by rw [Nat.mul_add_div hb,Nat.div_eq_of_lt (Nat.mod_lt _ hb),Nat.add_zero]
     simp only [nextPred,dominates,residue,quotient,and_assoc]

def cellKey (r:Bool) (j:Fin 12) (dims:List Nat) (v:Bin r j) :=
 address dims (packedWord (rowCells r j) v.val)
def cellMass (r:Bool) (j:Fin 12) (v:Bin r j) := expected r j.val v.val

private theorem fold_range (f:Nat→Nat) : ∀n, (List.range n).foldl (fun x i=>x+f i) 0=∑i∈Finset.range n,f i
 | 0=>by simp
 | n+1=>by rw [List.range_succ,List.foldl_append,Finset.sum_range_succ];exact congrArg (·+f n) (fold_range f n)

theorem sparse_input (r:Bool) (j:Fin 12) (dims:List Nat) (small:∀v:Bin r j,cellKey r j dims v<dims.prod) :
 insert r j.val dims 0 (rowSize r j)= enc (2^17) dims.prod (atomHist 1 (cellMass r j) (cellKey r j dims) (fun _ _=>True)) := by
   let f:=fun i=>expected r j.val i* (2^17)^address dims (packedWord (rowCells r j) i)
   calc _=(List.range (rowSize r j)).foldl (fun x i=>x+f i) 0 := by
            unfold insert f
            simp only [Nat.zero_add,Nat.shiftLeft_eq,Nat.pow_mul,packedWord,rowCells]
        _=∑v:Bin r j,f v.val := by rw [fold_range,Fin.sum_univ_eq_sum_range]
        _=enc (2^17) dims.prod (fun i=>∑w:Bin r j,if cellKey r j dims w=i then cellMass r j w else 0) :=
             Prefix.sparse _ _ _ _ small
        _=_:=by apply enc_congr;intro i _;simp [atomHist]

/-- Every read of the actual physical packed prefix table is exactly a weighted
lower rectangle in the five-bit physical digit words, on either route. -/
theorem physical_prefix [TableCorrect] (r:Bool) (j:Fin 12) (dims:List Nat)
 (valid:∀D∈dims,0<D ∧ D≤64) (small:∀v:Bin r j,cellKey r j dims v<dims.prod)
 (i:Nat) (hi:i<dims.prod) :
 (prefixGrid r j.val dims / (2^17)^i) % 2^17 =
 ∑v:Bin r j,if dominates 1 dims (cellKey r j dims v) i then cellMass r j v else 0 := by
   have boundall : ∀j:Fin 12,rankCount j.val≤65536:=by decide +kernel
   have rank_bound:=boundall j
   have mass:(∑w:Bin r j,cellMass r j w)<2^17:=by
      change (∑w:Bin r j,expected r j.val w.val)<2^17
      rw [row_frequency_sum];omega
   let P:=fun (_:Bin r j) (_:Nat)=>True
   have result:=weighted_grid 1 dims (by decide) valid (cellMass r j) (cellKey r j dims) P mass
   simp only [Nat.one_mul] at result
   unfold prefixGrid;rw [sparse_input r j dims small,result]
   have bd (k:Nat) (_:k<dims.prod):atomHist dims.prod (cellMass r j) (cellKey r j dims) (finalPred (cellKey r j dims) 1 dims P) k<2^17:=by
      apply lt_of_le_of_lt _ mass
      apply Finset.sum_le_sum;intro w _;split <;>omega
   rw [Moments.enc_slot (Nat.two_pow_pos _) _ bd i hi]
   unfold atomHist;apply Finset.sum_congr rfl;intro w _
   have e:=final_observes (cellKey r j dims) 1 dims P w i (by decide) (fun d hd=>(valid d hd).1)
   simp only [Nat.one_mul,Nat.mod_eq_of_lt hi,P,true_and] at e
   simp only [Nat.div_eq_of_lt (small w),Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,true_and]
   exact if_congr e rfl rfl
#print axioms sparse_input
#print axioms physical_prefix
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def fits : List Nat→Nat→Bool
| [],_=>true
| D::ds,w=>decide (w%32+1<D) && fits ds (w/32)

def target (mask:Nat) : List Nat→Nat→Nat→Nat
| [],_,_=>0
| D::ds,w,k=>(if mask.testBit k then w%32 else D-1)+D*target mask ds (w/32) (k+1)

def strict (mask:Nat) : List Nat→Nat→Nat→Nat→Prop
| [],_,_,_=>True
| _::ds,x,w,k=>(mask.testBit k=true → x%32<w%32) ∧ strict mask ds (x/32) (w/32) (k+1)

private theorem component_lt (D x y n:Nat) (hx:x<D) (hy:y<n):x+D*y<D*n := by
   calc _<D+D*y:=Nat.add_lt_add_right hx _
        _=D*(y+1):=by ring
        _≤D*n:=Nat.mul_le_mul_left D hy

theorem address_lt : ∀(dims:List Nat) (w:Nat),fits dims w=true→address dims w<dims.prod
| [],_,_=>by simp [address]
| D::ds,w,h=>by
   obtain ⟨hd,hf⟩:=Bool.and_eq_true_iff.mp h
   exact component_lt D _ _ _ (of_decide_eq_true hd) (address_lt ds (w/32) hf)

theorem target_lt (mask:Nat) : ∀(dims:List Nat) (w k:Nat),fits dims w=true→target mask dims w k<dims.prod
| [],_,_,_=>by simp [target]
| D::ds,w,k,h=>by
   obtain ⟨hd,hf⟩:=Bool.and_eq_true_iff.mp h
   have hm:w%32+1<D:=of_decide_eq_true hd
   apply component_lt _ _ _ _ _ (target_lt mask _ _ _ hf)
   split <;> omega

private theorem rebase (b scale:Nat) (ds:List Nat) (x y:Nat) :
 dominates (b*scale) ds x y ↔ dominates scale ds (x/b) (y/b) := by
   induction ds generalizing scale with
   | nil=>rfl
   | cons D ds ih=>
     simp only [dominates,Nat.div_div_eq_div_mul,Nat.mul_assoc]
     exact and_congr_right (fun _=>ih (scale*D))

theorem target_sound (mask:Nat) : ∀(ds:List Nat) (x w k:Nat), fits ds x=true → fits ds w=true →
 (dominates 1 ds (address ds x) (target mask ds w k) ↔ strict mask ds x w k)
| [],_,_,_,_,_=>Iff.rfl
| D::ds,x,w,k,fx,fw=>by
   obtain ⟨x0,xt⟩:=Bool.and_eq_true_iff.mp fx
   obtain ⟨w0,wt⟩:=Bool.and_eq_true_iff.mp fw
   have xb:x%32+1<D:=of_decide_eq_true x0
   have wb:w%32+1<D:=of_decide_eq_true w0
   have dp:0<D:=by omega
   let c:=if mask.testBit k then w%32 else D-1
   have cb:c<D:=by dsimp only [c];split <;> omega
   simp only [dominates,Nat.div_one,Nat.one_mul,address,target,strict]
   change ((x%32+1+D*address ds (x/32))%D ≤ (c+D*target mask ds (w/32) (k+1))%D ∧
     dominates D ds (x%32+1+D*address ds (x/32)) (c+D*target mask ds (w/32) (k+1))) ↔ _
   rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xb,Nat.mod_eq_of_lt cb]
   have reduced:=rebase D 1 ds (x%32+1+D*address ds (x/32)) (c+D*target mask ds (w/32) (k+1))
   simp only [Nat.mul_one,Nat.add_mul_div_left _ _ dp,Nat.div_eq_of_lt xb,Nat.div_eq_of_lt cb,Nat.zero_add] at reduced
   rw [reduced,target_sound mask ds _ _ _ xt wt]
   apply and_congr_left;intro _
   unfold c;cases hm:mask.testBit k <;> simp [hm] <;> omega

/-- Prefix rectangles restricted by an arbitrary physical coordinate mask. At excluded
coordinates the endpoint is the maximum cell. At included coordinates it is the target word
digit, giving the strict inequality against the donor's stored digit plus one. -/
theorem read_target [TableCorrect] (r:Bool) (j:Fin 12) (dims:List Nat)
  (valid:∀D∈dims,0<D ∧ D≤64) (fit:∀v:Bin r j,fits dims (packedWord (rowCells r j) v.val)=true)
  (t:Bin r j) (mask:Nat) :
 let word:=fun i:Bin r j=>packedWord (rowCells r j) i.val
 readPrefix (prefixGrid r j.val dims) (target mask dims (word t) 0)=
  ∑v:Bin r j,if strict mask dims (word v) (word t) 0 then cellMass r j v else 0 := by
  dsimp only
  unfold readPrefix
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rw [←show 2^17=131072 from rfl,physical_prefix r j dims valid (fun v=>address_lt dims _ (fit v)) _ (target_lt mask dims _ 0 (fit t))]
  apply Finset.sum_congr rfl;intro v _
  exact if_congr (target_sound mask dims _ _ 0 (fit v) (fit t)) rfl rfl
#print axioms read_target
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical
/-- The suffix dimensions are fixed at their maximal cell whenever a coordinate at
or above the cutoff is reached. Only the already visited coordinate choices survive. -/
def clipped (mask cut:Nat) : List Nat → Nat → Nat → Nat
| [],_,_=>0
| D::ds,w,k=>(if k<cut ∧ mask.testBit k=true then w%32 else D-1)+D*clipped mask cut ds (w/32) (k+1)
private theorem prod_pos : ∀(ds:List Nat) (w:Nat),fits ds w=true→0<ds.prod
| [],_,_=>by decide
| D::ds,w,h=>by
   obtain ⟨hd,hf⟩:=Bool.and_eq_true_iff.mp h
   exact Nat.mul_pos (by have:=of_decide_eq_true hd;omega) (prod_pos ds _ hf)
private theorem max_addr (D N:Nat) (hd:0<D) (hn:0<N):D*N-1=(D-1)+D*(N-1):=by
   cases D <;> cases N <;> simp_all [Nat.succ_mul,Nat.mul_succ] <;> omega
private theorem clipped_after (mask cut:Nat) : ∀(ds:List Nat) (w k:Nat),cut≤k→fits ds w=true→
 clipped mask cut ds w k=ds.prod-1
| [],_,_,_,_=>rfl
| D::ds,w,k,h,f=>by
   obtain ⟨hd,hf⟩:=Bool.and_eq_true_iff.mp f
   have d:0<D:=by have:=of_decide_eq_true hd;omega
   simp only [clipped,List.prod_cons,show ¬k<cut from by omega,false_and,↓reduceIte]
   rw [clipped_after mask cut ds _ _ (by omega) hf,max_addr D ds.prod d (prod_pos ds _ hf)]
/-- Unfolding the numeric address traversal, both prefix lookups are explicit. Each
nonmatching sibling branch reads the partial prefix before its coordinate is selected. -/
theorem pair_reads (p mask depth:Nat) : ∀(ds:List Nat) (w k st lo acc:Nat),fits ds w=true→
 pairAt p mask depth ds w k st (lo+st*(ds.prod-1)) acc =
 (readPrefix p (lo+st*target mask ds w k), acc + ∑i:Fin ds.length,
   if mask.testBit (k+i.val)=false ∧ k+i.val<depth then
    2^(depth-(k+i.val)-1)*readPrefix p (lo+st*clipped mask (k+i.val) ds w k) else 0)
| [],w,k,st,lo,acc,h=>by simp [pairAt,target]
| D::ds,w,k,st,lo,acc,fit=>by
  obtain ⟨hd,hf⟩:=Bool.and_eq_true_iff.mp fit
  have d:w%32+1<D:=of_decide_eq_true hd
  have dn:0<D:=by omega
  have dn':0<ds.prod:=prod_pos ds _ hf
  have tm:=max_addr D ds.prod dn dn'
  let c:=if mask.testBit k then w%32 else D-1
  have address_step : (if mask.testBit k then lo+st*((D::ds).prod-1)-(D-1-w%32)*st else lo+st*((D::ds).prod-1))=
      (lo+st*c)+(st*D)*(ds.prod-1) := by
    simp only [List.prod_cons,tm,c,Nat.mul_add]
    cases e:mask.testBit k <;> simp [e]
    · ring
    · have eq:D-1=(D-1-w%32)+w%32:=by omega
      have a:st*(D-1)=st*(D-1-w%32)+st*(w%32):=by conv_lhs=>rw [eq,Nat.mul_add]
      rw [a,Nat.mul_comm (D-1-w%32) st,Nat.mul_assoc]
      omega
  simp only [pairAt,address_step,pair_reads p mask depth ds _ _ _ _ _ hf,target,List.length_cons,Fin.sum_univ_succ]
  apply Prod.ext
  · simp only [Prod.fst];apply congrArg (readPrefix p);change (lo+st*c)+(st*D)*_=lo+st*(c+D*_);ring
  · simp only [Prod.snd,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have init:clipped mask k (D::ds) w k=(D::ds).prod-1:=clipped_after mask k _ w k (by omega) fit
    rw [init]
    have subEq (i:Fin ds.length) :
      (lo+st*c)+(st*D)*clipped mask (k+1+i.val) ds (w/32) (k+1)=
      lo+st*clipped mask (k+(i.val+1)) (D::ds) w k:=by
       have L:k<k+(i.val+1):=by omega
       simp only [clipped,L,true_and,Bool.decide_eq_true,c]
       rw [show k+1+i.val=k+(i.val+1) from by omega];ring
    have times (i:Fin ds.length):k+1+i.val=k+(i.val+1):=by omega
    simp_rw [subEq,times]
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
    split <;> simp_all [Nat.add_assoc]
#print axioms pair_reads
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

def axes (r:Bool) (j:Fin 12) := (digitCaps r j.val).map (fun d=>d+2)
theorem axis_valid (r:Bool) (j:Fin 12) : ∀d∈axes r j,0<d ∧ d≤64 := by
  have t:∀ (r:Bool) (j:Fin 12), (axes r j).all (fun n=>decide (0<n ∧ n≤64))=true:=by decide +kernel
  intro d hd;exact of_decide_eq_true (List.all_eq_true.mp (t r j) d hd)
theorem packed_split (w k:Nat):packedDigit (w/32) k=packedDigit w (k+1):=by
  unfold packedDigit;rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [show 5*(k+1)=5+5*k from by ring,Nat.pow_add]
private theorem fits_of_bounded : ∀(ds:List Nat) (w:Nat),
 (∀ (k:Nat), k<ds.length → packedDigit w k≤ (ds[k]?).getD 0) → fits (ds.map (·+2)) w=true
| [],_,_=>rfl
| d::ds,w,h=>by
  have first:=h 0 (by simp);simp [packedDigit] at first
  simp only [List.map_cons,fits,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega, fits_of_bounded ds _ ?_⟩
  intro k hk;rw [packed_split];have bound:=h (k+1) (by simp;omega);simpa using bound
theorem fits_physical (r:Bool) (j:Fin 12) (i:Bin r j):
 fits (axes r j) (packedWord (rowCells r j) i.val)=true :=
  fits_of_bounded _ _ (cellsCheck_correct (digits_checked r j) i.isLt).1

theorem strict_iff (mask:Nat) : ∀(ds:List Nat) (x w k:Nat),strict mask ds x w k ↔
 ∀ i:Fin ds.length, mask.testBit (k+i.val)=true → packedDigit x i.val < packedDigit w i.val
| [],x,w,k=>by simp [strict]
| d::ds,x,w,k=>by
  rw [strict,strict_iff mask ds]
  constructor
  · rintro ⟨h0,hs⟩ i;refine Fin.cases ?_ (fun u=>?_) i
    · simpa [packedDigit] using h0
    · simpa only [Fin.val_succ,←packed_split,show k+(u.val+1)=k+1+u.val from by omega] using hs u
  · intro h;constructor
    · simpa [packedDigit] using h 0
    · intro i;simpa only [Fin.val_succ,packed_split,show k+(i.val+1)=k+1+i.val from by omega] using h i.succ

theorem clipped_target (mask cut:Nat) : ∀(ds:List Nat) (w k:Nat),
 clipped mask cut ds w k=target (mask%2^cut) ds w k
| [],_,_=>rfl
| D::ds,w,k=>by
  simp only [clipped,target,clipped_target mask cut ds,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]

#print axioms fits_physical
#print axioms strict_iff
#print axioms clipped_target
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.Caps2833.Forest.Rows
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev DrawRank (j:Fin 12) := Fin (2^(1+Tape.rBits j.val))
theorem count_is_width (j:Fin 12) : 2^(1+Tape.rBits j.val)=rankCount j.val := by
   revert j;decide +kernel

def rankEquiv (j:Fin 12) : DrawRank j ≃ Rank j := finCongr (count_is_width j)
def wordBin [TableCorrect] (r:Bool) (j:Fin 12) (k:DrawRank j) := actualBin r j (rankEquiv j k)
def binDigit (r:Bool) (j:Fin 12) (x:Bin r j) (d:Nat) := (packedWord (rowCells r j) x.val >>> (5*d))%32
theorem physical_draw [TableCorrect] (r:Bool) (j:Fin 12) (k:DrawRank j) (d:Nat) :
 digit r j.val k.val d=binDigit r j (wordBin r j k) d := by
   unfold binDigit wordBin
   rw [bin_word]
   rfl
theorem frequency_comp {N N' W:Type} [Fintype N] [Fintype N'] [Fintype W] [DecidableEq W]
 (e:N≃N') (f:N'→W) (w:W) : frequency (fun n=>f (e n)) w=frequency f w := by
  let h:{n:N // f (e n)=w} ≃ {n:N' //f n=w} :=
    Equiv.subtypeEquiv e fun _=>Iff.rfl
  simpa only [Fintype.card_subtype,frequency] using Fintype.card_congr h
theorem wordBin_freq [TableCorrect] (r:Bool) (j:Fin 12) (b:Bin r j) :
 frequency (wordBin r j) b=expected r j.val b.val :=
   (frequency_comp (rankEquiv j) (actualBin r j) _).trans (bin_frequency r j b)
#print axioms physical_draw
#print axioms wordBin_freq
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical

theorem squareFold_sum (r:Bool) (j:Nat) : ∀n, squareFold r j n=∑i:Fin n,(expected r j i.val)^2
 | 0=>by simp [squareFold]
 | n+1=>by
   rw [Fin.sum_univ_castSucc]
   change squareFold r j (n+1)=(∑i:Fin n,expected r j i.val^2)+expected r j n ^ 2
   rw [←squareFold_sum r j n]
   simp [squareFold,List.range_succ,List.foldl_append]

theorem rank_collision (r:Bool) (j:Fin 12) :
 Fintype.card (Collision.Coin (wordBin r j))=squareFold r j.val (rowSize r j) := by
   rw [Fintype.card_congr (Collision.byValue (wordBin r j)),Fintype.card_sigma,squareFold_sum]
   apply Finset.sum_congr rfl
   intro i _
   simp only [Fintype.card_prod,pow_two]
   have hf:Fintype.card {x:DrawRank j//wordBin r j x=i}=expected r j.val i.val := by
       rw [Fintype.card_subtype]
       exact wordBin_freq r j i
   rw [hf]

abbrev reflectRank (r:Bool) (j:Fin 12) (x:BitVec (1+Tape.rBits j.val)) :=wordBin r j x.toFin
def reflectEquiv (r:Bool) (j:Fin 12) : Collision.Coin (reflectRank r j) ≃ Collision.Coin (wordBin r j) where
 toFun v:=⟨(v.val.1.toFin,v.val.2.toFin),v.property⟩
 invFun v:=⟨(BitVec.ofFin v.val.1,BitVec.ofFin v.val.2),v.property⟩
 left_inv _:=rfl
 right_inv _:=rfl

theorem rank_reflect (r:Bool) (j:Fin 12) :
  Fintype.card (Collision.Coin (reflectRank r j))=squareFold r j.val (rowSize r j) :=
 (Fintype.card_congr (reflectEquiv r j)).trans (rank_collision r j)

def reflected (r:Bool) (z:Tape.Fields r) :=
  (z.1,z.2.1,(fun j=>reflectRank r j (z.2.2.1 j)),())

private def identE (A:Type) : Collision.Coin (@id A) ≃ A where
 toFun v:=v.val.1
 invFun x:=⟨(x,x),rfl⟩
 left_inv v:=by obtain ⟨⟨x,y⟩,eq⟩:=v;change x=y at eq;subst y;rfl
 right_inv _:=rfl

private def ignoredE (A:Type) : Collision.Coin (fun _:A=>()) ≃ A×A :=
 ⟨Subtype.val,fun v=>⟨v,rfl⟩,fun _=>rfl,fun _=>rfl⟩

private abbrev Paired (r:Bool):=Tape.Owner r × Tape.Edges × ((j:Fin 12)→Collision.Coin (reflectRank r j)) ×
          (BitVec (Tape.spareWidth r) × BitVec (Tape.spareWidth r))

private def allPairs (r:Bool) : Collision.Coin (reflected r) ≃ Paired r :=
 let ranks (v:Tape.Ranks):=(fun j=>reflectRank r j (v j))
 let tail (v:Tape.Ranks × BitVec (Tape.spareWidth r)) := (ranks v.1,())
 let rest (v:Tape.Edges × Tape.Ranks × BitVec (Tape.spareWidth r)) := (v.1,tail v.2)
 let eR:=Collision.byDigit (fun j:Fin 12=>BitVec (1+Tape.rBits j.val)) (Bin r) (reflectRank r)
 let eT:=(Collision.byPair ranks (fun _:BitVec (Tape.spareWidth r)=>())).trans (eR.prodCongr (ignoredE _))
 let eS:=(Collision.byPair (@id Tape.Edges) tail).trans ((identE _).prodCongr eT)
 (Collision.byPair (@id (Tape.Owner r)) rest).trans ((identE _).prodCongr eS)

/-- Ordered pairs of genuine 191-bit tails reading the same physical owner, twelve
leaf labels and twelve packed row words, including every zero-frequency bin and spare bit. -/
theorem physical_word_pairs (r:Bool) :
 Fintype.card (Collision.Coin (reflected r)) =
 Fintype.card (Tape.Owner r)*(Fintype.card Tape.Edges*
  ((∏j:Fin 12,squareFold r j.val (rowSize r j))*(Fintype.card (BitVec (Tape.spareWidth r)))^2)) := by
 rw [Fintype.card_congr (allPairs r)]
 change Fintype.card (_ × _ × _ × (_ × _))=_
 simp only [Fintype.card_prod,Fintype.card_pi,rank_reflect,pow_two]
#print axioms physical_word_pairs
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Tape
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
private theorem bitCard (n:Nat) : Fintype.card (BitVec n)=2^n := by
   let e:BitVec n ≃ Fin (2^n):=⟨BitVec.toFin,BitVec.ofFin,fun _=>rfl,fun _=>rfl⟩
   simpa only [Fintype.card_fin] using Fintype.card_congr e
private theorem edgeCard : Fintype.card Edges=2^47 := by
   simp only [Edges,Fintype.card_pi,bitCard]
   decide +kernel

def matchedPairs (r:Bool) : Nat := if r then
 66757773161677181497503983456552167407947397038081878952371279626240000 else
 150987337442366381756155255135587669923696997235560149723473180392161280

theorem real_pair_cardinal (r:Bool) : Fintype.card (Collision.Coin (reflected r))=matchedPairs r := by
   rw [physical_word_pairs,edgeCard]
   simp_rw [all_squares]
   cases r
   · rw [square_product0]
     simp only [Owner,bitCard]
     decide +kernel
   · rw [square_product1]
     simp only [Owner,bitCard]
     decide +kernel
#print axioms real_pair_cardinal
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
set_option maxHeartbeats 1300000
private theorem append_digit (x y b:Nat) (hb:0<b) (e:x%b=y%b) (q:x/b=y/b) : x=y := by
   calc x = x%b+b*(x/b) := (Nat.mod_add_div ..).symm
        _ = y%b+b*(y/b) := by rw [e,q]
        _ = y := Nat.mod_add_div .. 

private theorem radix_identifies : ∀(n x y:Nat), x<32^n→y<32^n→
 (∀k<n, (x/(32^k))%32=(y/(32^k))%32)→ x=y
 | 0,x,y,hx,hy,_=>by simp only [pow_zero] at hx hy;omega
 | n+1,x,y,hx,hy,g=>by
   apply append_digit x y 32 (by decide)
   · simpa only [pow_zero,Nat.div_one] using g 0 (Nat.zero_lt_succ n)
   · apply radix_identifies n (x/32) (y/32)
     · apply (Nat.div_lt_iff_lt_mul (by decide)).2
       simpa only [pow_succ] using hx
     · apply (Nat.div_lt_iff_lt_mul (by decide)).2
       simpa only [pow_succ] using hy
     · intro k hk
       rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
       simpa only [pow_succ'] using g (k+1) (Nat.succ_lt_succ hk)

theorem word_iff_digits (r:Bool) (j:Fin 12) (a b:Nat) :
  word r j.val a=word r j.val b ↔
  ∀ k, k<(if j.val=5 then 5 else 4)→digit r j.val a k=digit r j.val b k := by
  constructor
  · intro h k _;simp only [digit,h]
  · intro h
    let d:=if j.val=5 then 5 else 4
    have e (k:Nat) : 32^k=(2:Nat)^(5*k) :=by change (2^5)^k=2^(5*k); rw [Nat.pow_mul]
    apply radix_identifies d _ _
    · rw [e];exact Width.word_width r j a
    · rw [e];exact Width.word_width r j b
    · intro k hk;rw [e]
      simpa only [digit,Nat.shiftRight_eq_div_pow] using h k hk

theorem same_bin_iff_words (r:Bool) (j:Fin 12) (a b:DrawRank j) :
 wordBin r j a=wordBin r j b ↔ word r j.val a.val=word r j.val b.val := by
  have E (k:DrawRank j) : packedWord (rowCells r j) (wordBin r j k).val=word r j.val k.val :=
        bin_word r j (rankEquiv j k)
  constructor
  · intro h;rw [←E a,←E b,h]
  · intro h;exact bin_injective r j ((E a).trans (h.trans (E b).symm))
#print axioms word_iff_digits
#print axioms same_bin_iff_words
end F5Caps2833.Occupancy
end
