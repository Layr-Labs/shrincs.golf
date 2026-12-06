import ShrincsGolfCandidate.Caps2833.Occupancy.Compact
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs
import Mathlib.Data.Fin.Tuple.Basic
import ShrincsGolfCandidate.Caps2833.Occupancy.HalfPaths
import ShrincsGolfCandidate.Caps2833.Occupancy.FullDirect

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
private theorem average_three {A B C:Type} [Fintype A] [Fintype B] [Fintype C] (f:A→B→C→ℚ):
 umean (A×B×C) (fun x=>f x.1 x.2.1 x.2.2)=umean A (fun a=>umean B (fun b=>umean C (f a b))) := by
   rw [umean_prod]
   apply umean_congr;intro a
   exact umean_prod _

/-- A and B contain only the five independent donor-edge coordinates of each BU flag.
The bridge row and all other coordinates stay in C, which is integrated afresh in each
conditional direct bound while referring to the very same sampled tape in the event. -/
theorem four_cost_three {A B C:Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty C]
 (good full upper lower:A→B→C→Prop) (u:A→Prop) (l:B→Prop)
 (bu inside hi lo:ℚ) (hb:0≤bu) (hhi:0≤hi) (hlo:0≤lo)
 (point:∀a b c,good a b c→full a b c ∨ (u a ∧ lower a b c) ∨ (l b ∧ upper a b c) ∨ (u a ∧ l b))
 (both:umean (A×B×C) (fun x=>indicator (full x.1 x.2.1 x.2.2)) ≤ inside)
 (pu:umean A (fun a=>indicator (u a))≤bu) (pl:umean B (fun b=>indicator (l b))≤bu)
 (low:∀a,umean B (fun b=>umean C (fun c=>indicator (lower a b c)))≤lo)
 (high:∀b,umean A (fun a=>umean C (fun c=>indicator (upper a b c)))≤hi) :
 umean (A×B×C) (fun x=>indicator (good x.1 x.2.1 x.2.2)) ≤ inside+bu*lo+bu*hi+bu*bu := by
 let F (x:A×B×C):=indicator (full x.1 x.2.1 x.2.2)
 let L (x:A×B×C):=indicator (u x.1)*indicator (lower x.1 x.2.1 x.2.2)
 let H (x:A×B×C):=indicator (l x.2.1)*indicator (upper x.1 x.2.1 x.2.2)
 let D (x:A×B×C):=indicator (u x.1)*indicator (l x.2.1)
 have total (x:A×B×C):indicator (good x.1 x.2.1 x.2.2)≤F x+L x+H x+D x := by
   have h:=point x.1 x.2.1 x.2.2
   unfold F L H D indicator
   split_ifs <;> norm_num at * <;> tauto
 have bl:umean (A×B×C) L≤bu*lo := by
   unfold L;rw [average_three (fun a b c=>indicator (u a)*indicator (lower a b c))]
   simp_rw [umean_mul_left]
   calc _ ≤ umean A (fun a=>indicator (u a)*lo) :=
             umean_mono (fun a=>mul_le_mul_of_nonneg_left (low a) (indicator_nonneg _))
        _=umean A (fun a=>indicator (u a))*lo:=umean_mul_right _ _
        _≤bu*lo:=mul_le_mul_of_nonneg_right pu hlo
 have bh:umean (A×B×C) H≤bu*hi := by
   unfold H;rw [average_three (fun a b c=>indicator (l b)*indicator (upper a b c)),swap_average]
   simp_rw [umean_mul_left]
   calc _ ≤ umean B (fun b=>indicator (l b)*hi) :=
             umean_mono (fun b=>mul_le_mul_of_nonneg_left (high b) (indicator_nonneg _))
        _=umean B (fun b=>indicator (l b))*hi:=umean_mul_right _ _
        _≤bu*hi:=mul_le_mul_of_nonneg_right pl hhi
 have bd:umean (A×B×C) D≤bu*bu := by
   unfold D;rw [average_three (fun a b (_:C)=>indicator (u a)*indicator (l b))]
   simp_rw [umean_const,umean_mul_left]
   rw [umean_mul_right]
   exact mul_le_mul pu pl (umean_nonneg fun b=>indicator_nonneg _) hb
 calc _≤umean (A×B×C) (fun x=>F x+L x+H x+D x):=umean_mono total
      _=umean _ F+umean _ L+umean _ H+umean _ D:=by simp_rw [umean_add]
      _≤_:=add_le_add (add_le_add (add_le_add both bl) bh) bd
#print axioms four_cost_three
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical

abbrev UpperBand (I:Type) := (i:Fin 5)→XY I (firstRow i.castSucc)
abbrev LowerBand (I:Type) := (i:Fin 5)→XY I (lastRow i.castSucc)
abbrev ExtraBand (I:Type) (r:Bool) := Batch I (Owner r) × XY I (firstRow 5) × XY I (lastRow 5) × Batch I (BitVec (spareWidth r))
private def xyFinite (I:Type) [Fintype I] (j:Fin 12) : Fintype (XY I j) := by
  unfold XY Batch; infer_instance
instance upperFinite (I:Type) [Fintype I] : Fintype (UpperBand I) := by
  letI : (i:Fin 5)→Fintype (XY I (firstRow i.castSucc)) := fun i=>xyFinite I _
  exact Pi.instFintype
instance lowerFinite (I:Type) [Fintype I] : Fintype (LowerBand I) := by
  letI : (i:Fin 5)→Fintype (XY I (lastRow i.castSucc)) := fun i=>xyFinite I _
  exact Pi.instFintype
instance extraFinite (I:Type) [Fintype I] (r:Bool) : Fintype (ExtraBand I r) :=
  @instFintypeProd _ _ inferInstance (@instFintypeProd _ _ (xyFinite I _) (@instFintypeProd _ _ (xyFinite I _) inferInstance))
private def reorder (O G A L B S:Type) : (O × (G × A)) × ((L × B) × S) ≃ A × B × (O × G × L × S) where
 toFun v:=(v.1.2.2,v.2.1.2,v.1.1,v.1.2.1,v.2.1.1,v.2.2)
 invFun v:=((v.2.2.1,v.2.2.2.1,v.1),(v.2.2.2.2.1,v.2.1),v.2.2.2.2.2)
 left_inv _:=rfl
 right_inv _:=rfl
def bands (I:Type) (r:Bool) : Sorted I r ≃ UpperBand I × LowerBand I × ExtraBand I r :=
  let up:=(Equiv.refl (Batch I (Owner r))).prodCongr (Fin.snocEquiv (fun j=>XY I (firstRow j))).symm
  let down:=(Fin.snocEquiv (fun j=>XY I (lastRow j))).symm.prodCongr (Equiv.refl (Batch I (BitVec (spareWidth r))))
  (separate I r).trans ((up.prodCongr down).trans (reorder ..))

theorem upper_at (I:Type) (r:Bool) (z:Sorted I r) (j:Fin 5) :
 (bands I r z).1 j = z.2.1 (firstRow j.castSucc) := rfl
theorem lower_at (I:Type) (r:Bool) (z:Sorted I r) (j:Fin 5) :
 (bands I r z).2.1 j = z.2.1 (lastRow j.castSucc) := rfl
theorem middle_at (I:Type) (r:Bool) (z:Sorted I r) :
 (bands I r z).2.2.2.1 = z.2.1 5 := rfl
theorem last_at (I:Type) (r:Bool) (z:Sorted I r) :
 (bands I r z).2.2.2.2.1 = z.2.1 11 := rfl

theorem band_mean {I:Type} [Fintype I] (r:Bool) (f:Sorted I r→ℚ) :
 umean (Sorted I r) f=umean (UpperBand I × LowerBand I × ExtraBand I r) (fun z=>f ((bands I r).symm z)) :=
 (umean_equiv (bands I r).symm f).symm
#print axioms upper_at
#print axioms lower_at
#print axioms middle_at
#print axioms band_mean
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
def joinUpper (I:Type) : UpperBand I × XY I (firstRow 5) ≃ ((j:Fin 6)→XY I (firstRow j)) :=
 (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun j:Fin 6=>XY I (firstRow j)))
def joinLower (I:Type) : LowerBand I × XY I (lastRow 5) ≃ ((j:Fin 6)→XY I (lastRow j)) :=
 (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun j:Fin 6=>XY I (lastRow j)))
theorem gather_upper (I:Type) (r:Bool) (z:Sorted I r) :
 joinUpper I ((bands I r z).1,(bands I r z).2.2.2.1)=(fun j=>z.2.1 (firstRow j)) := by
   change Fin.snocEquiv _ ((Fin.snocEquiv _).symm ((separate I r z).1.2))=_
   rw [Equiv.apply_symm_apply];rfl
theorem gather_lower (I:Type) (r:Bool) (z:Sorted I r) :
 joinLower I ((bands I r z).2.1,(bands I r z).2.2.2.2.1)=(fun j=>z.2.1 (lastRow j)) := by
   change Fin.snocEquiv _ ((Fin.snocEquiv _).symm ((separate I r z).2.1))=_
   rw [Equiv.apply_symm_apply];rfl

theorem upper_owner {I:Type} (p:Site) (r:Bool) (z:Sorted I r) :
 chronologicalState p r ((byRow I r).symm z) 0=owner0 r (bands I r z).2.2.1 := rfl

def lowOwner {I:Type} (a:UpperBand I) (g:XY I (firstRow 5)) : Path.OwnerState I :=
 let nib:BitVec 4→Nibble:=fun x=>⟨x.toNat%16,Nat.mod_lt _ (by decide)⟩
 (fun i=>⟨nib ((a 4).1.2 i),nib (g.1.2 i)⟩,⟨nib (a 4).1.1,nib g.1.1⟩)
theorem lower_owner {I:Type} (p:Site) (r:Bool) (z:Sorted I r) :
 chronologicalState p r ((byRow I r).symm z) 6=lowOwner (bands I r z).1 (bands I r z).2.2.2.1 := rfl

/-- An upper half and its final guard pair form a single independent chronological path. -/
theorem upper_sorted {I:Type} [Fintype I] (p:Site) (r:Bool) (z:Sorted I r)
 (h:halfDirect true (bandHistory p r ((byRow I r).symm z)) (readField p r ((byRow I r).symm z).2)) :
 let R:=fun j=>(mark I r true (firstRow j)).row
 let rows:=joinUpper I ((bands I r z).1,(bands I r z).2.2.2.1)
 Path.pass (Path.sequence 6 R) (owner0 r (bands I r z).2.2.1) (Path.orderedEquiv 6 R (fun j=>(mark I r true (firstRow j)).draw (rows j))) := by
  dsimp only
  rw [gather_upper,←upper_owner p r z]
  have ok:=high_path p r ((byRow I r).symm z) h
  simpa only [Equiv.apply_symm_apply] using ok

theorem lower_sorted {I:Type} [Fintype I] (p:Site) (r:Bool) (z:Sorted I r)
 (h:halfDirect false (bandHistory p r ((byRow I r).symm z)) (readField p r ((byRow I r).symm z).2)) :
 let R:=fun j=>(mark I r false (lastRow j)).row
 let rows:=joinLower I ((bands I r z).2.1,(bands I r z).2.2.2.2.1)
 Path.pass (Path.sequence 6 R) (lowOwner (bands I r z).1 (bands I r z).2.2.2.1)
    (Path.orderedEquiv 6 R (fun j=>(mark I r false (lastRow j)).draw (rows j))) := by
  dsimp only
  rw [gather_lower,←lower_owner p r z]
  have ok:=low_path p r ((byRow I r).symm z) h
  simpa only [Equiv.apply_symm_apply] using ok
#print axioms upper_sorted
#print axioms lower_sorted
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
private theorem fan_labels {I:Type} [Fintype I] (p:Site) (h:I→Receipt) (n:Nat)
 (f:Fin 5→I→Nibble) (edge:∀j i, ed (h i) (n+j.val)=f j i)
 (bad:∃j:Fin 4,fan (history h) p (n+j.val)) : BU_Upper_Coords f := by
   obtain ⟨j,hj⟩:=bad
   obtain ⟨x,yp⟩:=(fan_compact h p _).1 hj
   refine ⟨j,x,?_⟩
   intro y
   obtain ⟨k,eqA,eqB⟩:=yp y
   refine ⟨k.val,(edge ⟨j.val,by omega⟩ _).symm.trans eqA,?_⟩
   exact (edge ⟨j.val+1,by omega⟩ _).symm.trans (by simpa only [Nat.add_assoc] using eqB)

private theorem edge_band {I:Type} (p:Site) (r:Bool) (z:Sorted I r)
 (j:Fin 12) (n:Nat) (hn:n=j.val) (w:edgeWidth j.val=4) (i:I):
 ed (readField p r (((byRow I r).symm z).1 i)) n=asNibble j w ((z.2.1 j).1.2 i) := by
   have nlt : n<12:=by simpa only [hn] using j.isLt
   have eq:(⟨n%12,Nat.mod_lt _ (by decide)⟩:Fin 12)=j:= Fin.ext ((Nat.mod_eq_of_lt nlt).trans hn)
   unfold ed;rw [eq]
   apply Fin.ext
   change ((z.2.1 j).1.2 i).toNat%16=((z.2.1 j).1.2 i).toNat
   apply Nat.mod_eq_of_lt
   have hh:=((z.2.1 j).1.2 i).isLt
   exact lt_of_lt_of_le hh (le_of_eq (congrArg (fun k:Nat=>2^k) w))
def upperIx (j:Fin 5):Fin 12 := firstRow j.castSucc
def lowerIx (j:Fin 5):Fin 12 := lastRow j.castSucc
theorem upperWidth (j:Fin 5):edgeWidth (upperIx j).val=4 := by
   have hi:=j.isLt
   change (if j.val=11 then 3 else 4)=4
   rw [if_neg (by omega)]
theorem lowerWidth (j:Fin 5):edgeWidth (lowerIx j).val=4 := by
   have hi:=j.isLt
   change (if 6+j.val=11 then 3 else 4)=4
   rw [if_neg (by omega)]
def upperFlag {I:Type} (a:UpperBand I) := BU_Upper_Coords ((donorView I upperIx upperWidth a).1)
def lowerFlag {I:Type} (b:LowerBand I) := BU_Upper_Coords ((donorView I lowerIx lowerWidth b).1)

theorem upper_implies {I:Type} [Fintype I] (p:Site) (r:Bool) (z:Sorted I r) :
 upperBU (history (fun i=>readField p r (((byRow I r).symm z).1 i))) p → upperFlag ((bands I r z).1) := by
   intro h
   apply fan_labels p _ 0 _ _ (by simpa only [upperBU,Nat.zero_add] using h)
   intro j i
   change ed _ (0+j.val)=asNibble _ _ ((((bands I r z).1 j).1.2) i)
   rw [upper_at]
   exact edge_band p r z (upperIx j) _ (Nat.zero_add _) (upperWidth j) i
theorem lower_implies {I:Type} [Fintype I] (p:Site) (r:Bool) (z:Sorted I r) :
 lowerBU (history (fun i=>readField p r (((byRow I r).symm z).1 i))) p → lowerFlag ((bands I r z).2.1) := by
   intro h
   apply fan_labels p _ 6 _ _ h
   intro j i
   change ed _ (6+j.val)=asNibble _ _ ((((bands I r z).2.1 j).1.2) i)
   rw [lower_at]
   exact edge_band p r z (lowerIx j) _ rfl (lowerWidth j) i
#print axioms upper_implies
#print axioms lower_implies
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
abbrev LayerTape (I:Type) (r:Bool) :=UpperBand I × LowerBand I × ExtraBand I r
def bandReceipts {I:Type} [Fintype I] (p:Site) (r:Bool) (z:LayerTape I r) : List Receipt × Receipt :=
 let pair:=(byRow I r).symm ((bands I r).symm z)
 (history (fun i=>readField p r (pair.1 i)),readField p r pair.2)
def onBand {I:Type} [Fintype I] (p:Site) (r:Bool) (f:List Receipt→Receipt→Prop) (a:UpperBand I)
    (b:LowerBand I) (c:ExtraBand I r) : Prop :=
 let v:=bandReceipts p r (a,b,c)
 f v.1 v.2

theorem band_point {I:Type} [Fintype I] (p:Site) (r:Bool) (a:UpperBand I) (b:LowerBand I) (c:ExtraBand I r)
 (good:onBand p r bgsCoveredList a b c) :
 (onBand p r (halfDirect true) a b c ∧ onBand p r (halfDirect false) a b c) ∨
 (upperFlag a ∧ onBand p r (halfDirect false) a b c) ∨
 (lowerFlag b ∧ onBand p r (halfDirect true) a b c) ∨ (upperFlag a ∧ lowerFlag b) := by
   let z:LayerTape I r := (a,b,c)
   let sorted:Sorted I r:=(bands I r).symm z
   have h:=partition _ _ good
   have up : upperBU (bandReceipts p r z).1 p→upperFlag a := by
        intro bu
        have q:=upper_implies p r sorted bu
        simpa only [sorted,Equiv.apply_symm_apply,z] using q
   have lo : lowerBU (bandReceipts p r z).1 p→lowerFlag b := by
        intro bu
        have q:=lower_implies p r sorted bu
        simpa only [sorted,Equiv.apply_symm_apply,z] using q
   rcases h with both|⟨u,d⟩|⟨l,d⟩|⟨u,l⟩
   · exact Or.inl both
   · exact Or.inr (Or.inl ⟨up u,d⟩)
   · exact Or.inr (Or.inr (Or.inl ⟨lo l,d⟩))
   · exact Or.inr (Or.inr (Or.inr ⟨up u,lo l⟩))

theorem band_full_cost {I:Type} [Fintype I] [DecidableEq I] (p:Site)
 (inside hi lo:ℚ) (hn:0≤hi) (hm:0≤lo)
 (all:umean (LayerTape I (siteRoute p)) (fun z=>indicator (onBand p (siteRoute p) (halfDirect true) z.1 z.2.1 z.2.2 ∧
        onBand p (siteRoute p) (halfDirect false) z.1 z.2.1 z.2.2)) ≤ inside)
 (low:∀a:UpperBand I,umean (LowerBand I) (fun b=>umean (ExtraBand I (siteRoute p))
     (fun c=>indicator (onBand p (siteRoute p) (halfDirect false) a b c)))≤lo)
 (high:∀b:LowerBand I,umean (UpperBand I) (fun a=>umean (ExtraBand I (siteRoute p))
     (fun c=>indicator (onBand p (siteRoute p) (halfDirect true) a b c)))≤hi) :
 fieldCost (I:=I) p (readField p (siteRoute p))≤
  inside+interp (pBUHi (Fintype.card I))*lo+interp (pBUHi (Fintype.card I))*hi+
   interp (pBUHi (Fintype.card I))*interp (pBUHi (Fintype.card I)) := by
   have cp {X:Type} (i k:Fintype X) (f:X→ℚ):@umean X i f=@umean X k f :=
     congrArg (fun n:Fintype X=>@umean X n f) (Subsingleton.elim _ _)
   have pu:umean (UpperBand I) (fun a=>indicator (upperFlag a))≤ interp (pBUHi (Fintype.card I)):=by
     let h:=@band_flag_bound I _ (Classical.decEq I) upperIx upperWidth
     apply le_trans _ h;apply le_of_eq;apply cp
   have pl:umean (LowerBand I) (fun b=>indicator (lowerFlag b))≤ interp (pBUHi (Fintype.card I)):=by
     let h:=@band_flag_bound I _ (Classical.decEq I) lowerIx lowerWidth
     apply le_trans _ h;apply le_of_eq;apply cp
   rw [total_rows,band_mean]
   exact four_cost_three (onBand p _ bgsCoveredList)
    (fun a b c=>onBand p _ (halfDirect true) a b c ∧ onBand p _ (halfDirect false) a b c)
    (onBand p _ (halfDirect true)) (onBand p _ (halfDirect false)) upperFlag lowerFlag
    _ inside hi lo (interp_nonneg _) hn hm (band_point p _) all
    pu pl low high
#print axioms band_point
#print axioms band_full_cost
end
end F5Caps2833.Occupancy.Tape
end
