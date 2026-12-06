import ShrincsGolfCandidate.Caps2833.Occupancy.RowWeights
import ShrincsGolfCandidate.Caps2833.Occupancy.PhysicalThin
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLiteBridge
import ShrincsGolfCandidate.Caps2833.Occupancy.Compact
import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Forest.Rows
import ShrincsGolfCandidate.Caps2833.Occupancy.RawAcceptance
import ShrincsGolfCandidate.F5_2871.OccComplete

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
abbrev Coords (r:Bool) (j:Fin 12) := Fin (axes r j).length
def physDigit (r:Bool) (j:Fin 12) (t:Bin r j) (i:Coords r j) := packedDigit (packedWord (rowCells r j) t.val) i.val
def selected {n:Nat} (mask:Nat):Finset (Fin n):=Finset.univ.filter (fun i=>mask.testBit i.val=true)
private theorem selected_before {n:Nat} (mask:Nat) (i:Fin n):
 selected (mask%2^i.val)=(selected mask).filter (fun j=>j < i):=by
  ext j;simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Fin.lt_def];tauto
theorem integer_rectangle [TableCorrect] (r:Bool) (j:Fin 12) (t:Bin r j) (mask:Nat) :
 readPrefix (prefixGrid r j.val (axes r j)) (target mask (axes r j) (packedWord (rowCells r j) t.val) 0)=
 rectangle (cellMass r j) (physDigit r j) t (selected mask) := by
  rw [read_target r j _ (axis_valid r j) (fits_physical r j)];unfold rectangle
  apply Finset.sum_congr rfl;intro v _
  have eqv:strict mask (axes r j) (packedWord (rowCells r j) v.val) (packedWord (rowCells r j) t.val) 0 ↔ ∀ i∈selected mask,physDigit r j v i < physDigit r j t i:=by simp [strict_iff,selected,physDigit]
  split <;> split <;> simp_all
def band (depth:Nat) {n:Nat} (i:Fin n):Nat:=if i.val<depth then 2^(depth-i.val-1) else 0
/-- The two reads emitted by the actual batched numeric evaluator are the physical CDF
rectangles used in the ordinary and both guarded coverage moment formulas. -/
theorem pair_exact [TableCorrect] (r:Bool) (j:Fin 12) (t:Bin r j) (depth mask:Nat):
 let ds:=axes r j
 pairAt (prefixGrid r j.val ds) mask depth ds (packedWord (rowCells r j) t.val) 0 1 (ds.prod-1) 0 =
 (rectangle (cellMass r j) (physDigit r j) t (selected mask),
  otherRectangle (cellMass r j) (physDigit r j) t (selected mask) (band depth)) :=by
 dsimp only
 have e:=pair_reads (prefixGrid r j.val (axes r j)) mask depth (axes r j) _ 0 1 0 0 (fits_physical r j t)
 simp only [zero_add,one_mul] at e
 rw [e,integer_rectangle]
 apply Prod.ext
 · rfl
 · simp only [Prod.snd,otherRectangle]
   apply Finset.sum_congr rfl;intro i _
   have subrect:=integer_rectangle r j t (mask%2^i.val)
   rw [selected_before mask i] at subrect
   rw [clipped_target,subrect]
   by_cases e:mask.testBit i.val=true <;> by_cases h:i.val<depth <;> simp [e,h,selected,band,Bool.eq_false_iff.mpr]
#print axioms pair_exact
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
private theorem fold_range (f:Nat→Nat) (acc:Nat) : ∀ n:Nat,
 (List.range n).foldl (fun x i=>x+f i) acc = acc+∑i∈Finset.range n,f i
| 0=>by simp
| n+1=>by simp [List.range_succ,fold_range f acc n,Finset.sum_range_succ,Nat.add_assoc]
private theorem chunk_succ (f:Nat→Nat) (n:Nat):chunkTotal f (n+1)=chunkTotal f n+f n := by cases n <;> simp [chunkTotal]
private theorem chunk_prefix (n:Nat) (f:Nat→Nat) : ∀ m:Nat,
 chunkTotal (fun k=>∑i∈Finset.range (min 32 (n-32*k)),f (32*k+i)) m=
 ∑i∈Finset.range (min n (32*m)),f i
| 0=>by simp [chunkTotal]
| m+1=>by
 rw [chunk_succ,chunk_prefix n f m]
 by_cases h:32*m≤n
 · have e:min n (32*(m+1))=32*m+min 32 (n-32*m):=by omega
   rw [e,min_eq_right h,Finset.sum_range_add]
 · have e:min n (32*m)=n:=by omega
   have d:min n (32*(m+1))=n:=by omega
   simp [e,d,show n-32*m=0 from by omega]

def valueAt (r:Bool) (j:Nat) (axis:List Nat) (d mask width side p i:Nat) :Nat:=
 let w:=packedWord (cells r j).2 i
 let t:=pairAt p mask d axis w 0 1 (axis.prod-1) 0
 let b:=2^width
 expected r j i * (Moments.geom (t.1*b) side * Moments.geom (t.2*b^side) side)
private theorem chunk_range (r:Bool) (j:Nat) (axis:List Nat) (d mask width side p start count:Nat) :
 mixedChunk r j axis d mask width side p start count=
 ∑i∈Finset.range count,valueAt r j axis d mask width side p (start+i) :=by
 unfold mixedChunk
 change (List.range count).foldl (fun x i=>x+valueAt r j axis d mask width side p (start+i)) 0 = _
 rw [fold_range,zero_add]
/-- The measured radix block packet covers every real CDF bin once, including a partial final block. -/
theorem measured_sum (r:Bool) (j:Fin 12) (ax:List Nat) (d mask width side:Nat):
 measured r j.val ax d mask width side =
 ∑t:Bin r j,valueAt r j.val ax d mask width side (prefixGrid r j.val ax) t.val :=by
 unfold measured
 simp only [lite_mixed,chunk_range,chunk_prefix]
 have e:min (rowSize r j) (32*((rowSize r j+31)/32))=rowSize r j:=by omega
 rw [e,Finset.sum_range]
#print axioms measured_sum
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Grid
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

def firstCount (r:Bool) (j:Fin 12) (mask:Nat) (t:Bin r j):Nat:=
 rectangle (cellMass r j) (physDigit r j) t (selected mask)
def siblingCount (r:Bool) (j:Fin 12) (depth mask:Nat) (t:Bin r j):Nat:=
 otherRectangle (cellMass r j) (physDigit r j) t (selected mask) (band depth)
def depthOf (j:Fin 12):Nat:=if j.val=11 then 3 else 4
def sideOf (j:Fin 12):Nat:=if j.val=5 ∨ j.val=11 then 13 else 11
def widthOf (j:Fin 12):Nat:=#[288,256,256,256,256,448,256,256,320,320,320,384][j.val]!
def radius (r:Bool) (j:Fin 12):Nat:=∑i:Coords r j,band (depthOf j) i
private theorem rectangle_cap [TableCorrect] (r:Bool) (j:Fin 12) (t:Bin r j) (s:Finset (Coords r j)):
 rectangle (cellMass r j) (physDigit r j) t s≤rankCount j.val:=by
 rw [←row_frequency_sum r j];unfold rectangle
 apply Finset.sum_le_sum;intro x _;split <;> simp [cellMass]
private theorem sibling_cap [TableCorrect] (r:Bool) (j:Fin 12) (m:Nat) (t:Bin r j):
 siblingCount r j (depthOf j) m t ≤ radius r j * rankCount j.val:=by
 unfold siblingCount otherRectangle radius;rw [Finset.sum_mul]
 apply Finset.sum_le_sum;intro i _;apply Nat.mul_le_mul_left;split
 · exact Nat.zero_le _
 · exact rectangle_cap r j t _
private theorem scalar_caps (r:Bool) (j:Fin 12):
 0<rankCount j.val ∧ 0<radius r j ∧
 rankCount j.val*((rankCount j.val)^(sideOf j-1)*((radius r j*rankCount j.val)^(sideOf j-1)))<2^(widthOf j):=by
 revert r j;decide +kernel
private theorem moment_cap [TableCorrect] (r:Bool) (j:Fin 12) (mask:Nat) (v o:Nat)
 (hv:v<sideOf j) (ho:o<sideOf j):
 Moments.moment (cellMass r j) (firstCount r j mask) (siblingCount r j (depthOf j) mask) v o < 2^(widthOf j):=by
 obtain ⟨nr,rr,cap⟩:=scalar_caps r j
 let n:=rankCount j.val
 let k:=radius r j*n
 have kp:0<k:=Nat.mul_pos rr nr
 unfold Moments.moment
 calc _ ≤ ∑ t:Bin r j,cellMass r j t*(n^v*k^o):=by
              apply Finset.sum_le_sum;intro x _;apply Nat.mul_le_mul_left
              exact Nat.mul_le_mul (Nat.pow_le_pow_left (rectangle_cap r j x _) _) (Nat.pow_le_pow_left (sibling_cap r j mask x) _)
      _=n*(n^v*k^o):=by rw [←Finset.sum_mul];unfold cellMass;rw [row_frequency_sum]
      _≤n*(n^(sideOf j-1)*k^(sideOf j-1)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right nr (by omega)) (Nat.pow_le_pow_right kp (by omega)))
      _<2^(widthOf j):=cap
/-- The selected numeric digit in the physical spectrum is exactly the desired mixed
moment, for every real table row and subset of coordinates, including off-diagonal powers. -/
theorem measured_moment [TableCorrect] (r:Bool) (j:Fin 12) (mask v o:Nat) (hv:v<sideOf j) (ho:o<sideOf j):
 let B:=2^(widthOf j);let s:=sideOf j
 ((measured r j.val (axes r j) (depthOf j) mask (widthOf j) s)/(B^s)^o%(B^s))/B^v%B =
 Moments.moment (cellMass r j) (firstCount r j mask) (siblingCount r j (depthOf j) mask) v o :=by
 dsimp only
 rw [measured_sum]
 have terms (t:Bin r j):valueAt r j.val (axes r j) (depthOf j) mask (widthOf j) (sideOf j) (prefixGrid r j.val (axes r j)) t.val =
  cellMass r j t * (Moments.geom (firstCount r j mask t*2^widthOf j) (sideOf j)*
   Moments.geom (siblingCount r j (depthOf j) mask t*(2^widthOf j)^sideOf j) (sideOf j)):=by
    unfold valueAt;dsimp only;rw [pair_exact r j t];rfl
 simp_rw [terms]
 exact Moments.kronecker_slot _ _ (by positivity) _ _ _ (fun i hi l hl=>moment_cap r j mask i l hi hl) v o hv ho
#print axioms measured_moment
end
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
private theorem sum_law {W D:Type} [Fintype W] [Fintype D] [DecidableEq D]
 (w:W→Nat) (a b:Finset D→W→Nat) (c:Finset D→Nat) (v o:Nat) :
 (∑t:W,(w t:ℤ)*(∑s∈(Finset.univ:Finset D).powerset,
 (-1:ℤ)^s.card*((a s t:ℤ)^v*(b s t:ℤ)^o*(c s:ℤ)))) =
 ∑s∈(Finset.univ:Finset D).powerset,(-1:ℤ)^s.card*(Moments.moment w (a s) (b s) v o:ℤ)*(c s:ℤ) := by
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro s _
 unfold Moments.moment
 rw [Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl;intro t _
 push_cast;ring

theorem ordinary_moments {W:Type} [Fintype W] (w:W→Nat) (d:W→Fin 4→Nat) (l:Fin 16) (c:Finset (Fin 4)→Nat) (v o:Nat) :
 weighted3 w (Round.hit d) (Round.other d l) c v o =
 ∑ s∈(Finset.univ:Finset (Fin 4)).powerset,(-1:ℤ)^s.card *
  (Moments.moment w (fun t=>rectangle w d t s) (fun t=>otherRectangle w d t s (fun i=>2^(3-i.val))) v o:ℤ) * (c s:ℤ) := by
 unfold weighted3
 have ma (t:W) (s:Finset (Fin 4)): mass w (Round.hit d t) s=(rectangle w d t s:ℤ):=mass_less w d t s
 simp only [ordinary_alternate,ma]
 exact sum_law .. 

theorem guard_moments {W:Type} [Fintype W] (last:Bool) (w:W→Nat) (d:W→Coordinate (guardShape last)→Nat)
 (l:Edge (guardShape last)) (v o:Nat) :
 weighted2 w (Round.hitG d) (Round.otherG d l) v o =
 ∑ s∈(Finset.univ:Finset (Coordinate (guardShape last))).powerset,(-1:ℤ)^s.card *
  (Moments.moment w (fun t=>rectangle w d t s) (fun t=>otherRectangle w d t s (fun i=>
    if i.val=(guardShape last).depth then 0 else 2^((guardShape last).depth-1-i.val))) v o:ℤ) := by
 unfold weighted2
 have ma (t:W) (s:Finset (Coordinate (guardShape last))): mass w (Round.hitG d t) s=(rectangle w d t s:ℤ):=mass_less w d t s
 simp only [guard_alternate,ma]
 simpa only [Nat.cast_one,mul_one] using sum_law w (fun s t=>rectangle w d t s)
    (fun s t=>otherRectangle w d t s fun i=>if i.val=(guardShape last).depth then 0 else 2^((guardShape last).depth-1-i.val))
    (fun _=>1) v o
#print axioms ordinary_moments
#print axioms guard_moments
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccLocal ShrincsGolfCandidate.F5_2871.OccFirewall
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {N W K E:Type} [Fintype N] [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K] [Fintype E]
theorem weightedLocal3 (H O U:Type) [Fintype H] [Fintype O] [Fintype U]
 (word:N→W) (wt:W→Nat) (he:∀w,frequency word w=wt w)
 (hit:W→W→K→Prop) (other:W→E×W→K→Prop) (cross:(U→E)→K→Prop) (c:Finset K→Nat)
 (ce:∀s:Finset K,(Finset.univ.filter (fun f:U→E=>∀d∈s,¬cross f d)).card=c s) :
 umean (N × (((H→N)×(O→E×N))×(U→E))) (fun p=>if (∀d:K,(∃i:H,hit (word p.1) (word (p.2.1.1 i)) d) ∨ (∃i:O,other (word p.1) ((p.2.1.2 i).1,word (p.2.1.2 i).2) d) ∨cross p.2.2 d) then (1:ℚ) else 0) =
 (weighted3 wt hit other c (Fintype.card H) (Fintype.card O):ℚ)/((Fintype.card N:ℚ)^(Fintype.card H+Fintype.card O+1)*(Fintype.card E:ℚ)^(Fintype.card O+Fintype.card U)) := by
   rw [localMean3 H O U (fun a b=> hit (word a) (word b)) (fun a b=>other (word a) (b.1,word b.2)) cross]
   apply congrArg (fun z:ℚ=>z/_)
   exact_mod_cast weighted3_eq H O U word wt he hit other cross c ce

theorem weightedLocal2 (H O:Type) [Fintype H] [Fintype O]
 (word:N→W) (wt:W→Nat) (he:∀w,frequency word w=wt w)
 (hit:W→W→K→Prop) (other:W→E×W→K→Prop) :
 umean (N × (H→N) × (O→E×N)) (fun p=>if (∀d:K,(∃i:H,hit (word p.1) (word (p.2.1 i)) d) ∨ (∃i:O,other (word p.1) ((p.2.2 i).1,word (p.2.2 i).2) d)) then (1:ℚ) else 0) =
 (weighted2 wt hit other (Fintype.card H) (Fintype.card O):ℚ)/((Fintype.card N:ℚ)^(Fintype.card H+Fintype.card O+1)*(Fintype.card E:ℚ)^(Fintype.card O)) := by
   rw [localMean2 H O (fun a b=> hit (word a) (word b)) (fun a b=>other (word a) (b.1,word b.2))]
   apply congrArg (fun z:ℚ=>z/_)
   exact_mod_cast weighted2_eq H O word wt he hit other
#print axioms weightedLocal3
#print axioms weightedLocal2
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.F5_2871.OccFirewall
open F5Caps2833.Address
set_option autoImplicit false
noncomputable section
open Classical
namespace Tape
abbrev Batch (I X:Type) := X×(I→X)
abbrev XY (I:Type) (j:Fin 12) := Batch I (BitVec (edgeWidth j.val)) × Batch I (BitVec (1+rBits j.val))
abbrev Sorted (I:Type) (r:Bool) := Batch I (Owner r) × ((j:Fin 12)→XY I j) × Batch I (BitVec (spareWidth r))
def byRow (I:Type) (r:Bool) : ((I→Fields r)×Fields r) ≃ Sorted I r where
  toFun p:=((p.2.1,fun i=>(p.1 i).1),fun j=>
     (((p.2.2.1 j),fun i=>(p.1 i).2.1 j),((p.2.2.2.1 j),fun i=>(p.1 i).2.2.1 j)),
    (p.2.2.2.2,fun i=>(p.1 i).2.2.2))
  invFun z:=(fun i=>(z.1.2 i,fun j=>(z.2.1 j).1.2 i,fun j=>(z.2.1 j).2.2 i,z.2.2.2 i),
    (z.1.1,fun j=>(z.2.1 j).1.1,fun j=>(z.2.1 j).2.1,z.2.2.1))
  left_inv _:=rfl
  right_inv _:=rfl

theorem total_rows {I:Type} [Fintype I] (p:Site) (read:Fields (siteRoute p)→Receipt) :
 fieldCost (I:=I) p read = umean (Sorted I (siteRoute p)) (fun z=>
   let raw:=(byRow I (siteRoute p)).symm z
   if bgsCoveredList (fieldHistory p read raw.1) (read raw.2) then 1 else 0) := by
   let f : ((I→Fields (siteRoute p))×Fields (siteRoute p))→ℚ :=
     fun z=>if bgsCoveredList (fieldHistory p read z.1) (read z.2) then 1 else 0
   exact (umean_prod f).symm.trans (umean_equiv (byRow I (siteRoute p)).symm f).symm
#print axioms total_rows
end Tape
end
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def asNibble (j:Fin 12) (width:edgeWidth j.val=4) : BitVec (edgeWidth j.val) ≃ Nibble :=
 (finBits _).symm.trans (finCongr (show 2^(edgeWidth j.val)=16 by rw [width];decide))
abbrev Rest (I:Type) (j:Fin 12) := BitVec (edgeWidth j.val) × Batch I (BitVec (1+rBits j.val))
def dropDonor (I:Type) (j:Fin 12) (h:edgeWidth j.val=4) : XY I j ≃ (I→Nibble) × Rest I j where
 toFun v:=(fun i=>asNibble j h (v.1.2 i),v.1.1,v.2)
 invFun v:=((v.2.1,fun i=>(asNibble j h).symm (v.1 i)),v.2.2)
 left_inv v:=by simp only [Equiv.symm_apply_apply,Prod.eta]
 right_inv v:=by simp only [Equiv.apply_symm_apply,Prod.eta]

def donorView (I:Type) (ix:Fin 5→Fin 12) (h:∀j,edgeWidth (ix j).val=4) :
 ((j:Fin 5)→XY I (ix j)) ≃ (Fin 5→I→Nibble) × ((j:Fin 5)→Rest I (ix j)) where
 toFun v:=(fun j=>(dropDonor I _ (h j) (v j)).1,fun j=>(dropDonor I _ (h j) (v j)).2)
 invFun v:=fun j=>(dropDonor I _ (h j)).symm (v.1 j,v.2 j)
 left_inv v:=by funext j;simp only [Prod.eta,Equiv.symm_apply_apply]
 right_inv v:=by apply Prod.ext <;> funext j <;> simp only [Equiv.apply_symm_apply]

theorem band_flag_bound {I:Type} [Fintype I] [DecidableEq I] (ix:Fin 5→Fin 12) (h:∀j,edgeWidth (ix j).val=4) :
 umean ((j:Fin 5)→XY I (ix j)) (fun v=>if BU_Upper_Coords ((donorView I ix h v).1) then 1 else 0)
   ≤ interp (pBUHi (Fintype.card I)) := by
   let f:(Fin 5→I→Nibble) × ((j:Fin 5)→Rest I (ix j))→ℚ :=
      fun v=>if BU_Upper_Coords v.1 then 1 else 0
   rw [show (fun v=>if BU_Upper_Coords ((donorView I ix h v).1) then (1:ℚ) else 0)=
        (fun v=>f (donorView I ix h v)) from rfl,umean_equiv]
   letI : Nonempty ((j:Fin 5)→Rest I (ix j)):=⟨fun _=>(0,0,fun _=>0)⟩
   unfold f;rw [umean_prod]
   apply le_trans _ (umean_BU_coords_le I)
   apply le_of_eq;apply umean_congr;intro a
   exact umean_const ((j:Fin 5)→Rest I (ix j)) (if BU_Upper_Coords a then 1 else 0)
#print axioms band_flag_bound
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccFirewall
set_option autoImplicit false
noncomputable section
open Classical

abbrev firstRow (i:Fin 6) : Fin 12 := Fin.castAdd 6 i
abbrev lastRow (i:Fin 6) : Fin 12 := Fin.natAdd 6 i
private def byHalves (X:Fin 12→Type) :
 ((i:Fin 12)→X i) ≃ ((i:Fin 6)→X (firstRow i)) × ((i:Fin 6)→X (lastRow i)) :=
 (Equiv.piCongrLeft X (finSumFinEquiv : Fin 6 ⊕ Fin 6 ≃ Fin 12)).symm.trans
  (Equiv.sumPiEquivProdPi (fun v:Fin 6 ⊕ Fin 6=>X (finSumFinEquiv v)))

abbrev FirstHalf (I:Type) (r:Bool) := Batch I (Owner r) × ((i:Fin 6)→XY I (firstRow i))
abbrev LastHalf (I:Type) (r:Bool) := ((i:Fin 6)→XY I (lastRow i)) × Batch I (BitVec (spareWidth r))
def separate (I:Type) (r:Bool) : Sorted I r ≃ FirstHalf I r × LastHalf I r where
  toFun z:=((z.1,(byHalves (XY I) z.2.1).1),(byHalves (XY I) z.2.1).2,z.2.2)
  invFun z:=(z.1.1,(byHalves (XY I)).symm (z.1.2,z.2.1),z.2.2)
  left_inv z:=by simp only [Equiv.symm_apply_apply,Prod.eta]
  right_inv z:=by simp only [Equiv.apply_symm_apply,Prod.eta]

theorem half_mean {I:Type} [Fintype I] (r:Bool) (F:Sorted I r→ℚ) :
  umean (Sorted I r) F=umean (FirstHalf I r × LastHalf I r) (fun z=>F ((separate I r).symm z)) :=
   (umean_equiv (separate I r).symm F).symm
#print axioms half_mean
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
variable {I:Type} [Fintype I] [DecidableEq I]
abbrev Fn (I:Type) := (I→Owner)→Owner→ℚ
structure Bounded (I:Type) [Fintype I] [DecidableEq I] where
  eval:Fn I
  mat:Mat
  nonneg:∀p t,0≤eval p t
  bound:∀p t,eval p t ≤ interp (read mat (sameRecent p t).card (sameOwner p t).card)

def endPrice {X:Type} [Fintype X] [Nonempty X] (s:GuardShape) (hd:2≤2^s.depth)
 (digits:X→Coordinate s→Nat) (n:Nat→Nat→Nat) (h:GuardLocal s digits n) : Bounded I where
 eval p t:=umean (Edge s) fun l=>umean (I→Edge s) fun r=>umean X fun w=>umean (I→X) fun wi=>
   if covG s digits p t l r w wi then (1:ℚ) else 0
 mat:=DP.terminal n (2^s.depth) (Fintype.card I)
 nonneg _ _:=umean_nonneg fun _=>umean_nonneg fun _=>umean_nonneg fun _=>umean_nonneg fun _=>by split <;> norm_num
 bound p t:=termG_round_bound s hd digits n h p t

def guardPrice {X:Type} [Fintype X] [Nonempty X]
 (digits:X→Coordinate shapeG→Nat) (n:Nat→Nat→Nat) (h:GuardLocal shapeG digits n) (old:Bounded I) : Bounded I where
 eval p t:=umean Nibble fun l=>umean (I→Nibble) fun r=>umean X fun w=>umean (I→X) fun wi=>
   (if covG shapeG digits p t l r w wi then (1:ℚ) else 0)*old.eval (fun i=>(p i).shift (r i)) (t.shift l)
 mat:=step (Fintype.card I) (bins 16 (Fintype.card I)) (DP.guardKernel n (Fintype.card I)) old.mat
 nonneg _ _:=umean_nonneg fun _=>umean_nonneg fun _=>umean_nonneg fun _=>umean_nonneg fun _=>
   mul_nonneg (by split <;> norm_num) (old.nonneg _ _)
 bound p t:=stepG_round_bound digits n h p t old.mat old.eval old.nonneg old.bound

def regularPrice {X:Type} [Fintype X] [Nonempty X]
 (digits:X→Fin 4→Nat) (n:Nat→Nat→Nat→Nat) (h:OrdinaryLocal digits n) (old:Bounded I) : Bounded I where
 eval p t:=umean Nibble fun l=>umean (I→Nibble) fun r=>umean X fun w=>umean (I→X) fun wi=>
   (if covGL digits p t l r w wi then (1:ℚ) else 0)*old.eval (fun i=>(p i).shift (r i)) (t.shift l)
 mat:=step (Fintype.card I) (bins 16 (Fintype.card I)) (DP.ordinaryKernel n (Fintype.card I)) old.mat
 nonneg _ _:=umean_nonneg fun _=>umean_nonneg fun _=>umean_nonneg fun _=>umean_nonneg fun _=>
   mul_nonneg (by split <;> norm_num) (old.nonneg _ _)
 bound p t:=stepGL_round_bound digits n h p t old.mat old.eval old.nonneg old.bound

theorem startPrice (d:Nat) (lo:2≤d) (hi:d≤16) (P:Bounded I) :
  umean (Fin d) (fun x=>umean (I→Fin d) fun f=>P.eval (fun i=>startOwner hi (f i)) (startOwner hi x))
  ≤ interp (initial (Fintype.card I) (bins d (Fintype.card I)) (bins 1 (Fintype.card I)) P.mat) :=
  initial_round_bound d lo hi P.mat P.eval P.bound
#print axioms startPrice
#print axioms guardPrice
#print axioms regularPrice
#print axioms endPrice
end
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy.Round
open ShrincsGolfCandidate.F5_2871
open OccOwner OccNumeric OccFirewall
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
private theorem recent_initial {I:Type} [Fintype I] [DecidableEq I] (x:Nibble) (f:I→Nibble)
 (a:Nibble) (g:I→Nibble) :
 sameRecent (fun i=>(⟨g i,f i⟩:Owner)) ⟨a,x⟩=sameRecent (fun i=> startOwner (d:=16) (by decide) (f i)) (startOwner (by decide) x) ∧
 sameRecent (fun i=>(⟨g i,f i⟩:Owner)) ⟨a,x⟩=sameOwner (fun i=> startOwner (d:=16) (by decide) (f i)) (startOwner (by decide) x) := by
   constructor <;> ext i <;> simp [sameRecent,sameOwner,startOwner,Fin.ext_iff]

/-- At the entrance to physical row six, the previous older nibble may depend on all
other observed coordinates, including the freshly sampled row-five labels themselves.
The promoted continuation still costs the original sixteen-way initial diagonal. -/
theorem middle_diagonal {I:Type} [Fintype I] [DecidableEq I] (P:Bounded I)
 (older:Nibble→(I→Nibble)→I→Nibble) (target:Nibble→(I→Nibble)→Nibble) :
 umean Nibble (fun x=>umean (I→Nibble) (fun f=>
    let t:Owner:=⟨target x f,x⟩
    P.eval (fun i=>promote t ⟨older x f i,f i⟩) t)) ≤
 interp (initial (Fintype.card I) (bins 16 (Fintype.card I)) (bins 1 (Fintype.card I)) P.mat) := by
   let D (a:I→Owner) (t:Owner):=interp (read P.mat (sameRecent a t).card (sameOwner a t).card)
   have hi:=initial_round_bound (I:=I) 16 (by decide) (by decide) P.mat D (fun _ _=>le_rfl)
   apply le_trans _ hi
   apply umean_mono;intro x
   apply umean_mono;intro f
   let t:Owner:=⟨target x f,x⟩
   let prior:I→Owner:=fun i=>⟨older x f i,f i⟩
   have e:=promote_sets prior t
   have h:=P.bound (fun i=>promote t (prior i)) t
   rw [e.1,e.2] at h
   have heq:=recent_initial x f (target x f) (older x f)
   change P.eval (fun i=>promote t (prior i)) t ≤ interp (read P.mat _ _)
   rw [←heq.1,←heq.2]
   exact h
#print axioms middle_diagonal
end
end F5Caps2833.Occupancy.Round
end

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
abbrev Draw (j:Nat) := Fin (2^(1+Tape.rBits j))
def oDigits (r:Bool) (j:Nat) (k:Draw j) (d:Fin 4) := ShrincsGolfCandidate.Caps2833.Forest.Rows.digit r j k.val d.val
def gDigits (r:Bool) (j:Nat) {s:GuardShape} (k:Draw j) (d:Coordinate s) := ShrincsGolfCandidate.Caps2833.Forest.Rows.digit r j k.val d.val
def IsOrd (j:Nat) : Prop := j<5 ∨ 6≤j ∧ j<11
structure Quotients (r:Bool) : Prop where
 ordinary:∀ j,IsOrd j→Round.OrdinaryLocal (oDigits r j) (gl (row r j))
 guard5:Round.GuardLocal shapeG (gDigits r 5) (gu (row r 5))
 guard11:Round.GuardLocal shapeL (gDigits r 11) (gu (row r 11))

variable {I:Type} [Fintype I] [DecidableEq I]
private def layer (r:Bool) (a:Quotients r) (off k:Nat) (ho:off=0 ∨ off=6) (hk:k<5) (old:Round.Bounded I) : Round.Bounded I :=
 let j:=off+4-k
 have hj:IsOrd j:=by dsimp [IsOrd,j];omega
 Round.regularPrice (oDigits r j) (gl (row r j)) (a.ordinary j hj) old
private theorem layer_mat (r:Bool) (a:Quotients r) (off k:Nat) (ho:off=0 ∨ off=6) (hk:k<5) (old:Round.Bounded I) :
 (layer r a off k ho hk old).mat=step (Fintype.card I) (bins 16 (Fintype.card I))
   (DP.ordinaryKernel (gl (row r (off+4-k))) (Fintype.card I)) old.mat := rfl
def priced5 (r:Bool) (a:Quotients r) (off:Nat) (ho:off=0 ∨ off=6) (old:Round.Bounded I) : Round.Bounded I :=
 layer r a off 4 ho (by decide) <| layer r a off 3 ho (by decide) <| layer r a off 2 ho (by decide) <|
 layer r a off 1 ho (by decide) <| layer r a off 0 ho (by decide) old
theorem priced5_mat (r:Bool) (a:Quotients r) (off:Nat) (ho:off=0 ∨ off=6) (old:Round.Bounded I) :
  (priced5 r a off ho old).mat=reg5 r (Fintype.card I) off old.mat := by
   simp only [priced5,layer_mat,reg5,show List.range 5=[0,1,2,3,4] by decide,List.foldl_cons,List.foldl_nil]
def lowP (r:Bool) (a:Quotients r) : Round.Bounded I :=
 priced5 r a 6 (Or.inr rfl) (Round.endPrice shapeL (by decide) (gDigits r 11) _ a.guard11)
def midP (r:Bool) (a:Quotients r) : Round.Bounded I :=
 priced5 r a 0 (Or.inl rfl) (Round.guardPrice (gDigits r 5) _ a.guard5 (lowP r a))
def highP (r:Bool) (a:Quotients r) : Round.Bounded I :=
 priced5 r a 0 (Or.inl rfl) (Round.endPrice shapeG (by decide) (gDigits r 5) _ a.guard5)
theorem lowP_mat (r:Bool) (a:Quotients r) : (lowP (I:=I) r a).mat=low r (Fintype.card I) := by
   rw [lowP,priced5_mat] <;> rfl
theorem midP_mat (r:Bool) (a:Quotients r) : (midP (I:=I) r a).mat=mid r (Fintype.card I) := by
   rw [midP,priced5_mat];change reg5 _ _ _ (step _ _ _ (lowP _ _).mat)=_;rw [lowP_mat] <;> rfl
theorem highP_mat (r:Bool) (a:Quotients r) : (highP (I:=I) r a).mat=high r (Fintype.card I) := by
   rw [highP,priced5_mat] <;> rfl
#print axioms midP_mat
end
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.BgsCode
set_option autoImplicit false
set_option maxHeartbeats 1500000
def readField (p:Site) (r:Bool) (z:Fields r) : Receipt where
 pos:=p
 initialOwner:=⟨z.1.toNat%16,Nat.mod_lt _ (by decide)⟩
 edge j:=⟨(z.2.1 j).toNat%16,Nat.mod_lt _ (by decide)⟩
 digit j i:=ShrincsGolfCandidate.Caps2833.Forest.Rows.digit r j.val (z.2.2.1 j).toNat i.val

private theorem edge_bound (p:Site) (r:Bool) (z:Fields r) (j:Fin 12) :
  ((readField p r z).edge j).val<2^depth j := by
   have h:edgeWidth j.val=depth j:=rfl
   exact lt_of_le_of_lt (Nat.mod_le _ _) (h ▸ (z.2.1 j).isLt)

theorem ordinaryFields {I:Type} [Fintype I] (p:Site) (r:Bool) (j:Fin 12) (ordinary:j.val≠11)
 (h:I→Fields r) (t:Fields r)
 (d:∀k:Fin 4,rowDirect (history (fun i=>readField p r (h i))) (readField p r t) j ⟨k.val,by omega⟩) :
 Round.covGL (Replay.oDigits r j.val) (fun i=>owner (readField p r (h i)) j.val) (owner (readField p r t) j.val)
  ((readField p r t).edge j) (fun i=>(readField p r (h i)).edge j)
  (t.2.2.1 j).toFin (fun i=>((h i).2.2.1 j).toFin) := by
  exact ordinary_project (fun i=>readField p r (h i)) (readField p r t) j ordinary d

theorem guardedFields {I:Type} [Fintype I] (p:Site) (r:Bool) (j:Fin 12)
 (s:GuardShape) (guard:j.val=5 ∨ j.val=11) (depth_ok:s.depth=depth j) (hs:s.depth<5)
 (h:I→Fields r) (t:Fields r)
 (d:∀k:Coordinate s,rowDirect (history (fun i=>readField p r (h i))) (readField p r t) j
     ⟨k.val,by have := k.isLt; omega⟩) :
 Round.covG s (Replay.gDigits r j.val) (fun i=>owner (readField p r (h i)) j.val) (owner (readField p r t) j.val)
  (gEdge j s (readField p r t)) (fun i=>gEdge j s (readField p r (h i)))
  (t.2.2.1 j).toFin (fun i=>((h i).2.2.1 j).toFin) := by
  exact guard_project (fun i=>readField p r (h i)) (readField p r t) j s guard depth_ok hs
   (depth_ok.symm ▸ edge_bound p r t j) (fun i=>depth_ok.symm ▸ edge_bound p r (h i) j) d
#print axioms ordinaryFields
#print axioms guardedFields
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

def pool (n:Nat) (h:Fin n→Hit) :=List.ofFn fun i=>rawReceipt (h i)
def orderedPool (n:Nat) (t:Fin n→Free) :=List.ofFn fun i=>freeRead (t i)
theorem raw_pool (n:Nat) (t:Fin n→Free) : pool n (histories (Fin n) t)=orderedPool n t := by
   simp only [pool,orderedPool,history_read]

def selectedCharge {n:Nat} (pick:(Fin n→Hit)→BitVec 256→List Receipt) (h:Fin n→Hit) :ℚ :=
  (Fintype.card {u:BitVec 256//selected (bgsCoveredList (pick h u)) u}:ℚ)/2^256
def fullCharge (n:Nat) (t:Fin n→Free) :ℚ :=
  (Fintype.card {a:Free//bgsCoveredList (orderedPool n t) (freeRead a)}:ℚ)/2^256

/-- An adaptive history sublist chosen after reading the challenge is safe under raw
coverage whenever it comes from the same independent reservoir. Donor order, repetitions
and dependence on the challenge do not require a separate sampling assumption. -/
theorem selected_pool_bound (n:Nat) (pick:(Fin n→Hit)→BitVec 256→List Receipt)
 (sub:∀h u,pick h u⊆pool n h) :
 umean (Fin n→Hit) (selectedCharge pick)≤umean (Fin n→Free) (fullCharge n) := by
   rw [←umean_equiv (histories (Fin n)) (selectedCharge pick)]
   apply umean_mono;intro t
   have h:=subset_charge (pool n (histories (Fin n) t)) (pick (histories (Fin n) t)) (sub _)
   rw [raw_pool] at h
   unfold selectedCharge fullCharge
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact_mod_cast h
#print axioms selected_pool_bound
end
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccFirewall ShrincsGolfCandidate.F5_2871.OccNumeric
open F5Caps2839.BiasedLaw
set_option autoImplicit false
noncomputable section
open Classical

theorem selected_fresh (pick:(Fin life→Hit)→BitVec 256→List Receipt)
 (sub:∀h u,pick h u⊆pool life h) :
 umean (Fin life→Hit) (selectedCharge pick)≤freshCoverage freeRead := by
   apply (selected_pool_bound life pick sub).trans
   apply le_of_eq
   rw [←physical_challenge_eq]
   change _=umean _ physicalCharge
   rw [←umean_equiv (histories (Fin life)) physicalCharge]
   apply umean_congr
   intro h
   unfold physicalCharge fullCharge orderedPool
   simp_rw [history_read]
   rw [raw_cover_card]

#print axioms selected_fresh
end
end F5Caps2833.Occupancy.Tape
end
