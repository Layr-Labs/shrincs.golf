import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore
import Mathlib.Data.Nat.Bitwise

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid
set_option autoImplicit false
/-- Group exactly the physical rows in 32-cell chunks, in ascending physical CDF order. -/
def chunkTotal (f:Nat→Nat) : Nat→Nat
| 0=>0
| 1=>f 0
| n+2=>chunkTotal f (n+1)+f (n+1)
def measured (r:Bool) (j:Nat) (axis:List Nat) (d mask width side:Nat) : Nat :=
 let n:=(ShrincsGolfCandidate.Caps2833.Forest.Rows.cells r j).1
 let grid:=prefixGrid r j axis
 chunkTotal (fun k=>Lite.mixedChunk r j axis d mask width side grid (32*k) (min 32 (n-32*k))) ((n+31)/32)
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy

theorem middle_guard {history : List Receipt} {t : Receipt} (covered : bgsCoveredList history t) :
  ∃ h∈history,h.pos=t.pos ∧ ownerNat h 5=ownerNat t 5 ∧
   h.edge 5=t.edge 5 ∧ t.digit 5 4 ≤ h.digit 5 4 := by
   rcases covered 5 4 (by decide) with direct | contra
   · rcases direct with ⟨h,hh,eqp,eqo,hw⟩
     exact ⟨h,hh,eqp,eqo,by simpa only [meets,depth,show (5:Fin 12).val≠11 by decide,
        ↓reduceIte,show (4:Fin 5).val=4 by decide] using hw⟩
   · exact False.elim (contra.1.1 rfl)

theorem final_guard {history : List Receipt} {t : Receipt} (covered : bgsCoveredList history t) :
  ∃ h∈history,h.pos=t.pos ∧ ownerNat h 11=ownerNat t 11 ∧
   h.edge 11=t.edge 11 ∧ t.digit 11 3 ≤ h.digit 11 3 := by
   rcases covered 11 3 (by decide) with direct | contra
   · rcases direct with ⟨h,hh,eqp,eqo,hw⟩
     exact ⟨h,hh,eqp,eqo,by simpa only [meets,depth,show (11:Fin 12).val=11 by decide,
        ↓reduceIte,show (3:Fin 5).val=3 by decide] using hw⟩
   · exact False.elim (contra.1.2 rfl)

theorem no_match {hist : List Receipt} (t : Receipt) (disjoint : ∀h∈hist,h.pos≠t.pos) :
   ¬ bgsCoveredList hist t := by
   intro hc;rcases middle_guard hc with ⟨h,hm,hp,_⟩;exact disjoint h hm hp

#print axioms no_match
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Mask
set_option autoImplicit false
set_option maxHeartbeats 1000000
abbrev Cell := BitVec 17
def mask (b:Bool) : Cell := if b then BitVec.allOnes 17 else 0
def sum : (n:Nat)→(Fin n→Nat)→Nat
| 0,_=>0
| n+1,f=>f 0+sum n (fun i=>f i.succ)
def pack : (n:Nat)→(Fin n→Cell)→BitVec (17*n)
| 0,_=>0
| n+1,f=>pack n (fun i=>f i.succ) ++ f 0

private theorem and_pair {k l:Nat} (a c:BitVec k) (b d:BitVec l) :
 (a++b) &&& (c++d)=(a&&&c)++(b&&&d) := by
   apply BitVec.eq_of_getLsbD_eq;intro n hn
   simp only [BitVec.getLsbD_and,BitVec.getLsbD_append];split <;> rfl
theorem pack_filter : ∀ (n:Nat) (f:Fin n→Cell) (ok:Fin n→Bool),
 pack n f &&& pack n (fun i=>mask (ok i)) = pack n (fun i=>if ok i then f i else 0)
 | 0,_,_=>by apply BitVec.eq_of_getLsbD_eq;intro i hi;omega
 | n+1,f,ok=>by
   change (pack n _ ++ f 0) &&& (pack n _ ++ mask (ok 0))=pack n _ ++ _
   rw [and_pair,pack_filter n (fun i=>f i.succ) (fun i=>ok i.succ)]
   congr 1
   change f 0 &&& mask (ok 0) = (if ok 0 then f 0 else 0)
   unfold mask
   by_cases b:ok 0=true
   · simp only [b,↓reduceIte,BitVec.and_allOnes]
   · simp only [if_neg b]
     apply BitVec.eq_of_getLsbD_eq;intro i hi
     rw [BitVec.getLsbD_and]
     have h:((0:BitVec 17).getLsbD i)=false:=by simp
     rw [h,Bool.and_false]


private theorem appendNat {hi lo : Nat} (x:BitVec hi) (y:BitVec lo) :
 (x++y).toNat=y.toNat+x.toNat*2^lo := by
 let t:=x++y
 have hr: t.toNat /2^lo<2^hi := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    (by simpa only [Nat.pow_add] using t.isLt)
 have low: (t.extractLsb' 0 lo).toNat=y.toNat := congrArg BitVec.toNat BitVec.extractLsb'_append_eq_right
 have high: (t.extractLsb' lo hi).toNat=x.toNat := congrArg BitVec.toNat BitVec.extractLsb'_append_eq_left
 simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt hr] at low high
 change t.toNat=_
 rw [←low,←high,Nat.mul_comm _ (2^lo)]
 exact (Nat.mod_add_div t.toNat (2^lo)).symm

theorem residue : ∀ (n:Nat) (f:Fin n→Cell),
 (pack n f).toNat%131071 = (sum n (fun i=>(f i).toNat))%131071
| 0,_=>rfl
| n+1,f=>by
  change (pack n _ ++ f 0).toNat%131071=(_ + sum n _)%131071
  rw [appendNat]
  let t:=(pack n (fun i=>f i.succ)).toNat
  let s:=sum n (fun i=>(f i.succ).toNat)
  have ih : t%131071=s%131071:=residue n _
  change ((f 0).toNat+t*131072)%131071=((f 0).toNat+s)%131071
  rw [show (f 0).toNat+t*131072=(f 0).toNat+t+131071*t by omega,Nat.add_mul_mod_self_left,Nat.add_mod,Nat.add_mod (f 0).toNat s,ih]

theorem selected_sum (n:Nat) (f:Fin n→Cell) (ok:Fin n→Bool)
 (bound:sum n (fun i=>if ok i then (f i).toNat else 0) <131071) :
 ((pack n f &&& pack n (fun i=>mask (ok i))).toNat)%131071 =
 sum n (fun i=>if ok i then (f i).toNat else 0) := by
 rw [pack_filter,residue]
 have eq: (fun i:Fin n=>(if ok i then f i else 0).toNat)=(fun i=>if ok i then (f i).toNat else 0) := by
   funext i;cases b:ok i <;> rfl
 rw [eq,Nat.mod_eq_of_lt bound]
#print axioms selected_sum
end F5Caps2833.Occupancy.Mask
end
