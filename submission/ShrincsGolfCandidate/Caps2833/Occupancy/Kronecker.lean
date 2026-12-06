import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal
import ShrincsGolfCandidate.Caps2833.Occupancy.Filter

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Moments
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

def geom (x:Nat) : Nat→Nat
 | 0=>0
 | s+1=>1+x*geom x s

theorem geom_closed (x n:Nat) (hp:0<x) : geom x n*(x-1)+1=x^n := by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
 induction n with
 | zero=>simp [geom]
 | succ n ih=>
   simp only [geom,Nat.succ_sub_one] at ih ⊢
   rw [pow_succ,←ih]
   simp only [Nat.succ_eq_add_one]
   ring

theorem certified_geom {x n g:Nat} (hx:1<x) (ck:g*(x-1)+1=x^n) : g=geom x n := by
 have eq:=geom_closed x n (by omega)
 have h:g*(x-1)=geom x n*(x-1):=by omega
 exact Nat.eq_of_mul_eq_mul_right (by omega) h

theorem geometric (B a:Nat) : ∀n, geom (a*B) n=enc B n (fun v=>a^v)
 | 0=>rfl
 | n+1=>by
   rw [geom,geometric B a n,enc]
   simp only [pow_zero,pow_succ',enc_scale]
   ac_rfl

theorem pack_pair (B a b s:Nat) :
 geom (a*B) s*geom (b*B^s) s=enc (B^s) s (fun o=>enc B s (fun v=>a^v*b^o)) := by
   rw [geometric (B^s) b s,←enc_scale]
   apply enc_congr;intro o _
   rw [geometric B a s,Nat.mul_comm,←enc_scale]
   apply enc_congr;intro v _
   exact Nat.mul_comm _ _

private theorem enc_lt {B:Nat} (hB:0<B) : ∀n f,(∀i<n,f i<B)→enc B n f<B^n
 | 0,_,_=>by simp [enc]
 | n+1,f,h=>by
     let t:=enc B n (fun i=>f (i+1))
     have ht:t<B^n:=enc_lt hB n _ (fun i hi=>h _ (by omega))
     change f 0+B*t<B^(n+1)
     calc _<B+B*t:=Nat.add_lt_add_right (h 0 (by omega)) _
          _=B*(t+1):=by ring
          _≤B*(B^n):=Nat.mul_le_mul_left B ht
          _=_:=by rw [pow_succ']

/-- Product of two geometrical series describes every mixed moment, including off-triangle
coefficients. The latter are bounded, so none can invalidate a retained coefficient. -/
theorem kronecker_slot {W:Type} [Fintype W] (B s:Nat) (hB:0<B) (wt a b:W→Nat)
 (bound:∀v<s,∀o<s,moment wt a b v o<B) (v o:Nat) (hv:v<s) (ho:o<s) :
 ((∑x,wt x*(geom (a x*B) s*geom (b x*B^s) s))/(B^s)^o%(B^s))/B^v%B=moment wt a b v o := by
 have shape : (∑x,wt x*(geom (a x*B) s*geom (b x*B^s) s))=
   enc (B^s) s (fun j=>enc B s (fun i=>moment wt a b i j)) := by
   simp_rw [pack_pair,←enc_scale]
   rw [sum_enc]
   apply enc_congr;intro j _
   exact sum_enc B s _
 rw [shape,enc_slot (Nat.pow_pos hB) _ (fun j hj=>enc_lt hB s _ (fun i hi=>bound i hi j hj)) _ ho]
 exact enc_slot hB _ (fun i hi=>bound i hi o ho) _ hv
#print axioms certified_geom
#print axioms kronecker_slot
end F5Caps2833.Occupancy.Moments
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
def readPrefix (p i:Nat) := (p >>> (17*i))%131072

def pairAt (p mask depth:Nat) : List Nat→Nat→Nat→Nat→Nat→Nat→Nat×Nat
 | [],_,_,_,adr,other=>(readPrefix p adr,other)
 | D::rest,w,k,stride,adr,other=>
   let coordinate:=w%32
   let useMask:=mask.testBit k
   let addr':=if useMask then adr-(D-1-coordinate)*stride else adr
   let other':=if !useMask && decide (k<depth) then other+(2^(depth-k-1))*readPrefix p adr else other
   pairAt p mask depth rest (w/32) (k+1) (stride*D) addr' other'

def mixedChunk (r:Bool) (j:Nat) (axis:List Nat) (depth mask stride side p start count:Nat) : Nat :=
 let src:=cells r j
 let B:=2^stride
 (List.range count).foldl (fun total o=>
   let i:=start+o
   let w:=cell src.2 i / 65536
   let pair:=pairAt p mask depth axis w 0 1 (axis.prod-1) 0
   let G:=Moments.geom (pair.1*B) side * Moments.geom (pair.2*(B^side)) side
   total+expected r j i*G) 0
end F5Caps2833.Occupancy.Grid
end
