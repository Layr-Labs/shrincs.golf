import ShrincsGolfCandidate.Caps2833.Signer.ActiveSites

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def leaf (r : Bool) (l lf : Nat) : Nat :=
  if l=3 then if lf<124 then 512+lf else 256+lf-62 else 2^(height r l)+lf

def sibling (i : Nat) := if i%2=0 then i+1 else i-1

theorem word_flip : ∀ i : Fin 2048, ((BitVec.ofNat 64 i.val) ^^^ 1#64)=BitVec.ofNat 64 (sibling i) := by
  decide +kernel

theorem origin (p : Logical.Position) (l : Fin 4) :
    leaf (route p) l (leafId p l)=2^((params (route p) l).height)+pathIndex p l ∧
    firstLevel p l+(params (route p) l).height=height (route p) l := by
  fin_cases l <;> by_cases hp : p.1.val<124 <;>
    simp [leaf,height,params,route,pathIndex,firstLevel,leafId,Address.physical,Address.deep,hp] <;> split_ifs at * <;> norm_num at * <;> omega

theorem children (h d i : Nat) (live : d<h) :
    2*(2^(h-(d+1))+i)=2^(h-d)+2*i ∧ 2*(2^(h-(d+1))+i)+1=2^(h-d)+(2*i+1) := by
  rw [show h-d=(h-(d+1))+1 by omega,pow_succ]
  omega

theorem sibling_row (n i : Nat) : sibling (2^(n+1)+i)=2^(n+1)+sibling i := by
  rw [pow_succ]
  simp only [sibling,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  by_cases h : i%2=0 <;> simp [h] <;> omega

theorem next_row (n i : Nat) : (2^(n+1)+i)/2=2^n+i/2 := by rw [pow_succ];omega

/-- Each iteration of the heap copy reads the 24-byte sibling and shifts the heap index right. -/
def fromHeap (heap : Nat→Logical.Dig) : Nat→Nat→List Nat
 | 0,_=>[]
 | n+1,i=>project 112 (heap (sibling i))::fromHeap heap n (i/2)

theorem read_path (heap : Nat→Logical.Dig) (row : Nat→Nat→Logical.Dig) (n level index : Nat) (hi:index<2^n)
    (alignedRows : ∀d,d<n→∀j,j<2^(n-d)→heap (2^(n-d)+j)=row (level+d) j) :
    fromHeap heap n (2^n+index)=siblings row n level index := by
  induction n generalizing level index with
  | zero=>rfl
  | succ n ih=>
    rw [fromHeap,siblings,sibling_row,next_row]
    have mate:sibling index<2^(n+1):=by
      unfold sibling
      rw [pow_succ] at hi ⊢
      split <;> omega
    have eq:=alignedRows 0 (by omega) (sibling index) (by simpa using mate)
    simp only [Nat.sub_zero,Nat.add_zero] at eq
    rw [eq]
    apply congrArg (List.cons _)
    apply ih
    · rw [pow_succ] at hi;omega
    · intro d hd j hj
      have ex:=alignedRows (d+1) (by omega) j (by simpa using hj)
      simpa only [Nat.succ_sub_succ_eq_sub,show level+(d+1)=level+1+d by omega] using ex

theorem selected_path (h : Hash) (sk : SecretKey) (p : Logical.Position) (l : Fin 4) (heap : Nat→Dig)
    (m : ∀d i,d≤height (route p) l→Live (route p) l d i→
      heap (2^(height (route p) l-d)+i)=treeRow h (start h sk) (route p) l (treeId p l) d i) :
    fromHeap heap (params (route p) l).height (leaf (route p) l (leafId p l)) =
      authWith h (start h sk) p l := by
  let row : Rows := fun d i=>heap (2^(height (route p) l-d)+i)
  have size:=(origin p l).2
  rw [(origin p l).1]
  refine Eq.trans (read_path heap row (params (route p) l).height (firstLevel p l) (pathIndex p l) (pathIndex_lt p l) ?_) ?_
  · intro d hd j hj
    dsimp [row]
    rw [show (params (route p) l).height-d=height (route p) l-(firstLevel p l+d) by omega]
  · exact siblings_congr _ _ row _ m _ _ _ (by omega) (selected_live p l)

#print axioms selected_path
#print axioms word_flip
end ShrincsGolfCandidate.Caps2833.Signer.Heap
