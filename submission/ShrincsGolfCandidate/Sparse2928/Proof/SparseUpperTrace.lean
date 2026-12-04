import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperGates
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperHistory

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 650000

/-- A pair records exactly the proposed and genuine oracle inputs at the same
address. Both outputs are projected to the width actually used by this gate. -/
def Collision {α : Type} (extract : BitVec 256 → α) (h : Hash) (p : Query × Query) : Prop :=
  p.1≠p.2 ∧ extract (h p.1)=extract (h p.2)

def chainTrace (h : Hash) (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32)
    (k : Nat) (x real : Node129) : Nat → List (Query × Query)
  | 0 => []
  | n+1 =>
    let left := Frames.stepRequest 0 l i j k t x
    let right := Frames.stepRequest 0 l i j k t real
    (left,right)::chainTrace h l t i j (k+1) (loNode129 (h left)) (loNode129 (h right)) n

theorem chain_extract (h : Hash) (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32)
    (n k : Nat) (x real : Node129) (bound : k+n≤128)
    (same : Frames.walk h 0 l i j t k x n=Frames.walk h 0 l i j t k real n) :
    x=real ∨ ∃ p∈chainTrace h l t i j k x real n, Collision loNode129 h p := by
  induction n generalizing k x real with
  | zero => exact Or.inl same
  | succ n ih =>
    let req := Frames.stepRequest 0 l i j k t
    change Frames.walk h 0 l i j t (k+1) (loNode129 (h (req x))) n =
      Frames.walk h 0 l i j t (k+1) (loNode129 (h (req real))) n at same
    obtain joint|⟨p,mem,hit⟩:=ih (k+1) _ _ (by omega) same
    · by_cases good:x=real
      · exact Or.inl good
      · right
        refine ⟨(req x,req real),List.mem_cons_self ..,?_,joint⟩
        intro eq
        exact good (step_injective l t i j ⟨k,by omega⟩ eq)
    · exact Or.inr ⟨p,List.mem_cons_of_mem _ mem,hit⟩

def pairQuery (l : Fin 4) (t : Word) (ix lev : Nat) (x sib : Node129) : Query :=
  let ab:=ordered ix x sib
  Frames.pairRequest 2 l (ix/2) lev t ab.1 ab.2

def pathTrace (h : Hash) (l : Fin 4) (t : Word) (ix lev : Nat) (x real : Node129) :
    List (Node129×Node129) → List (Query×Query)
  | [] => []
  | sides::tail =>
    let left:=pairQuery l t ix lev x sides.1
    let right:=pairQuery l t ix lev real sides.2
    (left,right)::pathTrace h l t (ix/2) (lev+1)
      (Frames.asWide (loNode (h left))) (Frames.asWide (loNode (h right))) tail

theorem pair_eval (h : Hash) (l : Fin 4) (t : Word) (ix lev : Nat) (x side : Node129) :
    run h (parent 2 l ix lev t x side)=Frames.asWide (loNode (h (pairQuery l t ix lev x side))) := by
  simp only [run,parent,pairQuery,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,true_or,if_true]

private theorem unpack_narrow (a : Node129) (narrow : a.2.2=0) : Frames.asWide (node129To128 a)=a := by
  rcases a with ⟨x,y,z⟩;simp only at narrow;subst z;rfl

private theorem pair_args (l : Fin 4) (t : Word) (ix lev : Nat) (x y a b : Node129)
    (i : ix<4096) (j : lev<32) (nx : x.2.2=0) (ny : y.2.2=0) (na : a.2.2=0) (nb : b.2.2=0)
    (same : pairQuery l t ix lev x a=pairQuery l t ix lev y b) : x=y ∧ a=b := by
  let p : Fin 2048:=⟨ix/2,by omega⟩
  let v : Fin 32:=⟨lev,j⟩
  have inputs (x a y b : Node129) (nx : x.2.2=0) (na : a.2.2=0) (ny : y.2.2=0) (nb : b.2.2=0)
      (e : Frames.pairRequest 2 l p v t x a=Frames.pairRequest 2 l p v t y b) : x=y ∧ a=b := by
    rw [←unpack_narrow x nx,←unpack_narrow y ny,←unpack_narrow a na,←unpack_narrow b nb] at e
    obtain ⟨h₁,h₂⟩:=pair_injective l t p v _ _ _ _ e
    exact ⟨(unpack_narrow x nx).symm.trans ((congrArg Frames.asWide h₁).trans (unpack_narrow y ny)),
      (unpack_narrow a na).symm.trans ((congrArg Frames.asWide h₂).trans (unpack_narrow b nb))⟩
  by_cases even:ix%2=0
  · simp only [pairQuery,ordered,even,if_true] at same;exact inputs x a y b nx na ny nb same
  · simp only [pairQuery,ordered,even,if_false] at same;exact (inputs a x b y na nx nb ny same).symm

theorem path_extract (h : Hash) (l : Fin 4) (t : Word) (pairs : List (Node129×Node129))
    (ix lev : Nat) (x real : Node129) (i : ix<4096) (bound : lev+pairs.length≤32)
    (nx : x.2.2=0) (nr : real.2.2=0) (narrow : ∀ p∈pairs,p.1.2.2=0 ∧ p.2.2.2=0)
    (eq : climb h 2 l t lev ix x (pairs.map Prod.fst) = climb h 2 l t lev ix real (pairs.map Prod.snd)) :
    (x=real ∧ ∀ p∈pairs,p.1=p.2) ∨ ∃ p∈pathTrace h l t ix lev x real pairs, Collision loNode h p := by
  induction pairs generalizing ix lev x real with
  | nil => exact Or.inl ⟨eq,by simp⟩
  | cons s rest ih =>
    simp only [List.map_cons,climb,pair_eval] at eq
    simp only [List.length_cons] at bound
    obtain together|⟨p,mem,hit⟩:=ih (ix/2) (lev+1) _ _ (by omega) (by omega) rfl rfl
      (fun p hp=>narrow p (List.mem_cons_of_mem _ hp)) eq
    · obtain ⟨head,tail⟩:=together
      by_cases good:pairQuery l t ix lev x s.1=pairQuery l t ix lev real s.2
      · obtain ⟨left,right⟩:=narrow s (List.mem_cons_self ..)
        obtain ⟨a,b⟩:=pair_args l t ix lev x real s.1 s.2 i (by omega) nx nr left right good
        refine Or.inl ⟨a,fun p hp=>?_⟩
        rcases List.mem_cons.mp hp with rfl|hr
        · exact b
        · exact tail _ hr
      · exact Or.inr ⟨_,List.mem_cons_self ..,good,congrArg node129To128 head⟩
    · exact Or.inr ⟨p,List.mem_cons_of_mem _ mem,hit⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.chain_extract
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.path_extract
