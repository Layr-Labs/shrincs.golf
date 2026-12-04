import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestReplay
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

/-- Descending physical stages with one emitted entry per rank. -/
theorem descend {d : Nat} (h : Hash) (action : Table × List Label→Fin d→M (Table × List Label))
    (holds : Nat→Table→Prop) (out : Nat→List Label)
    (move : ∀(a : Table × List Label) (j : Fin d), holds (j.val+1) a.1 →
      let x:=run h (action a j)
      holds j.val x.1 ∧ x.2=out j.val++a.2)
    (n : Nat) (hn:n≤d) (acc : Table × List Label) (init : holds n acc.1) :
    let x:=run h ((stages n hn).foldlM action acc)
    holds 0 x.1 ∧ x.2=((List.range n).flatMap out)++acc.2 := by
  induction n generalizing acc with
  | zero=>exact ⟨init,rfl⟩
  | succ n ih=>
    let j : Fin d:=⟨n,by omega⟩
    let a:=run h (action acc j)
    obtain ⟨av,ax⟩:=move acc j init
    have res:= ih (by omega) a av
    rw [stages_succ,List.foldlM_cons]
    simp only [run,evalWithAnswerFn_bind] at *
    obtain ⟨hv,hx⟩:=res
    refine ⟨hv,?_⟩
    rw [hx,ax,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

/-- Descending stages which append (terminal row first) rather than prepend blocks. -/
theorem descendAppend {d : Nat} (h : Hash) (action : Table × List Label→Fin d→M (Table × List Label))
    (holds : Nat→Table→Prop) (out : Nat→List Label)
    (move : ∀(a : Table × List Label) (j : Fin d), holds (j.val+1) a.1 →
      let x:=run h (action a j)
      holds j.val x.1 ∧ x.2=a.2++out j.val)
    (n : Nat) (hn:n≤d) (acc : Table × List Label) (init : holds n acc.1) :
    let x:=run h ((stages n hn).foldlM action acc)
    holds 0 x.1 ∧ x.2=acc.2++((List.range n).reverse.flatMap out) := by
  induction n generalizing acc with
  | zero=>exact ⟨init,(List.append_nil _).symm⟩
  | succ n ih=>
    let j : Fin d:=⟨n,by omega⟩
    let a:=run h (action acc j)
    obtain ⟨av,ax⟩:=move acc j init
    have res:= ih (by omega) a av
    rw [stages_succ,List.foldlM_cons]
    simp only [run,evalWithAnswerFn_bind] at *
    obtain ⟨hv,hx⟩:=res
    refine ⟨hv,?_⟩
    rw [hx,ax,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.flatMap_cons,List.append_assoc]

def pathSlots (node : Nat→Nat→Label) (lev i : Nat) : Nat→List Label
  | 0=>[]
  | n+1=>node lev (i^^^1)::pathSlots node (lev+1) (i/2) n

theorem merkle_outputs (h : Hash) (kind layer : Nat) (addr : Word) (node : Nat→Nat→Label)
    (height : Nat) (join : ∀lev n,lev+n+1=height→∀p<2^n,
        run h (parent kind layer (2*p) lev addr (node lev (2*p)) (node lev (2*p+1)))=node (lev+1) p)
    (n lev i : Nat) (t : Table) (total : lev+n=height) (small : i<2^n)
    (src : ∀k<2^n,t k=node lev k) :
    run h (merkle kind layer addr lev n i t)=(node height 0,pathSlots node lev i n) := by
  induction n generalizing t lev i with
  | zero=>exact Prod.ext ((src 0 (by decide)).trans (congrArg (fun a=>node a 0) total)) rfl
  | succ n ih=>
    let vals:=fun j : Fin (2^n)=>run h (parent kind layer (2*j.val) lev addr (t (2*j.val)) (t (2*j.val+1)))
    have ready (k : Nat) (b:k<2^n) : extend zero vals k=node (lev+1) k := by
      rw [extend,dif_pos b]
      change run h (parent kind layer (2*k) lev addr (t (2*k)) (t (2*k+1)))=_
      have lim:2*k+1<2^(n+1):=by rw [pow_succ];omega
      rw [src _ (by omega),src _ lim];exact join lev n (by omega) k b
    have sm:i/2<2^n:=by rw [pow_succ] at small;omega
    have res:= ih (lev+1) (i/2) (extend zero vals) (by omega) sm ready
    simp only [run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
    change (_,t (i^^^1)::_)=(node height 0,_)
    rw [show evalWithAnswerFn h (merkle kind layer addr (lev+1) n (i/2) (extend zero vals))=_ from res,
      src _ (xor_bound small)]
    rfl

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
